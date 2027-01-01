import fcntl
import gc
import gzip
import hashlib
import hmac
import html as html_mod
import http.client
import json
import os
import re
import secrets
import shutil
import signal
import ssl
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from concurrent.futures import ThreadPoolExecutor, TimeoutError as FuturesTimeoutError, wait as futures_wait
from datetime import datetime, timedelta, timezone
from pathlib import Path
from flask import Flask, jsonify, make_response, redirect, render_template_string, request, session
try:
    from playwright.sync_api import sync_playwright
except Exception:
    sync_playwright = None


def _normalize_cookie_item(raw: dict, default_domain: str = ".netflix.com") -> dict | None:
    if not isinstance(raw, dict):
        return None
    name = str(raw.get("name") or "").strip()
    value = str(raw.get("value") if raw.get("value") is not None else "")
    if not name or not value:
        return None
    domain = str(raw.get("domain") or default_domain).strip() or default_domain
    if "netflix" in domain.lower() and not domain.startswith(".") and "." in domain and domain.lower().startswith("www."):
        domain = ".netflix.com"
    path = str(raw.get("path") or "/").strip() or "/"
    same_site_raw = str(raw.get("sameSite") or "Lax").strip().lower()
    if same_site_raw in ("no_restriction", "none"):
        same_site = "None"
    elif same_site_raw == "strict":
        same_site = "Strict"
    else:
        same_site = "Lax"
    c = {
        "name": name,
        "value": value,
        "domain": domain,
        "path": path,
        "httpOnly": bool(raw.get("httpOnly", False)),
        "secure": bool(raw.get("secure", same_site == "None" or name in ("NetflixId", "SecureNetflixId") or name.startswith(("at-", "sess-at-", "x-")))),
        "sameSite": same_site,
    }
    exp = raw.get("expirationDate", raw.get("expires"))
    if exp is not None:
        try:
            exp_val = float(exp)
            if exp_val > 0:
                c["expires"] = int(exp_val)
        except Exception:
            pass
    return c


def _is_prime_domain(domain: str) -> bool:
    d = (domain or "").lower()
    return ("primevideo" in d) or ("amazon." in d)


def _is_prime_auth_cookie(name: str) -> bool:
    n = (name or "").strip()
    return n == "session-token" or n.startswith(("at-", "sess-at-", "sst-", "x-main", "x-acp", "x-acb"))


def parse_cookies_multiformat(raw_text: str, service: str = "netflix") -> dict:
    service = "prime" if str(service or "").lower() in ("prime", "primevideo", "amazon") else "netflix"
    txt = str(raw_text or "").lstrip("\ufeff").strip()
    if not txt:
        raise ValueError("El archivo está vacío.")

    def_domain = ".primevideo.com" if service == "prime" else ".netflix.com"
    cookies = []
    fmt = "txt"

    if txt.startswith("{") or txt.startswith("["):
        try:
            data = json.loads(txt)
            raw_list = None
            if isinstance(data, dict) and isinstance(data.get("cookies"), list):
                raw_list = data["cookies"]
                fmt = "playwright"
            elif isinstance(data, list):
                raw_list = data
                fmt = "json"
            elif isinstance(data, dict):
                raw_list = [{"name": k, "value": v} for k, v in data.items() if isinstance(v, (str, int, float))]
                fmt = "json"
            if raw_list is not None:
                for item in raw_list:
                    norm = _normalize_cookie_item(item, def_domain)
                    if norm:
                        cookies.append(norm)
        except Exception:
            cookies = []

    if not cookies:
        netscape_cookies = []
        for line in txt.splitlines():
            sline = line.strip()
            if not sline:
                continue
            is_httponly = False
            if sline.startswith("#HttpOnly_"):
                is_httponly = True
                sline = sline[len("#HttpOnly_"):]
            elif sline.startswith("#"):
                continue
            parts = sline.split("\t")
            if len(parts) < 7:
                parts = re.split(r"\s+", sline, maxsplit=6)
            if len(parts) >= 7:
                domain, _flag, path, sec_str, exp_str, name = parts[:6]
                value = parts[6]
                if service == "prime":
                    if not _is_prime_domain(domain) and not _is_prime_auth_cookie(name):
                        continue
                else:
                    if "netflix" not in domain.lower() and name not in ("NetflixId", "SecureNetflixId", "nfvdid", "memclid"):
                        continue
                norm = _normalize_cookie_item({
                    "domain": domain,
                    "path": path,
                    "secure": sec_str.strip().upper() == "TRUE",
                    "httpOnly": is_httponly,
                    "expires": exp_str.strip(),
                    "name": name,
                    "value": value,
                }, def_domain)
                if norm:
                    netscape_cookies.append(norm)
        if netscape_cookies:
            cookies = netscape_cookies
            fmt = "netscape"

    if not cookies:
        plain_cookies = []
        for chunk in re.split(r"[;\r\n]+", txt):
            part = chunk.strip()
            if not part or "=" not in part or part.startswith("#"):
                continue
            k, v = part.split("=", 1)
            k = k.strip()
            v = v.strip()
            if service == "prime":
                if _is_prime_auth_cookie(k) or k in ("session-id", "session-id-time", "ubid-main", "ubid-acbpv", "lc-main", "lc-acbpv", "av-timezone") or k.startswith(("ubid-", "lc-", "sst-")):
                    dom_p = ".primevideo.com" if "acbpv" in k or k.startswith("av-") else ".amazon.com"
                    norm = _normalize_cookie_item({"name": k, "value": v, "domain": dom_p, "path": "/"}, dom_p)
                    if norm:
                        plain_cookies.append(norm)
            else:
                if k in ("NetflixId", "SecureNetflixId", "nfvdid", "memclid", "OptanonConsent", "flwssn"):
                    norm = _normalize_cookie_item({"name": k, "value": v, "domain": ".netflix.com", "path": "/"}, ".netflix.com")
                    if norm:
                        plain_cookies.append(norm)
        if plain_cookies:
            cookies = plain_cookies
            fmt = "plaintext"

    if not cookies:
        raise ValueError("No se reconocieron cookies válidas en el archivo.")

    if service == "prime":
        pv_cookies = [c for c in cookies if _is_prime_domain(c.get("domain") or "") or _is_prime_auth_cookie(c["name"])]
        if pv_cookies:
            cookies = pv_cookies
        dedup = {}
        for c in cookies:
            dedup[(c["name"], c["domain"])] = c
        cookies = list(dedup.values())

        auth_pairs = sorted((c["name"], c["value"]) for c in cookies if _is_prime_auth_cookie(c["name"]) and c.get("value"))
        if not auth_pairs:
            raise ValueError("El archivo no contiene cookies de sesión válidas de Prime Video / Amazon.")

        prime_domain = "www.primevideo.com"
        pv_auth = any(("primevideo" in (c.get("domain") or "").lower() or "acbpv" in c["name"]) and _is_prime_auth_cookie(c["name"]) for c in cookies)
        if not pv_auth:
            amz_dom = next((c.get("domain", "").lstrip(".") for c in cookies if "amazon." in (c.get("domain") or "").lower() and _is_prime_auth_cookie(c["name"])), "")
            if amz_dom:
                prime_domain = amz_dom if amz_dom.startswith("www.") else f"www.{amz_dom}"

        fp_src = "|".join(f"{k}={v}" for k, v in auth_pairs)
        fp = hashlib.sha256(fp_src.encode("utf-8", errors="ignore")).hexdigest()
        return {"format": fmt, "cookies": cookies, "fingerprint": fp, "service": "prime", "primeDomain": prime_domain}

    nf_cookies = [c for c in cookies if "netflix" in (c.get("domain") or "").lower() or c["name"] in ("NetflixId", "SecureNetflixId", "nfvdid", "memclid")]
    if nf_cookies:
        cookies = nf_cookies

    dedup = {}
    for c in cookies:
        dedup[(c["name"], c["domain"])] = c
    cookies = list(dedup.values())

    nf_id = next((c["value"] for c in cookies if c["name"] == "NetflixId" and c.get("value")), "")
    if not nf_id:
        raise ValueError("El archivo no contiene una cookie NetflixId válida.")

    fp = hashlib.sha256(nf_id.encode("utf-8", errors="ignore")).hexdigest()
    return {"format": fmt, "cookies": cookies, "fingerprint": fp, "service": "netflix"}

_DEFAULT_DATA_DIR = (
    os.environ.get("DATA_DIR")
    or os.environ.get("RAILWAY_VOLUME_MOUNT_PATH")
    or ("/data" if os.path.isdir("/data") and os.access("/data", os.W_OK) else str(Path(__file__).resolve().parent / "data"))
)
DATA_FILE = Path(_DEFAULT_DATA_DIR) / "store.json"


def _resolve_secret_key() -> str:
    env_key = os.environ.get("FLASK_SECRET_KEY")
    if env_key:
        return env_key
    sec_path = DATA_FILE.parent / ".secret"
    lock_path = DATA_FILE.parent / ".secret.lock"
    try:
        DATA_FILE.parent.mkdir(parents=True, exist_ok=True)
        with open(lock_path, "a+") as lf:
            fcntl.flock(lf, fcntl.LOCK_EX)
            try:
                if sec_path.exists():
                    val = sec_path.read_text(encoding="utf-8").strip()
                    if len(val) >= 32:
                        return val
                val = secrets.token_hex(32)
                sec_path.write_text(val, encoding="utf-8")
                return val
            finally:
                fcntl.flock(lf, fcntl.LOCK_UN)
    except Exception:
        return secrets.token_hex(32)


app = Flask(__name__)
app.secret_key = _resolve_secret_key()
app.config["SESSION_COOKIE_HTTPONLY"] = True
app.config["SESSION_COOKIE_SAMESITE"] = "Lax"
app.config["PERMANENT_SESSION_LIFETIME"] = timedelta(days=30)
app.config["MAX_CONTENT_LENGTH"] = 32 * 1024 * 1024
_STORE_LOCK = threading.Lock()

COMMON_CSS = """
@import url('https://fonts.googleapis.com/css2?family=JetBrains+Mono:wght@500;700&family=Plus+Jakarta+Sans:wght@400;500;600;700&display=swap');
*{box-sizing:border-box}
html,body{margin:0;padding:0;background:#09090b;color:#f4f4f5;font-family:'Plus Jakarta Sans',system-ui,-apple-system,sans-serif;-webkit-font-smoothing:antialiased}
.mono{font-family:'JetBrains Mono',ui-monospace,monospace;font-variant-numeric:tabular-nums}
.tabular{font-variant-numeric:tabular-nums}
a{color:inherit;text-decoration:none}
button,input,textarea,select{font-family:inherit}
.btn-red{background:#e50914;color:#fff;border:0;border-radius:12px;font-weight:600;cursor:pointer;display:inline-flex;align-items:center;justify-content:center;gap:8px;transition:background .15s,transform .1s}
.btn-red:hover{background:#f41722}
.btn-red:active{transform:scale(.99)}
.btn-red:disabled{opacity:.45;cursor:not-allowed}
.btn-sec{background:#18181b;color:#e4e4e7;border:1px solid #27272a;border-radius:12px;font-weight:500;cursor:pointer;display:inline-flex;align-items:center;justify-content:center;gap:6px;transition:border-color .15s,color .15s}
.btn-sec:hover{border-color:#3f3f46;color:#fff}
.sr-only{position:absolute;width:1px;height:1px;padding:0;margin:-1px;overflow:hidden;clip:rect(0,0,0,0);white-space:nowrap;border:0}
@keyframes spin{to{transform:rotate(360deg)}}
.spin{animation:spin 1s linear infinite}
"""

PUBLIC_HTML = """<!doctype html>
<html lang="es">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover" />
  <title>TV Pass · Netflix & Prime Video</title>
  <style>""" + COMMON_CSS + """
    :root{--acc:#e50914;--acc-h:#f41722;--acc-soft:rgba(229,9,20,.14)}
    body.mode-prime{--acc:#00a8e1;--acc-h:#1bc0f8;--acc-soft:rgba(0,168,225,.14)}
    .page{min-height:100dvh;display:flex;flex-direction:column}
    .hdr{position:sticky;top:0;z-index:30;border-bottom:1px solid rgba(39,39,42,.85);background:rgba(9,9,11,.94);backdrop-filter:blur(12px)}
    .hdr-in{max-width:1080px;margin:0 auto;padding:0 16px;height:58px;display:flex;align-items:center;justify-content:space-between;gap:12px}
    .brand{display:flex;align-items:center;gap:10px;font-size:17px;font-weight:700;letter-spacing:-.02em;color:#fff;user-select:none}
    .brand-ico{width:28px;height:28px;border-radius:8px;background:var(--acc);display:flex;align-items:center;justify-content:center;color:#fff;transition:background .15s}
    .svc-tabs{display:inline-flex;gap:4px;padding:4px;background:#121216;border:1px solid #27272a;border-radius:12px}
    .svc-tab{min-height:34px;padding:0 12px;border-radius:8px;border:0;background:transparent;color:#a1a1aa;font-size:12px;font-weight:600;cursor:pointer;display:inline-flex;align-items:center;gap:6px;transition:all .15s}
    .svc-tab.act-nf{background:#e50914;color:#fff}
    .svc-tab.act-pv{background:#00a8e1;color:#041016}
    .svc-cnt{font-family:'JetBrains Mono',monospace;font-size:11px;opacity:.85}
    .btn-acc{background:var(--acc);color:#fff;border:0;border-radius:12px;font-weight:600;cursor:pointer;display:inline-flex;align-items:center;justify-content:center;gap:8px;transition:background .15s,transform .1s}
    body.mode-prime .btn-acc{color:#041016;font-weight:700}
    .btn-acc:hover{background:var(--acc-h)}
    .btn-acc:active{transform:scale(.99)}
    .btn-acc:disabled{opacity:.45;cursor:not-allowed}
    .main{flex:1;width:100%;max-width:1080px;margin:0 auto;padding:22px 16px 48px;display:flex;flex-direction:column;gap:24px}
    .grid{width:100%;display:grid;grid-template-columns:1fr;gap:20px;align-items:stretch}
    @media(min-width:960px){.grid{grid-template-columns:1.05fr .95fr;gap:28px}}
    .card{background:#121216;border:1px solid rgba(39,39,42,.9);border-radius:16px;padding:22px}
    @media(min-width:640px){.card{padding:28px}}
    .guide{background:#101014;border:1px solid rgba(39,39,42,.75);border-radius:16px;padding:22px;display:flex;flex-direction:column;justify-content:space-between;gap:20px}
    @media(min-width:640px){.guide{padding:28px}}
    .tv-box{background:#09090b;border:1px solid rgba(39,39,42,.85);border-radius:12px;padding:18px;display:flex;justify-content:center}
    h1{margin:0;font-size:24px;line-height:1.2;font-weight:700;letter-spacing:-.02em;color:#fff}
    @media(min-width:640px){h1{font-size:28px}}
    .sub{margin:8px 0 0;font-size:13px;line-height:1.55;color:#a1a1aa}
    .digits-wrap{padding:10px;background:#09090b;border:1px solid #27272a;border-radius:12px;display:flex;gap:6px;align-items:center;cursor:text}
    .digits-wrap:focus-within{border-color:var(--acc)}
    .dbox{flex:1;min-width:0;height:52px;border-radius:8px;display:flex;align-items:center;justify-content:center;font-family:'JetBrains Mono',monospace;font-size:22px;font-weight:700;border:1px solid rgba(39,39,42,.85);background:#0d0d11;color:#52525b}
    .dbox.filled{border-color:#3f3f46;background:#121216;color:#fff}
    .dbox.cur{border-color:var(--acc);background:#16161c;color:#fff}
    .sep{text-align:center;color:#52525b;font-family:'JetBrains Mono',monospace;font-size:20px;padding:0 2px}
    .alert{padding:14px;border-radius:12px;font-size:13px;line-height:1.45;margin-top:16px}
    .alert-err{background:rgba(127,29,29,.28);border:1px solid rgba(153,27,27,.65);color:#fecaca}
    .alert-ok{background:rgba(6,78,59,.32);border:1px solid rgba(6,95,70,.65);color:#d1fae5}
    .steps{list-style:none;padding:0;margin:12px 0 0;display:flex;flex-direction:column;gap:10px;font-size:13px;color:#a1a1aa}
    .steps li{display:flex;gap:10px;line-height:1.45}
    .step-n{font-family:'JetBrains Mono',monospace;font-size:12px;color:#71717a;padding-top:2px}
    .stats{display:grid;grid-template-columns:repeat(2,1fr);gap:12px}
    @media(min-width:768px){.stats{grid-template-columns:repeat(4,1fr)}}
    .stat-card{background:#121216;border:1px solid rgba(39,39,42,.9);border-radius:14px;padding:16px}
    .pills{display:inline-flex;flex-wrap:wrap;gap:4px;padding:4px;background:#09090b;border:1px solid rgba(39,39,42,.85);border-radius:12px}
    .pill{min-height:34px;padding:0 12px;border-radius:8px;border:0;background:transparent;color:#a1a1aa;font-size:12px;font-weight:500;cursor:pointer}
    .pill.act{background:#27272a;color:#fff}
    .list-card{background:#121216;border:1px solid rgba(39,39,42,.9);border-radius:16px;overflow:hidden}
    .row{padding:14px 18px;border-top:1px solid rgba(39,39,42,.8);display:flex;flex-direction:column;gap:10px}
    .row:first-child{border-top:0}
    @media(min-width:900px){.row{flex-direction:row;align-items:center;justify-content:space-between}}
    .acts{display:flex;flex-wrap:wrap;gap:6px}
    .inp{width:100%;min-height:42px;padding:8px 12px;background:#09090b;border:1px solid #27272a;border-radius:12px;color:#fff;font-size:13px;outline:none}
    .inp:focus{border-color:var(--acc)}
    .modal-bg{position:fixed;inset:0;z-index:50;background:rgba(0,0,0,.78);backdrop-filter:blur(4px);display:none;align-items:flex-end;justify-content:center}
    @media(min-width:640px){.modal-bg{align-items:center;padding:16px}}
    .modal-bg.open{display:flex}
    .sheet{width:100%;max-width:520px;max-height:90dvh;overflow-y:auto;background:#121216;border:1px solid #27272a;border-radius:18px 18px 0 0;padding:22px}
    @media(min-width:640px){.sheet{border-radius:18px;padding:24px}}
    .toast{position:fixed;top:68px;left:50%;transform:translateX(-50%);z-index:60;max-width:92vw;padding:12px 16px;border-radius:12px;font-size:12px;font-weight:500;display:none;box-shadow:0 10px 30px rgba(0,0,0,.5)}
    .toast.ok{display:block;background:#052e16;border:1px solid #166534;color:#bbf7d0}
    .toast.err{display:block;background:#450a0a;border:1px solid #991b1b;color:#fecaca}
  </style>
</head>
<body>
  <div id="toast" class="toast"></div>
  <div class="page">
    <header class="hdr">
      <div class="hdr-in">
        <a href="/" class="brand">
          <span class="brand-ico">
            <svg width="16" height="16" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect width="20" height="15" x="2" y="7" rx="2" ry="2"/><polyline points="17 2 12 7 7 2"/></svg>
          </span>
          <span>TV Pass</span>
        </a>
        <div class="svc-tabs" role="tablist">
          <button type="button" class="svc-tab act-nf" id="tab-svc-netflix" data-svc="netflix">Netflix <span class="svc-cnt" id="hdr-cnt-nf">0</span></button>
          <button type="button" class="svc-tab" id="tab-svc-prime" data-svc="prime">Prime Video <span class="svc-cnt" id="hdr-cnt-pv">0</span></button>
        </div>
      </div>
    </header>

    <main class="main">
      <div class="grid">
        <section class="card" style="display:flex;flex-direction:column;justify-content:center">
          <div style="display:flex;justify-content:space-between;align-items:center;gap:8px">
            <h1 id="tv-title">Activar TV · Netflix</h1>
            <span id="svc-badge" style="font-size:11px;padding:4px 10px;border-radius:8px;background:var(--acc-soft);color:#fff;font-weight:600">Acceso abierto</span>
          </div>
          <p class="sub" id="tv-sub">Escribe los 8 dígitos mostrados en la pantalla de tu TV.</p>
          <form id="tv-form" style="margin-top:20px">
            <div id="digits-trigger">
              <input id="tv-code-input" class="sr-only" type="text" maxlength="8" autocomplete="one-time-code" />
              <div class="digits-wrap" id="digits-grid"></div>
            </div>
            <div style="margin-top:10px;display:flex;justify-content:space-between;font-size:12px;color:#71717a">
              <span id="tv-hint">Toca los recuadros para escribir o pegar</span>
              <span class="mono" id="len-ind">0/8</span>
            </div>
            <div id="status-box" style="display:none"></div>
            <button id="btn-submit" type="submit" class="btn-acc" style="width:100%;height:52px;margin-top:18px;font-size:15px" disabled>Activar Televisor</button>
          </form>
        </section>

        <aside class="guide">
          <div class="tv-box">
            <svg viewBox="0 0 320 175" style="width:100%;max-width:300px;height:auto" role="img" aria-label="Ejemplo de código en TV">
              <rect x="10" y="10" width="300" height="136" rx="10" fill="#141418" stroke="#27272a" stroke-width="2" />
              <rect x="20" y="20" width="280" height="116" rx="4" fill="#09090b" />
              <text x="160" y="48" text-anchor="middle" fill="#a1a1aa" font-size="10">Ingresa este código en tu dispositivo</text>
              <rect x="58" y="62" width="204" height="40" rx="6" fill="#18181f" stroke="#3f3f46" stroke-width="1" />
              <text id="svg-sample-code" x="160" y="88" text-anchor="middle" fill="#ffffff" font-size="18" font-weight="700" letter-spacing="3" font-family="JetBrains Mono, monospace">4829 · 1074</text>
              <rect id="svg-bar" x="118" y="114" width="84" height="6" rx="3" fill="#e50914" opacity="0.9" />
              <rect x="148" y="146" width="24" height="12" fill="#27272a" />
              <rect x="114" y="158" width="92" height="5" rx="2.5" fill="#3f3f46" />
            </svg>
          </div>
          <div>
            <h2 style="margin:0;font-size:14px;font-weight:600;color:#e4e4e7">Cómo activar tu televisor</h2>
            <ol class="steps" id="guide-steps">
              <li><span class="step-n">01.</span><span>Abre Netflix en tu Smart TV y copia los 8 dígitos que aparecen en pantalla.</span></li>
              <li><span class="step-n">02.</span><span>Sube archivos .txt o .json abajo si deseas añadir más cuentas compartidas.</span></li>
              <li><span class="step-n">03.</span><span>Presiona Activar Televisor para vincularlo directo desde esta página o mediante tu bot.</span></li>
            </ol>
          </div>
        </aside>
      </div>

      <section id="workspace-sec" style="display:flex;flex-direction:column;gap:16px">
        <div class="stats" id="stats-row"></div>

        <div class="card" style="padding:18px">
          <div style="display:flex;flex-wrap:wrap;gap:12px;align-items:center;justify-content:space-between">
            <div style="display:flex;flex-wrap:wrap;gap:10px;align-items:center">
              <strong id="list-title" style="font-size:16px;color:#fff">Archivos .txt · Netflix</strong>
              <div class="pills">
                <button type="button" class="pill act" data-filter="all" id="flt-all">Todas (0)</button>
                <button type="button" class="pill" data-filter="active" id="flt-active">Activas (0)</button>
                <button type="button" class="pill" data-filter="paused" id="flt-paused">Pausadas (0)</button>
              </div>
            </div>
            <div style="display:flex;flex-wrap:wrap;gap:8px;align-items:center">
              <button type="button" class="btn-acc" style="min-height:38px;padding:0 14px;font-size:12px" id="btn-open-upload">+ Subir .txt / .json</button>
              <button type="button" class="btn-sec" style="min-height:38px;padding:0 12px;font-size:12px;color:#fca5a5" id="btn-verify-all">Verificar y limpiar</button>
              <button type="button" class="btn-sec" style="min-height:38px;padding:0 12px;font-size:12px" id="btn-toggle-rot">Modo: Turnos</button>
              <a href="/api/backup" class="btn-sec" style="min-height:38px;padding:0 12px;font-size:12px" download="tv-pass-respaldo.json">Exportar</a>
              <button type="button" class="btn-sec" style="min-height:38px;padding:0 12px;font-size:12px;color:#34d399" id="btn-import-backup">Importar</button>
            </div>
          </div>

          <div id="sessions-list" class="list-card" style="margin-top:14px">
            <div style="padding:28px;text-align:center;color:#a1a1aa;font-size:13px">Cargando cuentas...</div>
          </div>
        </div>

        <div class="card" style="padding:18px">
          <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:10px">
            <strong style="font-size:15px;color:#fff">Historial reciente de activaciones</strong>
            <span id="logs-count" style="font-size:12px;color:#71717a">0 eventos</span>
          </div>
          <div id="logs-list" class="list-card"></div>
        </div>
      </section>
    </main>
  </div>

  <div id="sess-modal" class="modal-bg">
    <div class="sheet">
      <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:14px">
        <h3 id="s-modal-title" style="margin:0;font-size:16px;color:#fff">Subir archivos .txt</h3>
        <button type="button" class="btn-sec" style="min-height:36px;padding:0 10px" id="s-close-btn">✕</button>
      </div>
      <form id="sess-form">
        <div id="s-service-wrap" style="margin-bottom:12px">
          <label style="display:block;font-size:12px;color:#a1a1aa;margin-bottom:6px">Plataforma de estas cookies</label>
          <select id="s-service" class="inp">
            <option value="netflix">Netflix (.txt / .json)</option>
            <option value="prime">Prime Video / Amazon (.txt / .json)</option>
          </select>
        </div>
        <div id="s-label-wrap">
          <label style="display:block;font-size:12px;color:#a1a1aa;margin-bottom:6px">Nombre de cuenta (si pegas texto o subes 1 archivo)</label>
          <input id="s-label" class="inp" placeholder="Ej. Cuenta Principal" />
        </div>
        <div style="margin-top:12px">
          <label style="display:block;font-size:12px;color:#a1a1aa;margin-bottom:6px">Seleccionar archivo(s) .txt o .json</label>
          <input id="s-files" class="inp" type="file" accept=".txt,.json,text/plain,application/json" multiple style="padding-top:9px" />
          <div id="s-batch-info" style="font-size:12px;color:#34d399;margin-top:6px"></div>
          <div style="font-size:11px;color:#71717a;margin-top:4px">Se verifican automáticamente en lotes rápidos para descartar cuentas vencidas, con error de pago, 2FA/SMS o saturadas antes de guardarse.</div>
        </div>
        <div id="s-verify-wrap" style="margin-top:12px;padding:12px;border-radius:12px;background:#09090b;border:1px solid #27272a">
          <label style="display:flex;align-items:flex-start;gap:10px;cursor:pointer;font-size:12px;line-height:1.45;color:#e4e4e7">
            <input id="s-verify-sub" type="checkbox" checked style="margin-top:2px;width:16px;height:16px;accent-color:var(--acc);flex-shrink:0" />
            <span><strong>Verificar suscripción activa antes de guardar</strong><br><span style="color:#a1a1aa">Comprueba cada cuenta en la plataforma correspondiente y descarta las dañadas o expiradas automáticamente.</span></span>
          </label>
        </div>
        <div id="s-raw-wrap" style="margin-top:12px">
          <label style="display:block;font-size:12px;color:#a1a1aa;margin-bottom:6px">O pega aquí el contenido del archivo .txt</label>
          <textarea id="s-raw" class="inp mono" rows="5" placeholder="Pega las cookies Netscape, JSON o texto plano..." style="height:auto;font-size:12px"></textarea>
        </div>
        <div id="s-discard-box" style="display:none;margin-top:12px;padding:12px;border-radius:12px;background:rgba(127,29,29,.22);border:1px solid rgba(153,27,27,.5);font-size:12px;color:#fecaca;max-height:150px;overflow-y:auto"></div>
        <button type="submit" id="s-submit" class="btn-acc" style="width:100%;height:46px;margin-top:16px;font-size:14px">Verificar y guardar .txt</button>
      </form>
    </div>
  </div>

  <input type="file" id="backup-file-inp" accept=".json,application/json" class="sr-only" />

  <script>
    (function(){
      const state = {
        service: 'netflix',
        filter: 'all',
        limit: 40,
        data: null,
        replaceId: null,
        replaceService: 'netflix',
        filesToUpload: []
      };

      const input = document.getElementById('tv-code-input');
      const grid = document.getElementById('digits-grid');
      const lenInd = document.getElementById('len-ind');
      const btn = document.getElementById('btn-submit');
      const stBox = document.getElementById('status-box');

      function esc(s) {
        return String(s || '').replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;');
      }

      function showToast(type, txt) {
        const el = document.getElementById('toast');
        el.className = 'toast ' + type;
        el.textContent = txt;
        setTimeout(() => { if (el.textContent === txt) el.className = 'toast'; }, 3800);
      }

      function renderCodeBoxes() {
        const isPrime = state.service === 'prime';
        let raw = input.value;
        let v = isPrime
          ? raw.toUpperCase().replace(/[^A-Z0-9]/g, '').slice(0, 8)
          : raw.replace(/[^0-9]/g, '').slice(0, 8);
        if (input.value !== v) input.value = v;

        const targetSlots = isPrime ? Math.max(6, v.length) : 8;
        let html = '';
        for (let i = 0; i < targetSlots; i++) {
          if (!isPrime && i === 4) html += '<div class="sep">-</div>';
          if (isPrime && targetSlots === 6 && i === 3) html += '<div class="sep">·</div>';
          const cls = 'dbox' + (v.length === i ? ' cur' : (v[i] ? ' filled' : ''));
          html += '<div class="' + cls + '">' + esc(v[i] || '·') + '</div>';
        }
        grid.innerHTML = html;

        if (isPrime) {
          lenInd.textContent = v.length + '/6-8';
          btn.disabled = v.length < 5 || v.length > 8;
        } else {
          lenInd.textContent = v.length + '/8';
          btn.disabled = v.length !== 8;
        }
      }

      function applyServiceTheme() {
        const isPrime = state.service === 'prime';
        document.body.classList.toggle('mode-prime', isPrime);
        document.getElementById('tab-svc-netflix').className = 'svc-tab' + (isPrime ? '' : ' act-nf');
        document.getElementById('tab-svc-prime').className = 'svc-tab' + (isPrime ? ' act-pv' : '');
        document.getElementById('tv-title').textContent = isPrime ? 'Activar TV · Prime Video' : 'Activar TV · Netflix';
        document.getElementById('tv-sub').textContent = isPrime
          ? 'Escribe el código de 6 caracteres (letras y números) mostrado en tu TV para Prime Video / Amazon.'
          : 'Escribe los 8 dígitos mostrados en la pantalla de tu TV para Netflix.';
        document.getElementById('svg-sample-code').textContent = isPrime ? 'K7M · 4P2' : '4829 · 1074';
        document.getElementById('svg-bar').setAttribute('fill', isPrime ? '#00a8e1' : '#e50914');
        document.getElementById('guide-steps').innerHTML = isPrime
          ? '<li><span class="step-n">01.</span><span>Abre Prime Video en tu Smart TV y copia el código de 6 caracteres de la pantalla.</span></li>' +
            '<li><span class="step-n">02.</span><span>Sube tus archivos .txt o .json de Prime Video / Amazon en la lista inferior.</span></li>' +
            '<li><span class="step-n">03.</span><span>Presiona Activar Televisor para vincularlo directo o mediante tu bot.</span></li>'
          : '<li><span class="step-n">01.</span><span>Abre Netflix en tu Smart TV y copia los 8 dígitos que aparecen en pantalla.</span></li>' +
            '<li><span class="step-n">02.</span><span>Sube archivos .txt o .json abajo para compartir o verificar cuentas sin errores de pago.</span></li>' +
            '<li><span class="step-n">03.</span><span>Presiona Activar Televisor para vincularlo al instante o mediante tu bot.</span></li>';
        input.inputMode = isPrime ? 'text' : 'numeric';
        input.value = '';
        stBox.style.display = 'none';
        renderCodeBoxes();
        renderWorkspace();
      }

      document.getElementById('tab-svc-netflix').addEventListener('click', () => { state.service = 'netflix'; state.filter = 'all'; state.limit = 40; applyServiceTheme(); });
      document.getElementById('tab-svc-prime').addEventListener('click', () => { state.service = 'prime'; state.filter = 'all'; state.limit = 40; applyServiceTheme(); });

      document.getElementById('digits-trigger').addEventListener('click', () => input.focus());
      input.addEventListener('input', () => { stBox.style.display = 'none'; renderCodeBoxes(); });

      async function loadData() {
        try {
          const r = await fetch('/api/dashboard');
          state.data = await r.json();
          renderWorkspace();
        } catch {
          showToast('err', 'Error al cargar datos del servidor.');
        }
      }

      function renderWorkspace() {
        const d = state.data;
        if (!d) return;
        const isPrime = state.service === 'prime';
        const nfList = d.netflixSessions || [];
        const pvList = d.primeSessions || [];
        document.getElementById('hdr-cnt-nf').textContent = nfList.filter(s => s.status === 'active').length;
        document.getElementById('hdr-cnt-pv').textContent = pvList.filter(s => s.status === 'active').length;

        const list = isPrime ? pvList : nfList;
        const actCnt = list.filter(s => s.status === 'active').length;
        const pauCnt = list.filter(s => s.status === 'paused').length;
        const totAct = isPrime ? (d.stats.primeActivations || 0) : (d.stats.netflixActivations || 0);

        document.getElementById('stats-row').innerHTML =
          '<div class="stat-card"><div style="font-size:12px;color:#a1a1aa">Activos (' + (isPrime ? 'Prime' : 'Netflix') + ')</div><div class="mono" style="font-size:26px;font-weight:700;margin-top:6px;color:#34d399">' + actCnt + '</div><div style="font-size:11px;color:#71717a;margin-top:2px">de ' + list.length + ' cargados</div></div>' +
          '<div class="stat-card"><div style="font-size:12px;color:#a1a1aa">Pausados</div><div class="mono" style="font-size:26px;font-weight:700;margin-top:6px;color:#fbbf24">' + pauCnt + '</div><div style="font-size:11px;color:#71717a;margin-top:2px">disponibles para reanudar</div></div>' +
          '<div class="stat-card"><div style="font-size:12px;color:#a1a1aa">TVs activados</div><div class="mono" style="font-size:26px;font-weight:700;margin-top:6px">' + totAct + '</div><div style="font-size:11px;color:#71717a;margin-top:2px">en esta plataforma</div></div>' +
          '<div class="stat-card"><div style="font-size:12px;color:#a1a1aa">Modo de acceso</div><div style="font-size:16px;font-weight:700;margin-top:8px;color:#fff">' + (d.rotationMode === 'single_use' ? '1 uso por .txt' : 'Turnos automáticos') + '</div><div style="font-size:11px;color:#34d399;margin-top:4px">Abierto para todos</div></div>';

        document.getElementById('list-title').textContent = 'Archivos .txt · ' + (isPrime ? 'Prime Video' : 'Netflix');
        document.getElementById('flt-all').textContent = 'Todas (' + list.length + ')';
        document.getElementById('flt-active').textContent = 'Activas (' + actCnt + ')';
        document.getElementById('flt-paused').textContent = 'Pausadas (' + pauCnt + ')';
        document.querySelectorAll('[data-filter]').forEach(p => p.classList.toggle('act', p.dataset.filter === state.filter));
        document.getElementById('btn-toggle-rot').textContent = 'Modo: ' + (d.rotationMode === 'single_use' ? '1 uso' : 'Turnos');

        const filtered = list.filter(s => state.filter === 'active' ? s.status === 'active' : (state.filter === 'paused' ? s.status === 'paused' : true));
        const visible = filtered.slice(0, state.limit);
        const remaining = filtered.length - visible.length;
        const sessBox = document.getElementById('sessions-list');
        if (filtered.length === 0) {
          sessBox.innerHTML = '<div style="padding:28px;text-align:center;color:#a1a1aa;font-size:13px">No hay archivos .txt cargados en ' + (isPrime ? 'Prime Video' : 'Netflix') + '. Usa "+ Subir .txt / .json" para añadir cuentas.</div>';
        } else {
          sessBox.innerHTML = visible.map(s =>
            '<div class="row">' +
              '<div>' +
                '<div style="display:flex;flex-wrap:wrap;gap:8px;align-items:center">' +
                  '<strong style="font-size:14px;color:#fff">' + esc(s.label) + '</strong>' +
                  '<span style="color:#52525b">·</span>' +
                  '<span style="font-size:12px;font-weight:700;color:' + (s.status==='active'?'#34d399':'#fbbf24') + '">' + (s.status==='active'?'● Activa':'● Pausada') + '</span>' +
                  (s.primeDomain ? '<span class="mono" style="font-size:11px;color:#38bdf8">' + esc(s.primeDomain) + '</span>' : '') +
                '</div>' +
                '<div style="font-size:12px;color:#a1a1aa;margin-top:4px"><span class="mono">' + esc(s.format) + '</span> · ' + s.cookieCount + ' cookies · Usos: ' + s.successCount + '</div>' +
                (s.lastMessage ? '<div style="font-size:11px;color:#71717a;margin-top:3px">' + esc(s.lastMessage) + '</div>' : '') +
              '</div>' +
              '<div class="acts">' +
                '<button type="button" class="btn-sec" style="min-height:36px;padding:0 10px;font-size:12px" data-act="verify" data-id="' + esc(s.id) + '">Verificar</button>' +
                '<button type="button" class="btn-sec" style="min-height:36px;padding:0 10px;font-size:12px" data-act="replace" data-id="' + esc(s.id) + '">Reemplazar</button>' +
                '<button type="button" class="btn-sec" style="min-height:36px;padding:0 10px;font-size:12px" data-act="toggle" data-id="' + esc(s.id) + '">' + (s.status==='paused'?'Reanudar':'Pausar') + '</button>' +
                '<button type="button" class="btn-sec" style="min-height:36px;padding:0 10px;font-size:12px;color:#f87171" data-act="delete" data-id="' + esc(s.id) + '">Eliminar</button>' +
              '</div>' +
            '</div>'
          ).join('') + (remaining > 0 ? '<div style="padding:14px;text-align:center;border-top:1px solid rgba(39,39,42,.8)"><button type="button" class="btn-sec" style="min-height:38px;padding:0 16px;font-size:12px" data-act="more">Mostrar 50 más (quedan ' + remaining + ')</button></div>' : '');
        }

        const logs = d.logs || [];
        document.getElementById('logs-count').textContent = logs.length + ' eventos';
        const logsBox = document.getElementById('logs-list');
        if (logs.length === 0) {
          logsBox.innerHTML = '<div style="padding:24px;text-align:center;color:#71717a;font-size:13px">Aún no hay activaciones registradas.</div>';
        } else {
          logsBox.innerHTML = logs.map(l => {
            const svcName = (l.service === 'prime') ? 'Prime Video' : 'Netflix';
            const svcCol = (l.service === 'prime') ? '#38bdf8' : '#f87171';
            return '<div class="row"><div><div style="display:flex;flex-wrap:wrap;gap:8px;align-items:center"><span style="font-size:11px;font-weight:700;color:' + svcCol + '">' + svcName + '</span><span class="mono" style="font-weight:700;color:#fff">' + esc(l.tvCode) + '</span>' + (l.sessionLabel ? '<span style="color:#52525b">·</span><span style="font-size:12px;color:#a1a1aa">' + esc(l.sessionLabel) + '</span>' : '') + '</div><div style="font-size:12px;color:#a1a1aa;margin-top:3px">' + esc(l.message) + '</div>' + (l.rotatedFrom && l.rotatedFrom.length ? '<div style="font-size:11px;color:#fbbf24;margin-top:3px">Eliminados/rotados: ' + esc(l.rotatedFrom.join(', ')) + '</div>' : '') + '</div><div style="font-size:12px;text-align:right"><div style="font-weight:600;color:' + (l.outcome === 'success' ? '#34d399' : '#f87171') + '">' + (l.outcome === 'success' ? 'Activado' : 'Fallido') + '</div><div class="mono" style="color:#71717a;margin-top:2px">' + esc((l.timestamp || '').slice(0,16).replace('T',' ')) + '</div></div></div>';
          }).join('');
        }
      }

      document.querySelectorAll('[data-filter]').forEach(p => {
        p.addEventListener('click', () => { state.filter = p.dataset.filter; state.limit = 40; renderWorkspace(); });
      });

      document.getElementById('btn-toggle-rot').addEventListener('click', async () => {
        await fetch('/api/rotation', { method: 'POST' });
        showToast('ok', 'Modo de rotación actualizado.');
        loadData();
      });

      document.getElementById('sessions-list').addEventListener('click', async (e) => {
        const b = e.target.closest('[data-act]');
        if (!b) return;
        const act = b.dataset.act, sid = b.dataset.id;
        if (act === 'more') { state.limit += 50; renderWorkspace(); return; }
        if (act === 'replace') { openSessModal(sid, state.service); return; }
        if (act === 'toggle') {
          await fetch('/api/sessions/' + encodeURIComponent(sid) + '/toggle?service=' + encodeURIComponent(state.service), { method: 'PATCH' });
          loadData();
          return;
        }
        if (act === 'delete') {
          await fetch('/api/sessions/' + encodeURIComponent(sid) + '?service=' + encodeURIComponent(state.service), { method: 'DELETE' });
          showToast('ok', 'Archivo .txt eliminado.');
          loadData();
          return;
        }
        if (act === 'verify') {
          b.disabled = true; b.textContent = '...';
          const r = await fetch('/api/sessions/' + encodeURIComponent(sid) + '/verify?service=' + encodeURIComponent(state.service), { method: 'POST' });
          const j = await r.json().catch(() => ({}));
          showToast(j.valid ? 'ok' : 'err', j.message || 'Verificado');
          loadData();
        }
      });

      document.getElementById('btn-verify-all').addEventListener('click', async (e) => {
        const vBtn = e.currentTarget;
        const list = state.data ? (state.service === 'prime' ? state.data.primeSessions : state.data.netflixSessions) : [];
        const ids = (list || []).map(s => s.id);
        if (!ids.length) { showToast('err', 'No hay cuentas en esta plataforma.'); return; }
        vBtn.disabled = true;
        let checked = 0, removed = 0, kept = 0;
        const CHUNK = 8;
        try {
          for (let i = 0; i < ids.length; i += CHUNK) {
            const slice = ids.slice(i, i + CHUNK);
            vBtn.textContent = 'Verificando ' + Math.min(i + slice.length, ids.length) + '/' + ids.length + '...';
            const r = await fetch('/api/sessions/verify-batch', {
              method: 'POST',
              headers: {'Content-Type': 'application/json'},
              body: JSON.stringify({ ids: slice, service: state.service, deleteInvalid: true })
            });
            if (r.ok) {
              const j = await r.json();
              checked += slice.length;
              kept += (j.validCount || 0);
              removed += (j.removedCount || 0);
            }
          }
          showToast('ok', 'Revisados: ' + checked + ' · Activos: ' + kept + ' · Eliminados: ' + removed);
          await loadData();
        } finally {
          vBtn.disabled = false;
          vBtn.textContent = 'Verificar y limpiar';
        }
      });

      document.getElementById('btn-import-backup').addEventListener('click', () => document.getElementById('backup-file-inp').click());
      document.getElementById('backup-file-inp').addEventListener('change', async (e) => {
        const f = (e.target.files || [])[0];
        e.target.value = '';
        if (!f) return;
        try {
          const data = JSON.parse(await f.text());
          const r = await fetch('/api/backup/restore', {
            method: 'POST',
            headers: {'Content-Type': 'application/json'},
            body: JSON.stringify(data)
          });
          const j = await r.json().catch(() => ({}));
          if (!r.ok) { showToast('err', j.error || 'Archivo inválido.'); return; }
          showToast('ok', 'Respaldo importado · Netflix: +' + (j.addedSessions || 0) + ' · Prime: +' + (j.addedPrimeSessions || 0));
          loadData();
        } catch {
          showToast('err', 'No se pudo leer el respaldo JSON.');
        }
      });

      function openSessModal(replaceId, svcOverride) {
        state.replaceId = replaceId;
        state.replaceService = svcOverride || state.service;
        state.filesToUpload = [];
        document.getElementById('s-service').value = state.replaceService;
        document.getElementById('s-service-wrap').style.display = replaceId ? 'none' : 'block';
        document.getElementById('s-files').value = '';
        document.getElementById('s-raw').value = '';
        document.getElementById('s-batch-info').textContent = '';
        document.getElementById('s-discard-box').style.display = 'none';
        document.getElementById('s-discard-box').innerHTML = '';
        document.getElementById('s-submit').disabled = false;
        document.getElementById('s-submit').textContent = replaceId ? 'Actualizar .txt' : 'Verificar y guardar .txt';
        document.getElementById('s-modal-title').textContent = replaceId ? 'Reemplazar archivo .txt' : 'Subir archivos .txt / .json';
        document.getElementById('s-label-wrap').style.display = replaceId ? 'none' : 'block';
        document.getElementById('s-verify-wrap').style.display = replaceId ? 'none' : 'block';
        document.getElementById('s-raw-wrap').style.display = 'block';
        document.getElementById('s-files').multiple = !replaceId;
        document.getElementById('sess-modal').classList.add('open');
      }
      function closeSessModal() { document.getElementById('sess-modal').classList.remove('open'); }
      document.getElementById('btn-open-upload').addEventListener('click', () => openSessModal(null, state.service));
      document.getElementById('s-close-btn').addEventListener('click', closeSessModal);

      let pickingFiles = false, lastFilesRef = null, pickTimer = null;
      const sFilesInput = document.getElementById('s-files');
      function applySelectedFiles(files) {
        if (pickTimer) { clearTimeout(pickTimer); pickTimer = null; }
        pickingFiles = false;
        const infoEl = document.getElementById('s-batch-info');
        const sBtn = document.getElementById('s-submit');
        if (!files.length) { infoEl.textContent = ''; return; }
        document.getElementById('s-discard-box').style.display = 'none';
        if (state.replaceId || files.length === 1) {
          const f = files[0];
          if (!state.replaceId && !document.getElementById('s-label').value.trim()) {
            document.getElementById('s-label').value = f.name.replace(/[.](txt|json)$/i, '').slice(0, 60);
          }
          state.filesToUpload = [];
          infoEl.style.color = '#34d399';
          infoEl.textContent = '✓ 1 archivo seleccionado: ' + f.name;
          document.getElementById('s-raw-wrap').style.display = 'block';
          f.text().then(txt => { document.getElementById('s-raw').value = txt; }).catch(() => {});
        } else {
          state.filesToUpload = files;
          document.getElementById('s-raw-wrap').style.display = 'none';
          infoEl.style.color = '#34d399';
          const preview = files.slice(0, 3).map(f => f.name).join(', ') + (files.length > 3 ? '...' : '');
          infoEl.textContent = '✓ ' + files.length + ' archivos listos (' + preview + ')';
          if (!state.replaceId) sBtn.textContent = 'Verificar y guardar (' + files.length + ' archivos)';
        }
      }
      sFilesInput.addEventListener('click', () => { pickingFiles = true; lastFilesRef = sFilesInput.files; });
      window.addEventListener('focus', () => {
        if (!pickingFiles) return;
        if (sFilesInput.files && sFilesInput.files !== lastFilesRef && sFilesInput.files.length > 0) {
          applySelectedFiles(Array.from(sFilesInput.files));
          return;
        }
        const infoEl = document.getElementById('s-batch-info');
        infoEl.style.color = '#fbbf24';
        infoEl.textContent = '⏳ Recibiendo archivos del dispositivo...';
        if (pickTimer) clearTimeout(pickTimer);
        pickTimer = setTimeout(() => {
          if (pickingFiles) {
            pickingFiles = false;
            if (sFilesInput.files && sFilesInput.files.length > 0) applySelectedFiles(Array.from(sFilesInput.files));
            else infoEl.textContent = '';
          }
        }, 6000);
      });
      sFilesInput.addEventListener('change', (e) => applySelectedFiles(Array.from(e.target.files || [])));

      document.getElementById('sess-form').addEventListener('submit', async (e) => {
        e.preventDefault();
        const sBtn = document.getElementById('s-submit');
        const infoEl = document.getElementById('s-batch-info');
        const discBox = document.getElementById('s-discard-box');
        const verifySub = document.getElementById('s-verify-sub').checked;
        const targetService = state.replaceId ? state.replaceService : document.getElementById('s-service').value;
        discBox.style.display = 'none';

        if (state.replaceId) {
          const raw = document.getElementById('s-raw').value;
          sBtn.disabled = true;
          const r = await fetch('/api/sessions/' + encodeURIComponent(state.replaceId) + '/replace', {
            method: 'POST', headers: {'Content-Type': 'application/json'}, body: JSON.stringify({ rawCookies: raw, service: targetService })
          });
          sBtn.disabled = false;
          const j = await r.json();
          if (!r.ok) { showToast('err', j.error || 'Error al reemplazar'); return; }
          closeSessModal(); showToast('ok', 'Archivo .txt reemplazado.'); loadData();
          return;
        }

        if (state.filesToUpload.length > 0) {
          const all = state.filesToUpload;
          const CHUNK = verifySub ? 30 : 40;
          let totalAdded = 0, totalNoSub = 0, totalDup = 0, totalNetErr = 0;
          const discardedSamples = [];
          sBtn.disabled = true;
          infoEl.style.color = '#34d399';

          async function postBatchChunk(chunkFiles, skipHttp = false) {
            if (!chunkFiles.length) return;
            for (let attempt = 0; attempt < 3; attempt++) {
              const ctrl = new AbortController();
              const tId = setTimeout(() => ctrl.abort(), 45000);
              try {
                const r = await fetch('/api/sessions/batch', {
                  method: 'POST',
                  headers: {'Content-Type': 'application/json'},
                  body: JSON.stringify({
                    service: targetService,
                    files: chunkFiles.map(x => ({ label: x.label, rawCookies: x.rawCookies })),
                    verifySubscription: verifySub,
                    supportDefer: true,
                    skipHttp: !!skipHttp
                  }),
                  signal: ctrl.signal
                });
                clearTimeout(tId);
                if (!r.ok) {
                  if (attempt < 2) { await new Promise(res => setTimeout(res, 900 * (attempt + 1))); continue; }
                  if (chunkFiles.length > 1) {
                    const mid = Math.ceil(chunkFiles.length / 2);
                    await postBatchChunk(chunkFiles.slice(0, mid), skipHttp);
                    await postBatchChunk(chunkFiles.slice(mid), skipHttp);
                    return;
                  }
                  const errJ = await r.json().catch(() => ({}));
                  totalNetErr++;
                  if (discardedSamples.length < 40) discardedSamples.push({ label: chunkFiles[0].label, reason: errJ.error || ('Error HTTP ' + r.status) });
                  return;
                }
                const j = await r.json();
                totalAdded += (j.added || 0);
                totalNoSub += (j.discardedNoSub || 0);
                totalDup += (j.duplicates || 0);
                if (Array.isArray(j.discardedList)) {
                  for (const item of j.discardedList) {
                    if (discardedSamples.length < 40) discardedSamples.push(item);
                  }
                }
                const defIdx = Array.isArray(j.deferredIndexes) ? j.deferredIndexes : [];
                if (defIdx.length > 0) {
                  const pending = defIdx.map(idx => chunkFiles[idx]).filter(Boolean);
                  const retryList = [];
                  for (const p of pending) {
                    p._defers = (p._defers || 0) + 1;
                    if (p._defers > 5) {
                      totalNoSub++;
                      if (discardedSamples.length < 40) discardedSamples.push({ label: p.label, reason: 'Tiempo agotado en navegador interno.' });
                    } else {
                      retryList.push(p);
                    }
                  }
                  if (retryList.length > 0) {
                    await new Promise(res => setTimeout(res, 150));
                    for (let k = 0; k < retryList.length; k += 8) {
                      await postBatchChunk(retryList.slice(k, k + 8), true);
                    }
                  }
                }
                return;
              } catch {
                clearTimeout(tId);
                if (attempt < 2) { await new Promise(res => setTimeout(res, 900 * (attempt + 1))); continue; }
                if (chunkFiles.length > 1) {
                  const mid = Math.ceil(chunkFiles.length / 2);
                  await postBatchChunk(chunkFiles.slice(0, mid), skipHttp);
                  await postBatchChunk(chunkFiles.slice(mid), skipHttp);
                  return;
                }
                totalNetErr++;
                if (discardedSamples.length < 40) discardedSamples.push({ label: chunkFiles[0].label, reason: 'Error de conexión/timeout' });
                return;
              }
            }
          }

          try {
            const readSlice = (start) => Promise.all(
              all.slice(start, start + CHUNK).map(async (f) => {
                try {
                  return { label: f.name.replace(/[.](txt|json)$/i, '').slice(0, 60) || 'Archivo', rawCookies: await f.text(), _defers: 0 };
                } catch {
                  totalNoSub++;
                  return null;
                }
              })
            );
            let nextPromise = readSlice(0);
            for (let i = 0; i < all.length; i += CHUNK) {
              const payload = (await nextPromise).filter(Boolean);
              const nextStart = i + CHUNK;
              nextPromise = nextStart < all.length ? readSlice(nextStart) : Promise.resolve([]);
              const doneCount = Math.min(nextStart, all.length);
              sBtn.textContent = (verifySub ? 'Verificando ' : 'Subiendo ') + doneCount + ' / ' + all.length + '...';
              infoEl.textContent = 'Procesando ' + doneCount + ' de ' + all.length + ' · Guardados: ' + totalAdded + ' · Descartados: ' + totalNoSub + ' · Duplicados: ' + totalDup;
              if (payload.length > 0) await postBatchChunk(payload);
            }
            if (targetService !== state.service) { state.service = targetService; applyServiceTheme(); }
            loadData();
            if ((totalNoSub > 0 || totalNetErr > 0) && discardedSamples.length > 0) {
              infoEl.textContent = 'Listo · Guardados: ' + totalAdded + ' · Descartados: ' + totalNoSub + ' · Duplicados: ' + totalDup;
              discBox.innerHTML = '<strong>Descartados (' + (totalNoSub + totalNetErr) + '):</strong><div style="margin-top:6px">' + discardedSamples.map(x => '· ' + esc(x.label) + ': ' + esc(x.reason)).join('<br>') + '</div>';
              discBox.style.display = 'block';
              state.filesToUpload = [];
              document.getElementById('s-files').value = '';
              showToast('ok', 'Guardados: ' + totalAdded + ' · Descartados: ' + totalNoSub);
            } else {
              closeSessModal();
              showToast('ok', 'Guardados: ' + totalAdded + (totalDup ? ' · Duplicados: ' + totalDup : ''));
            }
          } catch (err) {
            showToast('err', (err && err.message) || 'Error al procesar lote.');
          } finally {
            sBtn.disabled = false;
            sBtn.textContent = 'Verificar y guardar .txt';
          }
          return;
        }

        const label = document.getElementById('s-label').value.trim() || 'Cuenta';
        const rawCookies = document.getElementById('s-raw').value;
        sBtn.disabled = true;
        sBtn.textContent = verifySub ? 'Verificando...' : 'Guardando...';
        try {
          const r = await fetch('/api/sessions', {
            method: 'POST',
            headers: {'Content-Type': 'application/json'},
            body: JSON.stringify({ label, rawCookies, verifySubscription: verifySub, service: targetService })
          });
          const j = await r.json();
          if (!r.ok) { showToast('err', j.error || 'No se pudo guardar'); return; }
          if (targetService !== state.service) { state.service = targetService; applyServiceTheme(); }
          closeSessModal(); showToast('ok', 'Archivo .txt verificado y guardado.'); loadData();
        } finally {
          sBtn.disabled = false;
          sBtn.textContent = 'Verificar y guardar .txt';
        }
      });

      document.getElementById('tv-form').addEventListener('submit', async (e) => {
        e.preventDefault();
        const isPrime = state.service === 'prime';
        const code = isPrime ? input.value.toUpperCase().replace(/[^A-Z0-9]/g, '') : input.value.replace(/[^0-9]/g, '');
        if ((!isPrime && code.length !== 8) || (isPrime && (code.length < 5 || code.length > 8))) return;
        btn.disabled = true;
        btn.textContent = 'Activando televisor...';
        stBox.style.display = 'none';
        const ctrl = new AbortController();
        const abortId = setTimeout(() => ctrl.abort(), 75000);
        try {
          const res = await fetch('/api/activate', {
            method: 'POST',
            headers: {'Content-Type': 'application/json'},
            body: JSON.stringify({ tvCode: code, service: state.service }),
            signal: ctrl.signal
          });
          let data = null;
          try { data = await res.json(); } catch { data = null; }
          stBox.style.display = 'block';
          if (res.ok && data && data.ok) {
            stBox.className = 'alert alert-ok';
            stBox.innerHTML = '<strong>✓ Televisor activado correctamente</strong><div style="margin-top:4px;font-size:12px">' + esc(data.message || 'Tu televisor ya quedó vinculado.') + '</div>';
            input.value = '';
            renderCodeBoxes();
            loadData();
          } else {
            stBox.className = 'alert alert-err';
            const errMsg = (data && data.error) ? data.error : ('El servidor devolvió HTTP ' + res.status + '.');
            stBox.innerHTML = '<strong>No se pudo confirmar la activación</strong><div style="margin-top:4px;font-size:12px">' + esc(errMsg) + '</div>';
            loadData();
          }
          stBox.scrollIntoView({ behavior: 'smooth', block: 'nearest' });
        } catch (err) {
          stBox.style.display = 'block';
          stBox.className = 'alert alert-err';
          stBox.textContent = (err && err.name === 'AbortError')
            ? 'Tiempo de espera agotado. Revisa tu TV.'
            : 'Error de conexión con el servidor.';
        } finally {
          clearTimeout(abortId);
          btn.textContent = 'Activar Televisor';
          renderCodeBoxes();
        }
      });

      applyServiceTheme();
      loadData();
    })();
  </script>
</body>
</html>"""


def _read_store_unlocked() -> dict:
    DATA_FILE.parent.mkdir(parents=True, exist_ok=True)
    if not DATA_FILE.exists():
        return {"sessions": [], "prime_sessions": [], "logs": [], "settings": {"rotationMode": "round_robin"}}
    data = json.loads(DATA_FILE.read_text(encoding="utf-8"))
    data.setdefault("sessions", [])
    data.setdefault("prime_sessions", [])
    data.setdefault("logs", [])
    data.setdefault("settings", {"rotationMode": "round_robin"})
    legacy_us = data.pop("user_sessions", None)
    if isinstance(legacy_us, list) and legacy_us:
        seen_fps = {s.get("fingerprint") for s in data["sessions"] if s.get("fingerprint")}
        for us in legacy_us:
            if not isinstance(us, dict) or not us.get("cookies"):
                continue
            fp = us.get("fingerprint")
            if not fp:
                nid = next((c.get("value") for c in us["cookies"] if c.get("name") == "NetflixId" and c.get("value")), "")
                if nid:
                    fp = hashlib.sha256(nid.encode("utf-8", errors="ignore")).hexdigest()
            if fp and fp in seen_fps:
                continue
            if fp:
                seen_fps.add(fp)
            data["sessions"].append({
                "id": us.get("id") or str(uuid.uuid4()),
                "label": us.get("label") or "Cuenta importada",
                "format": us.get("format", "txt"),
                "fingerprint": fp or str(uuid.uuid4()),
                "cookies": us["cookies"],
                "status": us.get("status", "active"),
                "successCount": us.get("successCount", 0),
                "lastUsedAt": us.get("lastUsedAt", ""),
                "cleanBrowseAt": us.get("cleanBrowseAt", 0),
                "lastMessage": us.get("lastMessage", "Migrado de sesión previa."),
            })
    data.pop("keys", None)
    data.pop("sub_admins", None)
    return data


def _write_store_unlocked(data: dict) -> None:
    DATA_FILE.parent.mkdir(parents=True, exist_ok=True)
    tmp = DATA_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps(data), encoding="utf-8")
    tmp.replace(DATA_FILE)


def load_store() -> dict:
    lock_path = DATA_FILE.with_suffix(".lock")
    DATA_FILE.parent.mkdir(parents=True, exist_ok=True)
    with _STORE_LOCK:
        with open(lock_path, "a+") as lf:
            fcntl.flock(lf, fcntl.LOCK_SH)
            try:
                return _read_store_unlocked()
            finally:
                fcntl.flock(lf, fcntl.LOCK_UN)


def mutate_store(fn):
    lock_path = DATA_FILE.with_suffix(".lock")
    DATA_FILE.parent.mkdir(parents=True, exist_ok=True)
    with _STORE_LOCK:
        with open(lock_path, "a+") as lf:
            fcntl.flock(lf, fcntl.LOCK_EX)
            try:
                data = _read_store_unlocked()
                res = fn(data)
                _write_store_unlocked(data)
                return res
            finally:
                fcntl.flock(lf, fcntl.LOCK_UN)


def append_log(store: dict, entry: dict) -> None:
    store.setdefault("logs", []).insert(0, entry)
    store["logs"] = store["logs"][:120]


class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


_U_ESC_RE = re.compile(r"\\u([0-9a-fA-F]{4})")
_X_ESC_RE = re.compile(r"\\x([0-9a-fA-F]{2})")


def _u_repl_fn(m):
    try:
        return chr(int(m.group(1), 16))
    except Exception:
        return m.group(0)


def _x_repl_fn(m):
    try:
        return chr(int(m.group(1), 16))
    except Exception:
        return m.group(0)


def _decode_netflix_html(raw_html: str) -> str:
    if not raw_html:
        return ""
    txt = raw_html
    for _ in range(2):
        changed = False
        if "\\u" in txt:
            txt = _U_ESC_RE.sub(_u_repl_fn, txt)
            changed = True
        if "\\x" in txt:
            txt = _X_ESC_RE.sub(_x_repl_fn, txt)
            changed = True
        if '\\"' in txt or "\\/" in txt:
            txt = txt.replace('\\"', '"').replace("\\/", "/")
            changed = True
        if "&" in txt:
            try:
                txt2 = html_mod.unescape(txt)
                if txt2 != txt:
                    txt = txt2
                    changed = True
            except Exception:
                pass
        if not changed:
            break
    return txt


_PW_MGR_LOCK = threading.Lock()
_PW_EXEC = ThreadPoolExecutor(max_workers=1)
_PW_STATE = {"p": None, "browser": None, "uses": 0, "born": 0.0, "last_used": 0.0}
_PW_GEN = 0
_ACTIVATE_WAITERS = 0
_PW_REAPER_STARTED = False


def _get_cgroup_mem_mb() -> float:
    for p_cur in ("/sys/fs/cgroup/memory.current", "/sys/fs/cgroup/memory/memory.usage_in_bytes"):
        try:
            if os.path.exists(p_cur):
                with open(p_cur, "r", encoding="utf-8") as mf:
                    val = int(mf.read().strip())
                mb = val / (1024 * 1024)
                if 10 < mb < 4096:
                    return mb
        except Exception:
            pass
    return 0.0


def _get_descendant_pids(root_pid: int):
    children_map = {}
    ppid_map = {}
    try:
        uid = os.getuid()
        for entry in os.listdir("/proc"):
            if not entry.isdigit():
                continue
            pid = int(entry)
            try:
                if os.stat(f"/proc/{pid}").st_uid != uid:
                    continue
                with open(f"/proc/{pid}/stat", "rb") as sf:
                    raw = sf.read()
                rp = raw.rfind(b")")
                if rp == -1:
                    continue
                parts = raw[rp + 2:].split()
                if len(parts) >= 2:
                    ppid = int(parts[1])
                    ppid_map[pid] = ppid
                    children_map.setdefault(ppid, []).append(pid)
            except Exception:
                pass
    except Exception:
        return set(), ppid_map
    desc = set()
    stack = list(children_map.get(root_pid, ()))
    while stack:
        cur = stack.pop()
        if cur in desc or cur == root_pid:
            continue
        desc.add(cur)
        stack.extend(children_map.get(cur, ()))
    return desc, ppid_map


def _kill_zombie_chromium(kill_drivers: bool = False):
    try:
        my_pid = os.getpid()
        desc, ppid_map = _get_descendant_pids(my_pid)
        for pid, ppid in list(ppid_map.items()):
            if pid == my_pid:
                continue
            is_mine = pid in desc
            is_orphan = ppid == 1
            if not is_mine and not is_orphan:
                continue
            try:
                with open(f"/proc/{pid}/cmdline", "rb") as cf:
                    cmd = cf.read()
                if (b"chrom" in cmd or b"headless_shell" in cmd) and (
                    b"--disable-setuid-sandbox" in cmd or b"--type=" in cmd or b"--headless" in cmd
                ):
                    os.kill(pid, signal.SIGKILL)
                elif kill_drivers and is_mine and b"playwright" in cmd and (b"node" in cmd or b"cli.js" in cmd):
                    os.kill(pid, signal.SIGKILL)
            except Exception:
                pass
    except Exception:
        pass


def _close_pw_state(expected_gen: int | None = None, kill_drivers: bool = False):
    if expected_gen is not None and expected_gen != _PW_GEN:
        return
    b = _PW_STATE.get("browser")
    p = _PW_STATE.get("p")
    _PW_STATE["browser"] = None
    _PW_STATE["p"] = None
    _PW_STATE["uses"] = 0
    _PW_STATE["born"] = 0.0
    _PW_STATE["last_used"] = 0.0
    try:
        if b:
            b.close()
    except Exception:
        pass
    try:
        if p:
            p.stop()
    except Exception:
        pass
    if expected_gen is not None and expected_gen != _PW_GEN:
        return
    _kill_zombie_chromium(kill_drivers=kill_drivers)
    try:
        gc.collect()
    except Exception:
        pass


def _reset_pw_executor(expected_ex=None, kill_procs: bool = True):
    global _PW_EXEC, _PW_GEN
    with _PW_MGR_LOCK:
        if expected_ex is not None and _PW_EXEC is not expected_ex:
            return
        _PW_GEN += 1
        old = _PW_EXEC
        _PW_STATE["browser"] = None
        _PW_STATE["p"] = None
        _PW_STATE["uses"] = 0
        _PW_STATE["born"] = 0.0
        _PW_STATE["last_used"] = 0.0
        if kill_procs:
            _kill_zombie_chromium(kill_drivers=True)
        _PW_EXEC = ThreadPoolExecutor(max_workers=1)
    try:
        old.shutdown(wait=False, cancel_futures=True)
    except Exception:
        pass
    try:
        gc.collect()
    except Exception:
        pass


def _find_chromium_executable() -> str | None:
    for env_var in ("CHROMIUM_PATH", "PLAYWRIGHT_CHROMIUM_EXECUTABLE_PATH"):
        cand = os.environ.get(env_var, "").strip()
        if cand and os.path.exists(cand):
            return cand
    if os.path.exists("/data/data/com.termux"):
        for termux_bin in (
            "/data/data/com.termux/files/usr/bin/chromium",
            "/data/data/com.termux/files/usr/bin/chromium-browser",
            shutil.which("chromium"),
            shutil.which("chromium-browser"),
        ):
            if termux_bin and os.path.exists(termux_bin):
                return termux_bin
    return None


def _get_pw_browser():
    if sync_playwright is None:
        raise RuntimeError("playwright_missing")
    _start_pw_idle_reaper()
    now_m = time.monotonic()
    b = _PW_STATE.get("browser")
    p = _PW_STATE.get("p")
    uses = _PW_STATE.get("uses", 0)
    born = _PW_STATE.get("born", 0.0)
    try:
        too_old = born > 0 and (now_m - born) > 420
        too_used = uses >= 20
        mem_mb = _get_cgroup_mem_mb()
        too_mem = mem_mb > 395.0
        if p is not None and b is not None and b.is_connected() and not too_old and not too_used and not too_mem:
            _PW_STATE["uses"] = uses + 1
            _PW_STATE["last_used"] = now_m
            return b
    except Exception:
        pass
    _close_pw_state()
    p = sync_playwright().start()
    launch_kw = {
        "headless": True,
        "args": [
            "--no-sandbox",
            "--disable-setuid-sandbox",
            "--disable-dev-shm-usage",
            "--disable-gpu",
            "--disable-extensions",
            "--disable-background-networking",
            "--disable-background-timer-throttling",
            "--disable-site-isolation-trials",
            "--renderer-process-limit=1",
            "--disable-features=site-per-process,TranslateUI,MediaRouter,BackForwardCache,SpareRendererForSitePerProcess",
            "--mute-audio",
            "--no-first-run",
            "--blink-settings=imagesEnabled=false",
            "--js-flags=--max-old-space-size=144",
        ],
    }
    exe_path = _find_chromium_executable()
    if exe_path:
        launch_kw["executable_path"] = exe_path
    try:
        b = p.chromium.launch(**launch_kw)
    except Exception:
        try:
            p.stop()
        except Exception:
            pass
        _kill_zombie_chromium(kill_drivers=True)
        raise
    now_m = time.monotonic()
    _PW_STATE["p"] = p
    _PW_STATE["browser"] = b
    _PW_STATE["uses"] = 1
    _PW_STATE["born"] = now_m
    _PW_STATE["last_used"] = now_m
    return b


class _PwQueueBusyError(Exception):
    pass


_CLEAN_BROWSE_LOCK = threading.Lock()
_CLEAN_BROWSE_CACHE = {}


def _browse_cache_key(sess_or_cookies) -> str:
    if isinstance(sess_or_cookies, dict):
        return str(sess_or_cookies.get("fingerprint") or sess_or_cookies.get("id") or "")
    for c in (sess_or_cookies or []):
        if c.get("name") == "NetflixId" and c.get("value"):
            return hashlib.sha256(str(c.get("value")).encode("utf-8", errors="ignore")).hexdigest()[:24]
    pv_auth = sorted((c.get("name", ""), c.get("value", "")) for c in (sess_or_cookies or []) if _is_prime_auth_cookie(c.get("name", "")) and c.get("value"))
    if pv_auth:
        return hashlib.sha256("|".join(f"{k}={v}" for k, v in pv_auth).encode("utf-8", errors="ignore")).hexdigest()[:24]
    return ""


def _is_clean_browse_cached(sess_or_cookies, ttl: float = 14400.0) -> bool:
    if isinstance(sess_or_cookies, dict):
        cb_at = sess_or_cookies.get("cleanBrowseAt")
        if cb_at:
            try:
                if (time.time() - float(cb_at)) < ttl:
                    return True
            except Exception:
                pass
    key = _browse_cache_key(sess_or_cookies)
    if not key:
        return False
    with _CLEAN_BROWSE_LOCK:
        ts = _CLEAN_BROWSE_CACHE.get(key)
        if ts and (time.monotonic() - ts) < ttl:
            return True
        if ts:
            _CLEAN_BROWSE_CACHE.pop(key, None)
        return False


def _mark_clean_browse(sess_or_cookies):
    key = _browse_cache_key(sess_or_cookies)
    if not key:
        return
    now_m = time.monotonic()
    with _CLEAN_BROWSE_LOCK:
        _CLEAN_BROWSE_CACHE[key] = now_m
        if len(_CLEAN_BROWSE_CACHE) > 800:
            cutoff = now_m - 1200.0
            stale = [k for k, v in _CLEAN_BROWSE_CACHE.items() if v < cutoff]
            for k in stale:
                _CLEAN_BROWSE_CACHE.pop(k, None)


def _pw_submit(fn, timeout: float = 21.0):
    with _PW_MGR_LOCK:
        ex = _PW_EXEC
    started = [False]

    def _wrapped():
        started[0] = True
        return fn()

    fut = ex.submit(_wrapped)
    try:
        return fut.result(timeout=timeout)
    except Exception:
        if not started[0]:
            try:
                fut.cancel()
            except Exception:
                pass
            raise _PwQueueBusyError()
        _reset_pw_executor(expected_ex=ex, kill_procs=True)
        raise


def _start_pw_idle_reaper():
    global _PW_REAPER_STARTED
    if _PW_REAPER_STARTED:
        return
    _PW_REAPER_STARTED = True

    def _reaper():
        while True:
            time.sleep(45)
            try:
                last_u = _PW_STATE.get("last_used", 0.0)
                if _PW_STATE.get("browser") is not None and _ACTIVATE_WAITERS == 0 and last_u > 0 and (time.monotonic() - last_u) > 150:
                    def _close_idle():
                        lu = _PW_STATE.get("last_used", 0.0)
                        if _ACTIVATE_WAITERS == 0 and lu > 0 and (time.monotonic() - lu) > 150:
                            _close_pw_state()
                    _pw_submit(_close_idle, timeout=8)
            except Exception:
                pass

    threading.Thread(target=_reaper, daemon=True).start()


_STRICT_BILLING_MARKERS = [
    "restart your membership",
    "reiniciar tu membresía",
    "reiniciar membresía",
    "reactivar tu membresía",
    "finish sign-up",
    "completar suscripción",
    "account on hold",
    "your account is on hold",
    "membership is on hold",
    "cuenta suspendida",
    "membresía en pausa",
    "problema con tu pago",
    "hubo un problema con tu pago",
    "tuvimos un problema con tu pago",
    "problem with your payment",
    "el tiempo se acaba",
    "time's running out",
    "time is running out",
    "o tempo está acabando",
    "le temps presse",
    "il tempo sta per scadere",
    "die zeit läuft ab",
    "no pudimos procesar su pago",
    "no pudimos procesar tu pago",
    "no se pudo procesar su pago",
    "no se pudo procesar tu pago",
    "we couldn't process your payment",
    "we were unable to process your payment",
    "unable to process your payment",
    "não conseguimos processar o seu pagamento",
    "não foi possível processar seu pagamento",
    "nous n'avons pas pu traiter votre paiement",
    "pago pendiente",
    "pago rechazado",
    "tarjeta rechazada",
    "payment failed",
    "payment declined",
    "para seguir disfrutando de netflix",
    "para seguir accediendo a todo su contenido",
    "to keep enjoying netflix",
    "actualiza tu pago para seguir disfrutando",
    "actualiza tu información de pago para seguir",
    "actualice su información de pago para seguir",
    "actualiza tu información de pago",
    "actualice su información de pago",
    "actualiza tu forma de pago",
    "actualice su forma de pago",
    "actualiza tu método de pago",
    "actualice su método de pago",
    "actualizar método de pago",
    "no pudimos procesar el pago",
    "no hemos podido procesar",
    "hubo un problema con su pago",
    "tuvimos un problema con su pago",
    "problema con su pago",
    "problema con el pago",
    "para seguir disfrutando",
    "para seguir accediendo",
    "su cuenta está suspendida",
    "tu cuenta está suspendida",
    "renovar membresía",
    "renew your membership",
    "reactivate your membership",
    "membership has expired",
    "su membresía ha vencido",
    "tu membresía ha vencido",
    "el tiempo se agota",
    "update your payment information to continue",
    "update your payment details to keep",
]

_BROWSE_TV_BILLING_MARKERS = [
    "actualiza tu pago",
    "actualiza tu información de pago",
    "actualice su información de pago",
    "actualizar información de pago",
    "actualiza tu método de pago",
    "actualice su método de pago",
    "actualiza tu forma de pago",
    "actualice su forma de pago",
    "update your payment",
    "update payment",
    "atualize suas informações de pagamento",
    "atualize sua forma de pagamento",
    "por favor, actualice su",
    "por favor actualice su",
    "para seguir accediendo a todo su contenido",
    "información de pago",
    "payment information",
    "reintentar pago",
    "retry payment",
]

_BILLING_JSON_RE = re.compile(
    r'"membershipstatus"\s*:\s*"(payment_hold|paused|former_member|never_member|anonymous|cancelled|expired|in_grace_period|grace_period|past_due)"'
    r'|"(holdstatus|billingstatus|paymentstatus|paymentretrystatus|mopstatus|subscriptionstate|dunningstatus)"\s*:\s*"(payment_hold|in_grace_period|grace_period|past_due|failed|declined|payment_retry|retrying|soft_hold|hard_hold|hold|suspended|unpaid|recovery|dunning)"'
    r'|"(isingraceperiod|ingraceperiod|hasgraceperiod|paymenthold|ispaymenthold|haspaymenthold|isonhold|accountonhold|showaccountonhold|issofthold|softhold|hassofthold|ishardhold|hardhold|hashardhold|isbillinghold|hasbillinghold|billinghold|ispastdue|pastdue|haspastdue|hasfailedpayment|ispaymentfailed|paymentfailed|lastpaymentfailed|paymentfailure|hasretryablepaymentfailure|needspaymentupdate|mustupdatepayment|paymentupdaterequired|ismoprecovery|moprecoveryneeded|showmoprecoverybanner|hasunpaidbalance|isdunning|indunning)"\s*:\s*true'
    r'|"(graceperiodenddate|paymentretrydate|nextretrydate|billingholdreason|holdreason)"\s*:\s*(?:"[^"]{2,}"|\d{8,})'
    r'|"(messagename|templateid|messageid|flowname|umatype|screenid|flowkey|serverstate|navigationmarker)"\s*:\s*"[^"]*(payment_?hold|grace_?period|past_?due|mop_?recovery|billing_?hold|update_?payment|payment_?failed|hold_?interstitial|payment_?retry|dunning|suspend|unpaid|decline|retry|hold|grace|payment|mop|billing)[^"]*"',
    re.IGNORECASE,
)

_HOUSEHOLD_JSON_RE = re.compile(
    r'"(messagename|templateid|messageid)"\s*:\s*"[^"]*(household|sms|verifyphone|challenge|travel)[^"]*"',
    re.IGNORECASE,
)

_HOUSEHOLD_MARKERS = [
    "actualiza tu cuenta",
    "te enviaremos un sms",
    "para que puedas completar el proceso en la web",
    "enviarme sms",
    "hogar de netflix",
    "tu hogar con netflix",
    "actualizar tu hogar",
    "netflix household",
    "dispositivo no forma parte",
    "not part of your netflix household",
]

_SATURATION_MARKERS = [
    "tu cuenta está siendo utilizada por demasiadas personas",
    "está siendo utilizada por demasiadas personas",
    "detenga la reproducción y seleccione otra pantalla",
    "seleccione otra pantalla",
    "demasiadas personas están usando",
    "demasiadas personas están viendo",
    "demasiadas personas usando",
    "demasiados dispositivos",
    "tu cuenta está en uso en demasiados",
    "alcanzó el límite de pantallas",
    "límite de pantallas",
    "límite de dispositivos",
    "otro dispositivo está usando",
    "alguien más está usando",
    "alguien más está viendo",
    "no puedes ver netflix en este momento",
    "your account is in use by too many",
    "too many people are using",
    "too many people are watching",
    "stop playing on another device",
    "select another screen",
    "account is in use on too many",
    "too many devices are using",
    "too many streams",
    "screen limit reached",
    "someone else is using",
    "ihr konto wird von zu vielen personen",
    "ihr konto wird derzeit von zu vielen personen",
    "wiedergabe auf einem anderen gerät",
    "sua conta está sendo usada por muitas pessoas",
    "muitas pessoas estão usando",
    "votre compte est utilisé par trop de personnes",
    "il tuo account è utilizzato da troppe persone",
    "hesabınızı çok fazla kişi kullanıyor",
    "zbyt wiele osób korzysta",
    "tvq-pb-101",
    "nses-500",
]


def _has_billing_text(txt: str, html: str = "", include_browse_only: bool = True) -> bool:
    low_t = (txt or "").lower()
    low_h = (html or "").lower()
    if html and _BILLING_JSON_RE.search(html):
        return True
    if any(m in low_t for m in _STRICT_BILLING_MARKERS):
        return True
    if low_h and any(m in low_h for m in _STRICT_BILLING_MARKERS):
        return True
    if include_browse_only:
        if any(m in low_t for m in _BROWSE_TV_BILLING_MARKERS):
            return True
        if low_h and any(m in low_h for m in _BROWSE_TV_BILLING_MARKERS):
            return True
    if ("ahora no" in low_t or "not now" in low_t) and any(
        w in low_t for w in ("pago", "payment", "tarjeta", "card", "mastercard", "visa", "amex", "disfrutando de netflix", "contenido favorito", "procesar", "actualiz", "update")
    ):
        return True
    if ("no pudimos procesar" in low_t or "no se pudo procesar" in low_t or "unable to process" in low_t or "couldn't process" in low_t) and any(
        w in low_t for w in ("pago", "payment", "tarjeta", "card", "mastercard", "visa", "amex", "suscrip", "membres")
    ):
        return True
    return False


_HTTP_SSL_CTX = ssl.create_default_context()
_BLOCK_HEAVY_RE = re.compile(
    r"(google-analytics|googletagmanager|doubleclick|sentry\.io|nr-data|cookielaw|onetrust|"
    r"nflxvideo\.com|nflximg\.net/.*\.(?:jpg|jpeg|webp|png|mp4|webm|avif)|"
    r"\.(?:mp4|webm|m4v|mov|woff2?|ttf|otf|avif)(?:$|\?))",
    re.IGNORECASE,
)


def _safe_route_abort(route):
    try:
        route.abort()
    except Exception:
        pass


def _verify_accounts_playwright_batch(cookies_list: list, deadline: float | None = None) -> list:
    """Verifica 2 cuentas en paralelo por tanda dentro de Chromium (/browse + /tv2)."""
    n = len(cookies_list)
    results = [None] * n
    if not cookies_list:
        return results

    def _run_group(group_cookies: list):
        browser = _get_pw_browser()
        tabs = []

        def _close_tab(t):
            p = t.get("page")
            c = t.get("ctx")
            t["page"] = None
            t["ctx"] = None
            if p is not None:
                try:
                    p.close()
                except Exception:
                    pass
            if c is not None:
                try:
                    c.close()
                except Exception:
                    pass

        try:
            for g_idx, ck in enumerate(group_cookies):
                if not ck:
                    continue
                ctx = browser.new_context(locale="es-ES")
                try:
                    ctx.route(_BLOCK_HEAVY_RE, _safe_route_abort)
                except Exception:
                    pass
                ctx.add_cookies(ck)
                page = ctx.new_page()
                tabs.append({
                    "g_idx": g_idx,
                    "ck": ck,
                    "ctx": ctx,
                    "page": page,
                    "res": None,
                    "browse_ok": False,
                    "p_cnt": 0,
                    "p_idx": 0,
                })

            # Fase 1: cargar /browse en todas las pestañas activas
            for t in tabs:
                if t["res"] is not None:
                    continue
                try:
                    t["page"].goto("https://www.netflix.com/browse", wait_until="domcontentloaded", timeout=5000)
                    url_b = t["page"].url.lower()
                    if "/login" in url_b:
                        t["res"] = {"valid": False, "hasSubscription": False, "reason": "expired", "message": "Cookies expiradas en Netflix."}
                        _close_tab(t)
                    elif "/signup" in url_b or "/planform" in url_b or "/simplemember/hold" in url_b or "/paymenthold" in url_b or "/account/hold" in url_b:
                        t["res"] = {"valid": False, "hasSubscription": False, "reason": "no_subscription", "message": "Sin suscripción activa o cuenta en espera de pago."}
                        _close_tab(t)
                except Exception as exc_b:
                    t["res"] = {"valid": False, "hasSubscription": False, "reason": "net_error", "message": f"Error abriendo browse: {exc_b}"}
                    _close_tab(t)

            # Fase 2: seleccionar perfil en pestañas vivas
            for t in tabs:
                if t["res"] is not None:
                    continue
                try:
                    prof_btns = t["page"].locator(".choose-profile a.profile-link, a.profile-link, [data-uia='profile-link'], .profile-gate-container a, li.profile a")
                    t["p_cnt"] = prof_btns.count()
                    for idx in range(min(2, t["p_cnt"])):
                        try:
                            cand = prof_btns.nth(idx)
                            if cand.is_visible():
                                cand.click(timeout=1200)
                                t["p_idx"] = idx
                                break
                        except Exception:
                            pass
                except Exception:
                    t["p_cnt"] = 0

            # Fase 3: esperar en paralelo a que aparezcan avisos CLCS/UMA o cargue el catálogo
            _BROWSE_SNAP_JS = """() => {
                const b = document.body;
                const txt = b ? (b.innerText || '') : '';
                const m = document.querySelector("[role='dialog'], [data-uia*='uma'], [data-uia*='clcs'], .nf-modal, .uma-modal");
                let modalTxt = '';
                if (m) {
                    const st = getComputedStyle(m);
                    const r = m.getBoundingClientRect();
                    if (st.display !== 'none' && st.visibility !== 'hidden' && st.opacity !== '0' && r.width > 0 && r.height > 0) {
                        modalTxt = m.innerText || '';
                    }
                }
                const hasPin = !!document.querySelector("[data-uia='profile-pin-prompt'], .pin-input-container");
                const hasCat = !!document.querySelector("[data-uia='billboard'], .lolomoRow, .title-card");
                return { txt, modalTxt, hasPin, hasCat };
            }"""
            for tick in range(5):
                pending_browse = [t for t in tabs if t["res"] is None and not t["browse_ok"]]
                if not pending_browse:
                    break
                try:
                    pending_browse[0]["page"].wait_for_timeout(150)
                except Exception:
                    pass
                for t in pending_browse:
                    if t["res"] is not None or t["browse_ok"]:
                        continue
                    pg = t["page"]
                    try:
                        url_b2 = pg.url.lower()
                        if "/login" in url_b2:
                            t["res"] = {"valid": False, "hasSubscription": False, "reason": "expired", "message": "Cookies expiradas en Netflix."}
                            _close_tab(t)
                            continue
                        if "/signup" in url_b2 or "/planform" in url_b2 or "/simplemember/hold" in url_b2 or "/paymenthold" in url_b2 or "/account/hold" in url_b2:
                            t["res"] = {"valid": False, "hasSubscription": False, "reason": "no_subscription", "message": "Sin suscripción activa o cuenta en espera de pago."}
                            _close_tab(t)
                            continue

                        try:
                            snap = pg.evaluate(_BROWSE_SNAP_JS) or {}
                        except Exception:
                            snap = {}
                        txt_b = str(snap.get("txt") or "").lower()
                        modal_txt = str(snap.get("modalTxt") or "").lower()
                        combined_txt = txt_b + ("\n" + modal_txt if modal_txt else "")
                        has_pin = bool(snap.get("hasPin"))
                        has_cat = bool(snap.get("hasCat"))

                        min_cat_tick = 2 if t["p_cnt"] > 0 else 1
                        cat_ready = (tick >= min_cat_tick) and not modal_txt and has_cat

                        html_b = ""
                        if tick == 0 or modal_txt or cat_ready or tick == 4:
                            try:
                                html_b = _decode_netflix_html(pg.content() or "")
                            except Exception:
                                html_b = ""

                        if _has_billing_text(combined_txt, html_b, include_browse_only=True):
                            t["res"] = {"valid": False, "hasSubscription": False, "reason": "billing_error", "message": "Cuenta con error de pago o período de gracia ('El tiempo se acaba')."}
                            _close_tab(t)
                            continue
                        if (html_b and _HOUSEHOLD_JSON_RE.search(html_b)) or any(m in combined_txt for m in _HOUSEHOLD_MARKERS):
                            t["res"] = {"valid": False, "hasSubscription": False, "reason": "household_error", "message": "Cuenta pide verificación por SMS o Hogar de Netflix."}
                            _close_tab(t)
                            continue
                        if any(m in combined_txt for m in _SATURATION_MARKERS):
                            t["res"] = {"valid": False, "hasSubscription": True, "reason": "saturated", "message": "Cuenta saturada (demasiadas personas/dispositivos usando la cuenta)."}
                            _close_tab(t)
                            continue

                        if tick == 1 and has_pin and t["p_cnt"] > 1 and t["p_idx"] == 0:
                            try:
                                pg.goto("https://www.netflix.com/browse", wait_until="domcontentloaded", timeout=4000)
                                cand2 = pg.locator(".choose-profile a.profile-link, a.profile-link, [data-uia='profile-link'], .profile-gate-container a, li.profile a").nth(1)
                                if cand2.is_visible():
                                    cand2.click(timeout=1200)
                                    t["p_idx"] = 1
                                    continue
                            except Exception:
                                pass

                        if cat_ready:
                            t["browse_ok"] = True
                    except Exception:
                        pass

            # Fase 4: validar /tv2 solo en cuentas que pasaron /browse limpias (y ceder si hay activación esperando)
            for t in tabs:
                if _ACTIVATE_WAITERS > 0:
                    break
                if t["res"] is not None:
                    continue
                pg = t["page"]
                try:
                    pg.goto("https://www.netflix.com/tv2", wait_until="domcontentloaded", timeout=4200)
                except Exception as exc_tv:
                    t["res"] = {"valid": False, "hasSubscription": False, "reason": "net_error", "message": f"Error abriendo tv2: {exc_tv}"}
                    _close_tab(t)
                    continue

                url_tv = pg.url.lower()
                if "/login" in url_tv:
                    t["res"] = {"valid": False, "hasSubscription": False, "reason": "expired", "message": "Cookies expiradas en Netflix (tv2)."}
                    _close_tab(t)
                    continue
                if "/signup" in url_tv or "/planform" in url_tv or "/simplemember/hold" in url_tv or "/paymenthold" in url_tv or "/account/hold" in url_tv:
                    t["res"] = {"valid": False, "hasSubscription": False, "reason": "no_subscription", "message": "Sin suscripción activa o cuenta en espera de pago."}
                    _close_tab(t)
                    continue

                pin_loc = pg.locator("input[data-uia='pin-input'], input[name='code'], input[type='tel'], input[inputmode='numeric'], input[maxlength='8']").first
                pin_ok = False
                try:
                    pin_loc.wait_for(state="visible", timeout=1400)
                    pin_ok = True
                except Exception:
                    pin_ok = False

                try:
                    txt_tv = (pg.locator("body").inner_text() or "").lower()
                except Exception:
                    txt_tv = ""
                try:
                    html_tv = _decode_netflix_html(pg.content() or "")
                except Exception:
                    html_tv = ""

                if _has_billing_text(txt_tv, html_tv, include_browse_only=True):
                    t["res"] = {"valid": False, "hasSubscription": False, "reason": "billing_error", "message": "Cuenta con error de pago o período de gracia ('El tiempo se acaba')."}
                elif _HOUSEHOLD_JSON_RE.search(html_tv) or any(m in txt_tv for m in _HOUSEHOLD_MARKERS):
                    t["res"] = {"valid": False, "hasSubscription": False, "reason": "household_error", "message": "Cuenta pide verificación por SMS o Hogar de Netflix."}
                elif any(m in txt_tv for m in _SATURATION_MARKERS):
                    t["res"] = {"valid": False, "hasSubscription": True, "reason": "saturated", "message": "Cuenta saturada (demasiadas personas/dispositivos usando la cuenta)."}
                elif "/login" in pg.url.lower():
                    t["res"] = {"valid": False, "hasSubscription": False, "reason": "expired", "message": "Cookies expiradas en Netflix (tv2)."}
                elif not pin_ok:
                    t["res"] = {"valid": False, "hasSubscription": False, "reason": "no_subscription", "message": "La cuenta no habilita activación de TV en netflix.com/tv2."}
                else:
                    _mark_clean_browse(t["ck"])
                    t["res"] = {"valid": True, "hasSubscription": True, "reason": "active", "message": "Sesión activa verificada en Netflix (/browse y /tv2)."}
                _close_tab(t)

            return [t["res"] for t in tabs]
        finally:
            for t in tabs:
                _close_tab(t)

    idx_cur = 0
    while idx_cur < n:
        if _ACTIVATE_WAITERS > 0:
            break
        rem_dl = None
        if deadline is not None:
            rem_dl = deadline - time.monotonic()
            if rem_dl < 5.5:
                break
        mem_now = _get_cgroup_mem_mb()
        rem_cnt = n - idx_cur
        if mem_now >= 395.0 or rem_cnt == 1:
            grp_sz = 1
        elif mem_now > 0 and mem_now < 290.0 and rem_cnt >= 3:
            grp_sz = 3
        else:
            grp_sz = 2
        grp = cookies_list[idx_cur:idx_cur + grp_sz]
        try:
            grp_timeout = 15.0 if rem_dl is None else min(15.0, max(6.0, rem_dl + 2.0))
            grp_res = _pw_submit(lambda g=grp: _run_group(g), timeout=grp_timeout)
            for j, r in enumerate(grp_res or []):
                results[idx_cur + j] = r
        except Exception:
            break
        idx_cur += grp_sz
    return results


def _verify_account_playwright_fast(cookies: list) -> dict | None:
    if not cookies or _ACTIVATE_WAITERS > 0:
        return None
    res_list = _verify_accounts_playwright_batch([cookies])
    return res_list[0] if res_list else None


_AUDIT_LOCK = threading.Lock()
_AUDIT_QUEUE = []
_AUDIT_RUNNING = False


def _audit_sessions_pw_async(ids: list, bucket: str = "sessions"):
    global _AUDIT_RUNNING
    if not ids:
        return
    with _AUDIT_LOCK:
        existing = set(_AUDIT_QUEUE)
        for sid in ids[:500]:
            item = (bucket, sid)
            if item not in existing and len(_AUDIT_QUEUE) < 500:
                _AUDIT_QUEUE.append(item)
                existing.add(item)
        if _AUDIT_RUNNING or not _AUDIT_QUEUE:
            return
        _AUDIT_RUNNING = True

    def _worker():
        global _AUDIT_RUNNING
        while True:
            with _AUDIT_LOCK:
                if not _AUDIT_QUEUE:
                    _AUDIT_RUNNING = False
                    return
                bucket_name, sid = _AUDIT_QUEUE.pop(0)
            while _ACTIVATE_WAITERS > 0:
                time.sleep(0.8)
            try:
                store = load_store()
                sess_obj = next((s for s in store.get(bucket_name, []) if s.get("id") == sid), None)
                if sess_obj and _ACTIVATE_WAITERS == 0:
                    if bucket_name == "prime_sessions":
                        chk = _verify_prime_account_playwright_fast(sess_obj.get("cookies") or [], sess_obj.get("primeDomain") or "www.primevideo.com")
                    else:
                        chk = _verify_account_playwright_fast(sess_obj.get("cookies") or [])
                    if chk is not None:
                        if chk.get("valid"):
                            _mark_clean_browse(sess_obj)
                            now_cb = int(time.time())
                            def _mark_ok(st):
                                for item in st.get(bucket_name, []):
                                    if item.get("id") == sid:
                                        item["cleanBrowseAt"] = now_cb
                            mutate_store(_mark_ok)
                        else:
                            def _rm(st):
                                st[bucket_name] = [s for s in st.get(bucket_name, []) if s.get("id") != sid]
                            mutate_store(_rm)
            except Exception:
                pass
            time.sleep(1.0)

    threading.Thread(target=_worker, daemon=True).start()


def verify_cookie_session_http(cookies_or_sess, deep_pw: bool = False, http_timeout: float = 5.5, fast_batch: bool = False) -> dict:
    if isinstance(cookies_or_sess, str):
        raw_lower = cookies_or_sess.lower()
        if any(m in raw_lower for m in ["el tiempo se acaba", "actualiza tu pago", "update payment", "time's running out", "problema con tu pago", "no pudimos procesar"]):
            return {"valid": False, "hasSubscription": False, "reason": "billing_error", "message": "Cuenta con alerta de pago o vencida ('El tiempo se acaba')."}

    cookies = cookies_or_sess.get("cookies", []) if isinstance(cookies_or_sess, dict) else cookies_or_sess
    has_nid = any(c.get("name") == "NetflixId" and c.get("value") for c in cookies)
    if not has_nid:
        return {"valid": False, "hasSubscription": False, "reason": "no_cookie", "message": "No contiene cookie NetflixId."}
    has_secure_nid = any(c.get("name") == "SecureNetflixId" and c.get("value") for c in cookies)

    safe_pairs = []
    for c in cookies:
        try:
            cname = str(c.get("name") or "").replace("\r", "").replace("\n", "").strip()
            cval = str(c.get("value") or "").replace("\r", "").replace("\n", "")
            if not cname:
                continue
            cname.encode("latin-1")
            cval.encode("latin-1")
            safe_pairs.append(f"{cname}={cval}")
        except Exception:
            continue
    cookie_header = "; ".join(safe_pairs)
    if not cookie_header:
        return {"valid": False, "hasSubscription": False, "reason": "no_cookie", "message": "Cookies con formato o caracteres inválidos."}

    strict_billing_markers = _STRICT_BILLING_MARKERS
    browse_tv_billing_markers = _BROWSE_TV_BILLING_MARKERS
    billing_json_re = _BILLING_JSON_RE
    household_json_re = _HOUSEHOLD_JSON_RE
    household_markers = _HOUSEHOLD_MARKERS
    saturation_markers = _SATURATION_MARKERS

    conn_box = {"conn": None, "host": ""}

    def _close_conn():
        c_old = conn_box.get("conn")
        conn_box["conn"] = None
        conn_box["host"] = ""
        if c_old is not None:
            try:
                c_old.close()
            except Exception:
                pass

    def _fetch_keepalive(url: str, extra_headers: dict | None = None, timeout_val: float = http_timeout):
        parsed = urllib.parse.urlparse(url)
        host = parsed.netloc or "www.netflix.com"
        path = (parsed.path or "/") + (("?" + parsed.query) if parsed.query else "")
        headers = {
            "Host": host,
            "Cookie": cookie_header,
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Accept-Language": "es-419,es;q=0.9,en;q=0.8",
            "Accept-Encoding": "gzip",
            "Connection": "keep-alive",
        }
        if extra_headers:
            headers.update(extra_headers)
        for attempt in range(2):
            conn = conn_box["conn"]
            if conn is None or conn_box["host"] != host:
                _close_conn()
                conn = http.client.HTTPSConnection(host, timeout=timeout_val, context=_HTTP_SSL_CTX)
                conn_box["conn"] = conn
                conn_box["host"] = host
            try:
                conn.request("GET", path, headers=headers)
                resp = conn.getresponse()
                raw_bytes = resp.read()
                status = resp.status
                loc = resp.getheader("Location") or ""
                enc = (resp.getheader("Content-Encoding") or "").lower()
                conn_hdr = (resp.getheader("Connection") or "").lower()
                if "close" in conn_hdr:
                    _close_conn()
                if "gzip" in enc and raw_bytes:
                    try:
                        raw_bytes = gzip.decompress(raw_bytes)
                    except Exception:
                        pass
                return status, loc, raw_bytes.decode("utf-8", errors="ignore")
            except (http.client.RemoteDisconnected, http.client.BadStatusLine, BrokenPipeError, ConnectionResetError, OSError):
                _close_conn()
                if attempt == 0:
                    continue
                raise

    def _probe(start_url: str, max_hops: int = 4, check_browse_only_markers: bool = True, ignore_login_redirect: bool = False, return_html: bool = False, allow_account_strict: bool = True):
        cur_url = start_url
        for _ in range(max_hops):
            try:
                status, loc, raw_html = _fetch_keepalive(cur_url)
                if 300 <= status < 400:
                    loc_low = loc.lower()
                    if "/login" in loc_low:
                        if ignore_login_redirect:
                            res_ok = {"valid": True, "hasSubscription": True, "reason": "skipped_reauth", "message": "Sesión verificada."}
                            if return_html:
                                res_ok["html"] = ""
                            return res_ok
                        return {"valid": False, "hasSubscription": False, "reason": "expired", "message": "Cookies expiradas (redirigió a login)."}
                    if "/signup" in loc_low or "/planform" in loc_low or "/nm/" in loc_low or "/simplemember/hold" in loc_low or "/paymenthold" in loc_low or "/account/hold" in loc_low:
                        return {"valid": False, "hasSubscription": False, "reason": "no_subscription", "message": "Sin suscripción activa en Netflix."}
                    if loc:
                        cur_url = urllib.parse.urljoin(cur_url, loc)
                        continue
                if status >= 400:
                    if ignore_login_redirect:
                        res_ok = {"valid": True, "hasSubscription": True, "reason": "skipped_extra", "message": "Sesión verificada."}
                        if return_html:
                            res_ok["html"] = ""
                        return res_ok
                    return {"valid": False, "hasSubscription": False, "reason": "http_error", "message": f"Netflix respondió HTTP {status}."}

                decoded = _decode_netflix_html(raw_html)
                lower = decoded.lower()
                final_low = cur_url.lower()
                if "/login" in final_low or 'action="/login"' in lower or 'id="id_userloginid"' in lower:
                    if ignore_login_redirect:
                        res_ok = {"valid": True, "hasSubscription": True, "reason": "skipped_reauth", "message": "Sesión verificada."}
                        if return_html:
                            res_ok["html"] = ""
                        return res_ok
                    return {"valid": False, "hasSubscription": False, "reason": "expired", "message": "Cookies expiradas en Netflix."}
                if "/signup" in final_low or "/planform" in final_low or "/simplemember/hold" in final_low or "/paymenthold" in final_low or "/account/hold" in final_low:
                    return {"valid": False, "hasSubscription": False, "reason": "no_subscription", "message": "Sin suscripción activa o cuenta en espera de pago."}
                if '"isSignedIn":false' in decoded or '"isAnonymous":true' in decoded:
                    if ignore_login_redirect:
                        res_ok = {"valid": True, "hasSubscription": True, "reason": "skipped_reauth", "message": "Sesión verificada."}
                        if return_html:
                            res_ok["html"] = ""
                        return res_ok
                    return {"valid": False, "hasSubscription": False, "reason": "expired", "message": "Sesión cerrada en Netflix."}
                markers_to_check = strict_billing_markers if allow_account_strict else [m for m in strict_billing_markers if m not in ("actualiza tu información de pago", "actualice su información de pago")]
                if billing_json_re.search(decoded) or any(marker in lower for marker in markers_to_check) or (check_browse_only_markers and any(marker in lower for marker in browse_tv_billing_markers)):
                    return {"valid": False, "hasSubscription": False, "reason": "billing_error", "message": "Cuenta con error de pago o período de gracia ('El tiempo se acaba')."}
                if household_json_re.search(decoded) or any(marker in lower for marker in household_markers):
                    return {"valid": False, "hasSubscription": False, "reason": "household_error", "message": "Cuenta pide verificación por SMS o Hogar de Netflix."}
                if any(marker in lower for marker in saturation_markers):
                    return {"valid": False, "hasSubscription": True, "reason": "saturated", "message": "Cuenta saturada (demasiadas personas/dispositivos usando la cuenta)."}
                res_ok = {"valid": True, "hasSubscription": True, "reason": "active", "message": "Sesión activa verificada en Netflix."}
                if return_html:
                    res_ok["html"] = decoded
                return res_ok
            except Exception as e:
                if ignore_login_redirect:
                    res_ok = {"valid": True, "hasSubscription": True, "reason": "skipped_extra", "message": "Sesión verificada."}
                    if return_html:
                        res_ok["html"] = ""
                    return res_ok
                return {"valid": False, "hasSubscription": False, "reason": "net_error", "message": f"Error al verificar: {e}"}
        return {"valid": False, "hasSubscription": False, "reason": "redirect_loop", "message": "Demasiadas redirecciones al verificar."}

    def _probe_uma_api(build_id: str):
        if not build_id:
            return None
        qs = urllib.parse.urlencode([
            ("path", '["uma"]'),
            ("path", '["ums"]'),
            ("path", '["clcs"]'),
            ("path", '["uma",["banner","interstitial","blocking","dialog"]]'),
            ("path", '["memberContext"]'),
            ("path", '["userInfo"]'),
            ("path", '["account","membershipStatus"]'),
            ("path", '["account","inGracePeriod"]'),
            ("path", '["account","holdStatus"]'),
            ("path", '["account","paymentHold"]'),
            ("path", '["account","isPastDue"]'),
            ("path", '["account","mopStatus"]'),
        ])
        url = f"https://www.netflix.com/nq/website/memberapi/{urllib.parse.quote(build_id, safe='')}/pathEvaluator?{qs}"
        try:
            status, _, body_txt = _fetch_keepalive(
                url,
                extra_headers={"Referer": "https://www.netflix.com/browse", "Accept": "application/json, text/plain, */*"},
                timeout_val=min(4.0, http_timeout),
            )
            if status >= 400:
                return None
            dec = _decode_netflix_html(body_txt)
            low = dec.lower()
            if '"isSignedIn":false' in dec or '"isAnonymous":true' in dec:
                return None
            if _has_billing_text(low, dec, include_browse_only=True):
                return {"valid": False, "hasSubscription": False, "reason": "billing_error", "message": "Cuenta con error de pago o período de gracia ('El tiempo se acaba')."}
            if household_json_re.search(dec) or any(m in low for m in household_markers):
                return {"valid": False, "hasSubscription": False, "reason": "household_error", "message": "Cuenta pide verificación por SMS o Hogar de Netflix."}
            if any(m in low for m in saturation_markers):
                return {"valid": False, "hasSubscription": True, "reason": "saturated", "message": "Cuenta saturada (demasiadas personas/dispositivos usando la cuenta)."}
        except Exception:
            return None
        return None

    try:
        res_browse = _probe("https://www.netflix.com/browse", max_hops=4, check_browse_only_markers=True, ignore_login_redirect=False, return_html=True, allow_account_strict=True)
        if not res_browse.get("valid"):
            return res_browse

        browse_html = res_browse.get("html") or ""
        m_bid = re.search(r'"(?:BUILD_IDENTIFIER|shaktiBuildIdentifier)"\s*:\s*"([^"]+)"', browse_html)
        build_id = m_bid.group(1).strip() if m_bid else ""

        if build_id:
            res_uma = _probe_uma_api(build_id)
            if res_uma and not res_uma.get("valid"):
                return res_uma

        res_tv = _probe("https://www.netflix.com/tv2", 3, True, False, False, True)
        if not res_tv.get("valid"):
            return res_tv

        res_mem = None
        if not fast_batch:
            res_mem = _probe("https://www.netflix.com/account/membership", 4, False, not has_secure_nid, True, False)
            if not res_mem.get("valid"):
                return res_mem

        if not fast_batch:
            res_mop = _probe("https://www.netflix.com/simplemember/managepayment", 4, False, True, False, False)
            if not res_mop.get("valid"):
                return res_mop

        res_dev = _probe("https://www.netflix.com/manageaccountaccess", 4, False, True, True, False) if has_secure_nid else None
        if res_dev and not res_dev.get("valid"):
            return res_dev

        acc_html = ((res_mem or {}).get("html") or "") + "\n" + browse_html
        dev_html = (res_dev or {}).get("html") or ""
        if dev_html:
            m_streams = re.search(r'"(?:maxConcurrentStreams|maxStreams|concurrentStreams)"\s*:\s*(\d+)', acc_html + "\n" + dev_html, re.IGNORECASE)
            if m_streams:
                max_streams = max(1, min(8, int(m_streams.group(1))))
            elif re.search(r'"(?:planName|localizedPlanName|currentPlanName)"\s*:\s*"[^"]*(?:basic|básico|basico|basis)[^"]*"', acc_html, re.IGNORECASE):
                max_streams = 1
            elif re.search(r'"(?:planName|localizedPlanName|currentPlanName)"\s*:\s*"[^"]*(?:standard|estándar|estandar)[^"]*"', acc_html, re.IGNORECASE):
                max_streams = 2
            else:
                max_streams = 4

            streaming_cnt = len(re.findall(r'"(?:isCurrentlyActive|currentlyActive|isStreaming|activeNow)"\s*:\s*true', dev_html, re.IGNORECASE))
            if streaming_cnt >= max_streams:
                return {"valid": False, "hasSubscription": True, "reason": "saturated", "message": f"Cuenta saturada ({streaming_cnt} pantallas activas ahora para plan de {max_streams})."}

            raw_ts = re.findall(r'"(?:lastUsedTimestamp|lastUsedTime|latestActivityTime|lastActivityTime|lastUsedEpoch)"\s*:\s*(\d{10,13})', dev_html, re.IGNORECASE)
            buckets = set()
            for val in raw_ts:
                sec = int(val) / 1000.0 if len(val) >= 13 else float(int(val))
                buckets.add(int(sec // 10))
            now_s = time.time()
            active_30m = sum(1 for b in buckets if 0 <= (now_s - b * 10) <= 1800)
            active_24h = sum(1 for b in buckets if 0 <= (now_s - b * 10) <= 86400)
            unique_esns = set(re.findall(r'"esn"\s*:\s*"([^"]+)"', dev_html, re.IGNORECASE))

            if active_30m >= max_streams:
                return {"valid": False, "hasSubscription": True, "reason": "saturated", "message": f"Cuenta saturada ({active_30m} pantallas activas en los últimos 30 min para plan de {max_streams})."}
            if active_24h >= max(6, max_streams * 2):
                return {"valid": False, "hasSubscription": True, "reason": "saturated", "message": f"Cuenta muy compartida/saturada ({active_24h} dispositivos activos hoy)."}
            if len(unique_esns) >= max(8, max_streams * 3) and active_24h >= max_streams:
                return {"valid": False, "hasSubscription": True, "reason": "saturated", "message": f"Cuenta saturada ({len(unique_esns)} dispositivos vinculados y actividad reciente)."}
    finally:
        _close_conn()

    if deep_pw:
        pw_res = _verify_account_playwright_fast(cookies)
        if pw_res is None:
            return {"valid": False, "hasSubscription": False, "reason": "pw_unverified", "message": "No se pudo confirmar en el navegador si la cuenta tiene alertas de pago; intenta de nuevo."}
        if not pw_res.get("valid"):
            return pw_res
        return pw_res

    return {"valid": True, "hasSubscription": True, "reason": "active", "message": res_browse.get("message", "Sesión activa verificada en Netflix.")}


@app.get("/")
def index():
    return render_template_string(PUBLIC_HTML)


@app.get("/admin")
@app.get("/logout-key")
@app.post("/validate-key")
def legacy_open_redirect():
    return redirect("/")


_PRIME_BILLING_MARKERS = (
    "update your payment method",
    "update payment method",
    "payment declined",
    "payment failed",
    "membership is on hold",
    "prime membership is on hold",
    "your membership is on hold",
    "membership has expired",
    "your prime membership has expired",
    "actualiza tu método de pago",
    "actualiza tu metodo de pago",
    "actualice su método de pago",
    "actualizar método de pago",
    "problema con tu pago",
    "problema con su pago",
    "pago rechazado",
    "membresía en pausa",
    "membresia en pausa",
    "membresía ha expirado",
    "membresia ha expirado",
    "suscripción cancelada",
    "revise your payment",
)

_PRIME_AUTH_MARKERS = (
    "two-step verification",
    "verificación en dos pasos",
    "verificacion en dos pasos",
    "enter verification code",
    "verify your identity",
    "verifica tu identidad",
    "código de verificación",
    "codigo de verificacion",
    "one time password",
    "account locked",
    "cuenta bloqueada",
    "suspicious activity",
    "actividad sospechosa",
    "password reset",
)

_PRIME_NO_SUB_MARKERS = (
    "not a prime member",
    "no eres miembro de prime",
    "no tienes una suscripción activa",
    "no tienes una suscripcion activa",
    "your prime membership has ended",
    "tu membresía de prime ha terminado",
    "tu membresia de prime ha terminado",
    "renueva tu suscripción a prime",
    "renueva tu suscripcion a prime",
    "reactivate prime",
    "reactivar prime",
    "reactivate your prime membership",
)

_PRIME_BOT_MARKERS = (
    "validatecaptcha",
    "opfcaptcha",
    "enter the characters you see below",
    "escribe los caracteres que ves",
    "sorry, we just need to make sure you're not a robot",
)

_PRIME_CODE_SELECTOR = (
    "input[name='code'], input#code, input[id*='code' i], input[name*='code' i], "
    "input[id*='pin' i], input[data-testid*='code' i], input[data-automation-id*='code' i], "
    "input[aria-label*='code' i], input[aria-label*='código' i], "
    "input[placeholder*='code' i], input[placeholder*='código' i], "
    "input[maxlength='6'], input[maxlength='8'], "
    "main input[type='text']:not([type='search']), form input[type='text']:not([type='search'])"
)


def _prime_cookie_header(cookies: list, target_host: str) -> str:
    host_l = (target_host or "www.primevideo.com").lower().split(":")[0]
    pairs = []
    seen = set()
    for c in cookies:
        try:
            dom = (c.get("domain") or "").lower().lstrip(".")
            if dom and not (host_l == dom or host_l.endswith("." + dom) or dom in host_l):
                if not ("primevideo.com" in host_l and "primevideo.com" in dom):
                    if not ("amazon." in host_l and "amazon." in dom and _is_prime_auth_cookie(c.get("name", ""))):
                        continue
            cname = str(c.get("name") or "").replace("\r", "").replace("\n", "").strip()
            cval = str(c.get("value") or "").replace("\r", "").replace("\n", "")
            if not cname or cname in seen:
                continue
            cname.encode("latin-1")
            cval.encode("latin-1")
            seen.add(cname)
            pairs.append(f"{cname}={cval}")
        except Exception:
            continue
    if not pairs:
        for c in cookies:
            try:
                cname = str(c.get("name") or "").replace("\r", "").replace("\n", "").strip()
                cval = str(c.get("value") or "").replace("\r", "").replace("\n", "")
                if not cname or cname in seen:
                    continue
                cname.encode("latin-1")
                cval.encode("latin-1")
                seen.add(cname)
                pairs.append(f"{cname}={cval}")
            except Exception:
                continue
    return "; ".join(pairs)


def _prime_is_signin_url(url_low: str) -> bool:
    try:
        path = urllib.parse.urlparse(url_low or "").path.lower()
    except Exception:
        path = (url_low or "").lower()
    return any(p in path for p in ("/ap/signin", "/ap/cvf", "/ap/mfa", "/ap/challenge", "/signin"))


def verify_prime_session_http(cookies_or_sess, deep_pw: bool = False, http_timeout: float = 5.5, fast_batch: bool = False) -> dict:
    cookies = cookies_or_sess.get("cookies", []) if isinstance(cookies_or_sess, dict) else cookies_or_sess
    prime_domain = (cookies_or_sess.get("primeDomain") if isinstance(cookies_or_sess, dict) else None) or "www.primevideo.com"
    if not any(_is_prime_auth_cookie(c.get("name", "")) and c.get("value") for c in cookies):
        return {"valid": False, "hasSubscription": False, "reason": "no_cookie", "message": "No contiene cookies válidas de Prime Video / Amazon."}

    host_candidates = [prime_domain]
    if prime_domain != "www.primevideo.com" and any("primevideo" in (c.get("domain") or "").lower() for c in cookies):
        host_candidates.append("www.primevideo.com")
    elif prime_domain == "www.primevideo.com":
        amz_dom = next((c.get("domain", "").lstrip(".") for c in cookies if "amazon." in (c.get("domain") or "").lower() and _is_prime_auth_cookie(c.get("name", ""))), "")
        if amz_dom:
            host_candidates.append(amz_dom if amz_dom.startswith("www.") else f"www.{amz_dom}")

    last_err = {"valid": False, "hasSubscription": False, "reason": "net_error", "message": "No se pudo verificar la sesión en Prime Video."}
    for base_host in host_candidates:
        cookie_hdr = _prime_cookie_header(cookies, base_host)
        if not cookie_hdr:
            continue
        conn_box = {"conn": None, "host": ""}

        def _close_pconn():
            old = conn_box.get("conn")
            conn_box["conn"] = None
            conn_box["host"] = ""
            if old is not None:
                try:
                    old.close()
                except Exception:
                    pass

        def _pfetch(url: str):
            parsed = urllib.parse.urlparse(url)
            host = parsed.netloc or base_host
            path = (parsed.path or "/") + (("?" + parsed.query) if parsed.query else "")
            headers = {
                "Host": host,
                "Cookie": _prime_cookie_header(cookies, host) or cookie_hdr,
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
                "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                "Accept-Language": "es-419,es;q=0.9,en;q=0.8",
                "Accept-Encoding": "gzip",
                "Sec-Fetch-Dest": "document",
                "Sec-Fetch-Mode": "navigate",
                "Sec-Fetch-Site": "none",
                "Connection": "keep-alive",
            }
            for attempt in range(2):
                c = conn_box["conn"]
                if c is None or conn_box["host"] != host:
                    _close_pconn()
                    c = http.client.HTTPSConnection(host, timeout=http_timeout, context=_HTTP_SSL_CTX)
                    conn_box["conn"] = c
                    conn_box["host"] = host
                try:
                    c.request("GET", path, headers=headers)
                    resp = c.getresponse()
                    raw_bytes = resp.read()
                    status = resp.status
                    loc = resp.getheader("Location") or ""
                    enc = (resp.getheader("Content-Encoding") or "").lower()
                    if "close" in (resp.getheader("Connection") or "").lower():
                        _close_pconn()
                    if "gzip" in enc and raw_bytes:
                        try:
                            raw_bytes = gzip.decompress(raw_bytes)
                        except Exception:
                            pass
                    return status, loc, raw_bytes.decode("utf-8", errors="ignore")
                except (http.client.RemoteDisconnected, http.client.BadStatusLine, BrokenPipeError, ConnectionResetError, OSError):
                    _close_pconn()
                    if attempt == 0:
                        continue
                    raise

        def _pprobe(start_url: str):
            cur = start_url
            for _ in range(5):
                status, loc, raw_html = _pfetch(cur)
                if 300 <= status < 400:
                    loc_low = loc.lower()
                    if _prime_is_signin_url(loc_low):
                        return {"valid": False, "hasSubscription": False, "reason": "needs_pw" if fast_batch else "expired", "message": "Cookies expiradas o requieren navegador en Prime."}
                    if loc:
                        cur = urllib.parse.urljoin(cur, loc)
                        continue
                if status >= 400:
                    return {"valid": False, "hasSubscription": False, "reason": "http_error", "message": f"Prime respondió HTTP {status}."}
                low = raw_html.lower()
                cur_low = cur.lower()
                if any(m in low for m in _PRIME_BOT_MARKERS):
                    return {"valid": False, "hasSubscription": False, "reason": "needs_pw", "message": "Prime pidió verificación de navegador."}
                if _prime_is_signin_url(cur_low) or 'name="signin"' in low or 'id="ap_email"' in low or 'action="/ap/signin"' in low:
                    return {"valid": False, "hasSubscription": False, "reason": "needs_pw" if fast_batch else "expired", "message": "Cookies expiradas en Prime Video / Amazon."}
                if any(m in low for m in _PRIME_AUTH_MARKERS):
                    return {"valid": False, "hasSubscription": False, "reason": "household_error", "message": "Cuenta pide verificación 2FA / captcha."}
                if any(m in low for m in _PRIME_BILLING_MARKERS):
                    return {"valid": False, "hasSubscription": False, "reason": "billing_error", "message": "Cuenta con error de pago o membresía en pausa."}
                if any(m in low for m in _PRIME_NO_SUB_MARKERS):
                    return {"valid": False, "hasSubscription": False, "reason": "no_subscription", "message": "Cuenta sin suscripción activa a Prime Video."}
                return {"valid": True, "hasSubscription": True, "reason": "active", "message": f"Sesión Prime verificada ({base_host}).", "domain": base_host}
            return {"valid": False, "hasSubscription": False, "reason": "redirect_loop", "message": "Demasiadas redirecciones al verificar Prime."}

        try:
            res_mytv = _pprobe(f"https://{base_host}/mytv")
            if not res_mytv.get("valid"):
                last_err = res_mytv
                if deep_pw and res_mytv.get("reason") in ("needs_pw", "http_error", "net_error", "redirect_loop"):
                    pw_res = _verify_prime_account_playwright_fast(cookies, base_host)
                    if pw_res is not None:
                        return pw_res
                continue
            if deep_pw:
                pw_res = _verify_prime_account_playwright_fast(cookies, base_host)
                if pw_res is None:
                    return {"valid": False, "hasSubscription": False, "reason": "pw_unverified", "message": "No se pudo confirmar en el navegador interno; intenta de nuevo."}
                return pw_res
            return res_mytv
        except Exception as exc:
            last_err = {"valid": False, "hasSubscription": False, "reason": "net_error", "message": f"Error al verificar Prime: {exc}"}
            if deep_pw:
                pw_res = _verify_prime_account_playwright_fast(cookies, base_host)
                if pw_res is not None:
                    return pw_res
        finally:
            _close_pconn()

    return last_err


def _verify_prime_accounts_playwright_batch(items_list: list, deadline: float | None = None) -> list:
    n = len(items_list)
    results = [None] * n
    if not items_list:
        return results

    normalized_items = []
    for it in items_list:
        if isinstance(it, tuple):
            normalized_items.append((it[0], it[1] or "www.primevideo.com"))
        elif isinstance(it, dict):
            normalized_items.append((it.get("cookies") or [], it.get("primeDomain") or "www.primevideo.com"))
        else:
            normalized_items.append((it or [], "www.primevideo.com"))

    def _run_group(grp: list):
        browser = _get_pw_browser()
        tabs = []

        def _close_tab(t):
            p = t.get("page")
            c = t.get("ctx")
            t["page"] = None
            t["ctx"] = None
            for obj in (p, c):
                if obj is not None:
                    try:
                        obj.close()
                    except Exception:
                        pass

        try:
            for ck, dom in grp:
                if not ck:
                    tabs.append({"res": {"valid": False, "reason": "no_cookie", "message": "Sin cookies"}, "page": None, "ctx": None})
                    continue
                ctx = browser.new_context(locale="es-ES")
                try:
                    ctx.route(_BLOCK_HEAVY_RE, _safe_route_abort)
                except Exception:
                    pass
                ctx.add_cookies(ck)
                page = ctx.new_page()
                tabs.append({"ck": ck, "dom": dom or "www.primevideo.com", "ctx": ctx, "page": page, "res": None})

            for t in tabs:
                if _ACTIVATE_WAITERS > 0:
                    break
                if t.get("res") is not None:
                    continue
                pg = t["page"]
                dom = t["dom"]
                try:
                    pg.goto(f"https://{dom}/mytv", wait_until="domcontentloaded", timeout=7000)
                except Exception as exc_tv:
                    t["res"] = {"valid": False, "hasSubscription": False, "reason": "net_error", "message": f"Error abriendo {dom}/mytv: {exc_tv}"}
                    _close_tab(t)
                    continue

                u_tv = pg.url.lower()
                if _prime_is_signin_url(u_tv):
                    t["res"] = {"valid": False, "hasSubscription": False, "reason": "expired", "message": "Cookies expiradas al abrir /mytv en Prime."}
                    _close_tab(t)
                    continue

                pin_loc = pg.locator(_PRIME_CODE_SELECTOR).first
                pin_ok = False
                try:
                    pin_loc.wait_for(state="visible", timeout=4200)
                    pin_ok = True
                except Exception:
                    pin_ok = False

                try:
                    txt_tv = (pg.locator("body").inner_text() or "").lower()
                except Exception:
                    txt_tv = ""

                u_tv_after = pg.url.lower()
                if _prime_is_signin_url(u_tv_after) or any(m in txt_tv for m in _PRIME_AUTH_MARKERS):
                    t["res"] = {"valid": False, "hasSubscription": False, "reason": "expired", "message": "Cuenta expirada o pide verificación 2FA en /mytv."}
                elif any(m in txt_tv for m in _PRIME_BILLING_MARKERS):
                    t["res"] = {"valid": False, "hasSubscription": False, "reason": "billing_error", "message": "Cuenta Prime con problema de pago o membresía en pausa."}
                elif any(m in txt_tv for m in _PRIME_NO_SUB_MARKERS):
                    t["res"] = {"valid": False, "hasSubscription": False, "reason": "no_subscription", "message": "Cuenta sin suscripción activa a Prime Video."}
                elif not pin_ok:
                    t["res"] = {"valid": False, "hasSubscription": False, "reason": "no_subscription", "message": f"La cuenta no habilitó el campo de código en {dom}/mytv."}
                else:
                    _mark_clean_browse(t["ck"])
                    t["res"] = {"valid": True, "hasSubscription": True, "reason": "active", "message": f"Sesión Prime Video verificada ({dom}/mytv)."}
                _close_tab(t)

            return [t.get("res") for t in tabs]
        finally:
            for t in tabs:
                _close_tab(t)

    idx_cur = 0
    while idx_cur < n:
        if _ACTIVATE_WAITERS > 0:
            break
        rem_dl = None
        if deadline is not None:
            rem_dl = deadline - time.monotonic()
            if rem_dl < 5.5:
                break
        grp_sz = 1 if (_get_cgroup_mem_mb() >= 395.0 or (n - idx_cur) == 1) else 2
        grp = normalized_items[idx_cur:idx_cur + grp_sz]
        try:
            grp_timeout = 16.0 if rem_dl is None else min(16.0, max(6.0, rem_dl + 2.0))
            grp_res = _pw_submit(lambda g=grp: _run_group(g), timeout=grp_timeout)
            for j, r in enumerate(grp_res or []):
                results[idx_cur + j] = r
        except Exception:
            break
        idx_cur += grp_sz
    return results


def _verify_prime_account_playwright_fast(cookies: list, prime_domain: str = "www.primevideo.com") -> dict | None:
    if not cookies or _ACTIVATE_WAITERS > 0:
        return None
    res_list = _verify_prime_accounts_playwright_batch([(cookies, prime_domain)])
    return res_list[0] if res_list else None


def _norm_service(val) -> str:
    return "prime" if str(val or "").strip().lower() in ("prime", "primevideo", "prime_video", "amazon") else "netflix"


def _bucket_for_service(service: str) -> str:
    return "prime_sessions" if _norm_service(service) == "prime" else "sessions"


def _verify_single_by_service(cookies_or_sess, service: str, deep_pw: bool = False, http_timeout: float = 5.5, fast_batch: bool = False) -> dict:
    if _norm_service(service) == "prime":
        return verify_prime_session_http(cookies_or_sess, deep_pw=deep_pw, http_timeout=http_timeout, fast_batch=fast_batch)
    return verify_cookie_session_http(cookies_or_sess, deep_pw=deep_pw, http_timeout=http_timeout, fast_batch=fast_batch)


@app.get("/api/dashboard")
def api_dashboard():
    store = load_store()
    nf_list = [
        {
            "id": s["id"],
            "label": s["label"],
            "format": s.get("format", "txt"),
            "cookieCount": len(s.get("cookies", [])),
            "status": s.get("status", "active"),
            "successCount": s.get("successCount", 0),
            "lastMessage": s.get("lastMessage"),
        }
        for s in store.get("sessions", [])
    ]
    pv_list = [
        {
            "id": s["id"],
            "label": s["label"],
            "format": s.get("format", "txt"),
            "primeDomain": s.get("primeDomain", "www.primevideo.com"),
            "cookieCount": len(s.get("cookies", [])),
            "status": s.get("status", "active"),
            "successCount": s.get("successCount", 0),
            "lastMessage": s.get("lastMessage"),
        }
        for s in store.get("prime_sessions", [])
    ]
    logs = store.get("logs", [])
    nf_acts = sum(1 for l in logs if l.get("outcome") == "success" and l.get("service", "netflix") == "netflix")
    pv_acts = sum(1 for l in logs if l.get("outcome") == "success" and l.get("service") == "prime")
    return jsonify({
        "netflixSessions": nf_list,
        "primeSessions": pv_list,
        "logs": logs[:50],
        "rotationMode": store.get("settings", {}).get("rotationMode", "round_robin"),
        "stats": {
            "netflixActive": sum(1 for s in nf_list if s["status"] == "active"),
            "netflixTotal": len(nf_list),
            "primeActive": sum(1 for s in pv_list if s["status"] == "active"),
            "primeTotal": len(pv_list),
            "netflixActivations": nf_acts,
            "primeActivations": pv_acts,
            "totalActivations": nf_acts + pv_acts,
        },
    })


@app.post("/api/rotation")
def api_rotation():
    def _do(store):
        cur = store.get("settings", {}).get("rotationMode", "round_robin")
        store.setdefault("settings", {})["rotationMode"] = "single_use" if cur == "round_robin" else "round_robin"
        return store["settings"]["rotationMode"]
    mode = mutate_store(_do)
    return jsonify({"ok": True, "rotationMode": mode})


@app.get("/api/backup")
def api_export_backup():
    store = load_store()
    resp = make_response(json.dumps(store, indent=2, ensure_ascii=False))
    resp.headers["Content-Type"] = "application/json; charset=utf-8"
    resp.headers["Content-Disposition"] = 'attachment; filename="tv-pass-respaldo.json"'
    return resp


@app.post("/api/backup/restore")
def api_restore_backup():
    body = request.get_json(silent=True)
    if not isinstance(body, dict):
        return jsonify({"error": "Formato JSON de respaldo inválido."}), 400

    in_sessions = body.get("sessions") if isinstance(body.get("sessions"), list) else []
    in_prime = body.get("prime_sessions") if isinstance(body.get("prime_sessions"), list) else []
    in_user = body.get("user_sessions") if isinstance(body.get("user_sessions"), list) else []

    def _do(st):
        existing_nf = {s.get("fingerprint") for s in st["sessions"] if s.get("fingerprint")}
        existing_pv = {s.get("fingerprint") for s in st.setdefault("prime_sessions", []) if s.get("fingerprint")}
        anf = 0
        apv = 0
        for s in in_sessions + in_user:
            if isinstance(s, dict) and s.get("cookies") and s.get("fingerprint") not in existing_nf:
                if s.get("fingerprint"):
                    existing_nf.add(s["fingerprint"])
                st["sessions"].append(s)
                anf += 1
        for s in in_prime:
            if isinstance(s, dict) and s.get("cookies") and s.get("fingerprint") not in existing_pv:
                if s.get("fingerprint"):
                    existing_pv.add(s["fingerprint"])
                st["prime_sessions"].append(s)
                apv += 1
        return anf, apv

    anf, apv = mutate_store(_do)
    return jsonify({"ok": True, "addedSessions": anf, "addedPrimeSessions": apv})


@app.post("/api/sessions")
def api_add_session():
    body = request.get_json(silent=True) or {}
    service = _norm_service(body.get("service"))
    bucket = _bucket_for_service(service)
    label = str(body.get("label") or "Cuenta").strip()[:60]
    raw_cookies = str(body.get("rawCookies") or "")
    verify_sub = bool(body.get("verifySubscription", True))
    try:
        parsed = parse_cookies_multiformat(raw_cookies, service=service)
    except Exception as e:
        return jsonify({"error": str(e)}), 400

    store_now = load_store()
    dup = next((s for s in store_now.get(bucket, []) if s["fingerprint"] == parsed["fingerprint"]), None)
    if dup:
        return jsonify({"error": f"Duplicado de '{dup['label']}'."}), 409

    check_msg = f"Importado ({parsed['format']}, {len(parsed['cookies'])} cookies)."
    if verify_sub:
        target_chk = parsed if service == "prime" else parsed["cookies"]
        chk = _verify_single_by_service(target_chk, service, deep_pw=True)
        if not chk.get("valid"):
            return jsonify({"error": f"Descartado antes de guardar: {chk.get('message', 'Sin suscripción activa.')}"}), 422
        check_msg = chk.get("message", check_msg)

    def _do(st):
        st.setdefault(bucket, [])
        dup2 = next((s for s in st[bucket] if s["fingerprint"] == parsed["fingerprint"]), None)
        if dup2:
            return dup2["label"]
        entry = {
            "id": str(uuid.uuid4()),
            "label": label,
            "service": service,
            "format": parsed["format"],
            "fingerprint": parsed["fingerprint"],
            "cookies": parsed["cookies"],
            "status": "active",
            "successCount": 0,
            "lastUsedAt": "",
            "lastMessage": check_msg,
            "cleanBrowseAt": int(time.time()) if verify_sub else 0,
        }
        if service == "prime":
            entry["primeDomain"] = parsed.get("primeDomain", "www.primevideo.com")
        st[bucket].append(entry)
        return None
    dup_label = mutate_store(_do)
    if dup_label:
        return jsonify({"error": f"Duplicado de '{dup_label}'."}), 409
    return jsonify({"ok": True}), 201


def _pw_verify_batch_survivors(http_passed: list, batch_start: float, allow_defer: bool = False, service: str = "netflix"):
    """Verifica en Playwright todos los sobrevivientes HTTP ANTES de guardarlos."""
    valid_items = []
    deferred_indexes = []
    pw_discarded = 0
    pw_discarded_list = []
    pw_last_err = ""
    if not http_passed:
        return valid_items, deferred_indexes, pw_discarded, pw_discarded_list, pw_last_err
    if sync_playwright is None:
        pw_last_err = "Falta Playwright/Chromium en este entorno. En Termux ejecútalo dentro de Ubuntu (proot-distro) con playwright instalado."
        for _, lbl, _, _ in http_passed:
            pw_discarded += 1
            if len(pw_discarded_list) < 40:
                pw_discarded_list.append({"label": lbl, "reason": pw_last_err})
        return valid_items, deferred_indexes, pw_discarded, pw_discarded_list, pw_last_err

    deadline = batch_start + 21.0
    if _norm_service(service) == "prime":
        pw_results = _verify_prime_accounts_playwright_batch(
            [(item[2]["cookies"], item[2].get("primeDomain", "www.primevideo.com")) for item in http_passed],
            deadline=deadline if allow_defer else None,
        )
    else:
        pw_results = _verify_accounts_playwright_batch(
            [item[2]["cookies"] for item in http_passed],
            deadline=deadline if allow_defer else None,
        )

    for idx_pos, (orig_idx, lbl, pr, msg) in enumerate(http_passed):
        pw_chk = pw_results[idx_pos] if idx_pos < len(pw_results) else None
        if pw_chk is None:
            if allow_defer:
                deferred_indexes.append(orig_idx)
            else:
                pw_discarded += 1
                pw_last_err = "No se pudo confirmar en navegador interno (tiempo agotado o navegador ocupado)."
                pw_discarded_list.append({"label": lbl, "reason": pw_last_err})
        elif not pw_chk.get("valid"):
            pw_discarded += 1
            pw_last_err = pw_chk.get("message", "Cuenta con error de pago o sin suscripción activa.")
            pw_discarded_list.append({"label": lbl, "reason": pw_last_err})
        else:
            valid_items.append((lbl, pr, pw_chk.get("message") or msg))

    return valid_items, deferred_indexes, pw_discarded, pw_discarded_list, pw_last_err


@app.post("/api/sessions/batch")
def api_batch_sessions():
    batch_start = time.monotonic()
    body = request.get_json(silent=True) or {}
    service = _norm_service(body.get("service"))
    bucket = _bucket_for_service(service)
    files = body.get("files") or []
    verify_sub = bool(body.get("verifySubscription", True))
    allow_defer = bool(body.get("supportDefer", False))
    skip_http = bool(body.get("skipHttp", False)) and allow_defer

    parsed_items = []
    discarded_list = []
    pre_invalid = 0
    for orig_idx, item in enumerate(files):
        label = str(item.get("label") or "Archivo .txt").strip()[:60]
        raw_cookies = str(item.get("rawCookies") or "")
        try:
            parsed = parse_cookies_multiformat(raw_cookies, service=service)
            parsed_items.append((orig_idx, label, parsed))
        except Exception as exc:
            pre_invalid += 1
            if len(discarded_list) < 40:
                discarded_list.append({"label": label, "reason": str(exc)})

    existing_fps = {s["fingerprint"] for s in load_store().get(bucket, [])}
    unique_items = []
    seen_fps = set(existing_fps)
    duplicates = 0
    for orig_idx, label, parsed in parsed_items:
        if parsed["fingerprint"] in seen_fps:
            duplicates += 1
        else:
            seen_fps.add(parsed["fingerprint"])
            unique_items.append((orig_idx, label, parsed))

    valid_items = []
    deferred_indexes = []
    discarded_no_sub = pre_invalid
    if verify_sub and unique_items:
        if skip_http:
            http_passed = [(o_idx, lbl, pr, "Suscripción activa verificada.") for o_idx, lbl, pr in unique_items]
        else:
            def _check_one(triple):
                o_idx, lbl, pr = triple
                try:
                    target_chk = pr if service == "prime" else pr["cookies"]
                    return o_idx, lbl, pr, _verify_single_by_service(target_chk, service, deep_pw=False, http_timeout=3.4, fast_batch=True)
                except Exception as exc:
                    return o_idx, lbl, pr, {"valid": False, "message": f"Error al verificar: {exc}"}

            http_passed = []
            with ThreadPoolExecutor(max_workers=24) as pool:
                for o_idx, lbl, pr, chk in pool.map(_check_one, unique_items):
                    if chk.get("valid"):
                        http_passed.append((o_idx, lbl, pr, chk.get("message", "Suscripción activa verificada.")))
                    elif service == "prime" and sync_playwright is not None and chk.get("reason") in ("needs_pw", "http_error", "net_error", "redirect_loop"):
                        http_passed.append((o_idx, lbl, pr, "Verificando en navegador interno..."))
                    else:
                        discarded_no_sub += 1
                        if len(discarded_list) < 40:
                            discarded_list.append({"label": lbl, "reason": chk.get("message", "Sin suscripción activa")})

        if http_passed:
            valid_items, deferred_indexes, pw_disc, pw_disc_list, _ = _pw_verify_batch_survivors(
                http_passed, batch_start, allow_defer=allow_defer, service=service
            )
            discarded_no_sub += pw_disc
            for d_item in pw_disc_list:
                if len(discarded_list) < 40:
                    discarded_list.append(d_item)
    else:
        for _, lbl, pr in unique_items:
            valid_items.append((lbl, pr, f"Importado ({pr['format']}, {len(pr['cookies'])} cookies)."))

    def _do(st):
        st.setdefault(bucket, [])
        fps = {s["fingerprint"] for s in st[bucket]}
        added = 0
        dup_race = 0
        for label, parsed, msg in valid_items:
            if parsed["fingerprint"] not in fps:
                fps.add(parsed["fingerprint"])
                entry = {
                    "id": str(uuid.uuid4()),
                    "label": label,
                    "service": service,
                    "format": parsed["format"],
                    "fingerprint": parsed["fingerprint"],
                    "cookies": parsed["cookies"],
                    "status": "active",
                    "successCount": 0,
                    "lastUsedAt": "",
                    "lastMessage": msg,
                    "cleanBrowseAt": int(time.time()) if verify_sub else 0,
                }
                if service == "prime":
                    entry["primeDomain"] = parsed.get("primeDomain", "www.primevideo.com")
                st[bucket].append(entry)
                added += 1
            else:
                dup_race += 1
        return added, dup_race

    added, dup_race = mutate_store(_do)
    return jsonify({
        "added": added,
        "discardedNoSub": discarded_no_sub,
        "duplicates": duplicates + dup_race,
        "skipped": discarded_no_sub + duplicates + dup_race,
        "deferredIndexes": deferred_indexes,
        "discardedList": discarded_list,
    })


@app.post("/api/sessions/verify-batch")
def api_verify_batch():
    body = request.get_json(silent=True) or {}
    service = _norm_service(body.get("service"))
    bucket = _bucket_for_service(service)
    ids = set(body.get("ids") or [])
    delete_invalid = bool(body.get("deleteInvalid", True))
    store = load_store()
    targets = [s for s in store.get(bucket, []) if s["id"] in ids]
    if not targets:
        return jsonify({"validCount": 0, "removedCount": 0})

    results = {}
    with ThreadPoolExecutor(max_workers=24) as pool:
        for sid, chk in pool.map(lambda s: (s["id"], _verify_single_by_service(s, service, deep_pw=False, http_timeout=3.4, fast_batch=True)), targets):
            results[sid] = chk

    survivors = [
        s for s in targets
        if results.get(s["id"], {}).get("valid")
        or (service == "prime" and sync_playwright is not None and results.get(s["id"], {}).get("reason") in ("needs_pw", "http_error", "net_error", "redirect_loop"))
    ]
    if service == "prime":
        pw_batch = _verify_prime_accounts_playwright_batch(
            [(s.get("cookies") or [], s.get("primeDomain") or "www.primevideo.com") for s in survivors],
            deadline=time.monotonic() + 18.0,
        ) if survivors else []
    else:
        pw_batch = _verify_accounts_playwright_batch(
            [s.get("cookies") or [] for s in survivors],
            deadline=time.monotonic() + 18.0,
        ) if survivors else []
    remaining_for_bg = []
    for idx, s in enumerate(survivors):
        pw_chk = pw_batch[idx] if idx < len(pw_batch) else None
        if pw_chk is None:
            remaining_for_bg.append(s["id"])
        elif not pw_chk.get("valid"):
            results[s["id"]] = pw_chk

    valid_cnt = sum(1 for v in results.values() if v.get("valid"))
    invalid_ids = {sid for sid, v in results.items() if not v.get("valid")}
    verified_pw_ids = {s["id"] for idx, s in enumerate(survivors) if idx < len(pw_batch) and pw_batch[idx] and pw_batch[idx].get("valid")}
    now_cb = int(time.time())

    def _do(st):
        st.setdefault(bucket, [])
        if delete_invalid and invalid_ids:
            st[bucket] = [s for s in st[bucket] if s["id"] not in invalid_ids]
        for s in st[bucket]:
            if s["id"] in results:
                s["lastMessage"] = results[s["id"]].get("message", "")
                if results[s["id"]].get("valid"):
                    s["status"] = "active"
                    if s["id"] in verified_pw_ids:
                        s["cleanBrowseAt"] = now_cb
                elif not delete_invalid:
                    s["status"] = "paused"

    mutate_store(_do)
    if delete_invalid and remaining_for_bg:
        _audit_sessions_pw_async(remaining_for_bg, bucket=bucket)
    return jsonify({"validCount": valid_cnt, "removedCount": len(invalid_ids) if delete_invalid else 0})


@app.post("/api/sessions/<sid>/replace")
def api_replace_session(sid):
    body = request.get_json(silent=True) or {}
    service = _norm_service(body.get("service") or request.args.get("service"))
    bucket = _bucket_for_service(service)
    raw_cookies = str(body.get("rawCookies") or "")
    try:
        parsed = parse_cookies_multiformat(raw_cookies, service=service)
    except Exception as e:
        return jsonify({"error": str(e)}), 400
    def _do(st):
        for s in st.get(bucket, []):
            if s["id"] == sid:
                s["cookies"] = parsed["cookies"]
                s["format"] = parsed["format"]
                s["fingerprint"] = parsed["fingerprint"]
                s["status"] = "active"
                s["lastMessage"] = "Archivo .txt reemplazado."
                if service == "prime":
                    s["primeDomain"] = parsed.get("primeDomain", "www.primevideo.com")
                return True
        return False
    if mutate_store(_do):
        return jsonify({"ok": True})
    return jsonify({"error": "No encontrado"}), 404


@app.post("/api/sessions/<sid>/verify")
def api_verify_session(sid):
    body = request.get_json(silent=True) or {}
    service = _norm_service(body.get("service") or request.args.get("service"))
    bucket = _bucket_for_service(service)
    store = load_store()
    sess = next((s for s in store.get(bucket, []) if s["id"] == sid), None)
    if not sess:
        return jsonify({"error": "No encontrado"}), 404
    res = _verify_single_by_service(sess, service, deep_pw=True)
    def _do(st):
        for s in st.get(bucket, []):
            if s["id"] == sid:
                s["lastMessage"] = res["message"]
                s["status"] = "active" if res["valid"] else "paused"
    mutate_store(_do)
    return jsonify(res)


@app.patch("/api/sessions/<sid>/toggle")
def api_toggle_session(sid):
    service = _norm_service(request.args.get("service"))
    bucket = _bucket_for_service(service)
    def _do(st):
        for s in st.get(bucket, []):
            if s["id"] == sid:
                s["status"] = "active" if s["status"] == "paused" else "paused"
    mutate_store(_do)
    return jsonify({"ok": True})


@app.delete("/api/sessions/<sid>")
def api_delete_session(sid):
    service = _norm_service(request.args.get("service"))
    bucket = _bucket_for_service(service)
    def _do(st):
        st[bucket] = [s for s in st.get(bucket, []) if s["id"] != sid]
    mutate_store(_do)
    return jsonify({"ok": True})


def _remove_broken_session(sid: str, bucket: str = "sessions"):
    def _do(st):
        st[bucket] = [item for item in st.get(bucket, []) if item["id"] != sid]
    mutate_store(_do)


def _record_success(service: str, sid: str, tv_code: str, deleted_labels: list, msg: str):
    bucket = _bucket_for_service(service)
    def _do(st):
        now_iso = datetime.now(timezone.utc).isoformat()
        rotation_mode = st.get("settings", {}).get("rotationMode", "round_robin")
        s_obj = next((s for s in st.get(bucket, []) if s["id"] == sid), None)
        s_label = sid
        if s_obj:
            s_obj["successCount"] = s_obj.get("successCount", 0) + 1
            s_obj["lastUsedAt"] = now_iso
            s_obj["cleanBrowseAt"] = int(time.time())
            s_label = s_obj["label"]
            if rotation_mode == "single_use":
                s_obj["status"] = "paused"
        append_log(st, {
            "timestamp": now_iso,
            "service": _norm_service(service),
            "tvCode": tv_code,
            "sessionLabel": s_label,
            "outcome": "success",
            "rotatedFrom": deleted_labels,
            "message": msg,
        })
        return 0
    return mutate_store(_do)


def _record_failure(service: str, s_label, tv_code: str, deleted_labels: list, msg: str):
    def _do(st):
        append_log(st, {
            "timestamp": datetime.now(timezone.utc).isoformat(),
            "service": _norm_service(service),
            "tvCode": tv_code,
            "sessionLabel": s_label,
            "outcome": "failed",
            "rotatedFrom": deleted_labels,
            "message": msg,
        })
    mutate_store(_do)


def _activate_prime_tv_impl(tv_code: str, store: dict):
    active_sessions = sorted(
        [s for s in store.get("prime_sessions", []) if s.get("status") == "active"],
        key=lambda x: (x.get("lastUsedAt") or "", x.get("successCount", 0)),
    )
    if not active_sessions:
        return jsonify({"error": "Sin sesiones activas de Prime Video disponibles. Sube archivos .txt abajo."}), 503

    deleted_labels = []
    started_ts = time.monotonic()

    pw_candidates = []
    net_fallback = []
    dead_http_ids = set()
    scan_idx = 0
    while scan_idx < len(active_sessions) and len(pw_candidates) < 4 and (time.monotonic() - started_ts) < 2.8 and scan_idx < 12:
        batch = active_sessions[scan_idx:scan_idx + 6]
        scan_idx += 6
        pre_pool = ThreadPoolExecutor(max_workers=min(6, len(batch)))
        futs = {
            pre_pool.submit(verify_prime_session_http, item, False, 2.5, True): item
            for item in batch
        }
        wait_rem = max(0.8, 2.8 - (time.monotonic() - started_ts))
        done_futs, _ = futures_wait(list(futs.keys()), timeout=wait_rem)
        pre_pool.shutdown(wait=False, cancel_futures=True)
        for cand in batch:
            matched_fut = next((ft for ft, item in futs.items() if item["id"] == cand["id"]), None)
            if matched_fut in done_futs:
                try:
                    chk = matched_fut.result()
                except Exception:
                    chk = {"valid": False, "reason": "net_error"}
                if chk.get("valid"):
                    pw_candidates.append(cand)
                elif chk.get("reason") in ("net_error", "http_error", "redirect_loop"):
                    net_fallback.append(cand)
                else:
                    dead_http_ids.add(cand["id"])
                    deleted_labels.append(cand["label"] + " (pre-filtro)")
            else:
                net_fallback.append(cand)

    if dead_http_ids:
        def _rm_dead_pv(st):
            st["prime_sessions"] = [item for item in st.get("prime_sessions", []) if item["id"] not in dead_http_ids]
        mutate_store(_rm_dead_pv)

    if not pw_candidates and net_fallback:
        pw_candidates = net_fallback[:3]

    if not pw_candidates:
        _record_failure("prime", None, tv_code, deleted_labels, "Las cuentas Prime Video disponibles expiraron o tenían error de pago y fueron eliminadas.")
        return jsonify({"error": "Las cuentas de Prime Video expiraron o no tenían membresía activa y fueron eliminadas automáticamente."}), 503

    pv_code_err = (
        "invalid code",
        "expired code",
        "code has expired",
        "incorrect code",
        "doesn't match",
        "código no válido",
        "código inválido",
        "codigo invalido",
        "código expirado",
        "código incorrecto",
        "no coincide",
        "vuelve a intentarlo",
        "check the code",
        "verifica el código",
    )
    pv_success = (
        "success",
        "all set",
        "you're all set",
        "ready to watch",
        "device is now registered",
        "dispositivo registrado",
        "registrado correctamente",
        "tu tv está lista",
        "ya puedes ver",
        "vuelve a tu tv",
        "return to your tv",
    )

    hard_end = started_ts + 26.0

    def _pw_activate_prime():
        my_gen = _PW_GEN
        deadline = hard_end - 1.5
        timed_out_any = False
        tried_ids = set()
        for attempt_reset in range(2):
            if my_gen != _PW_GEN:
                raise RuntimeError("pw_gen_superseded")
            if time.monotonic() >= deadline - 1.5:
                break
            try:
                browser = _get_pw_browser()
            except Exception:
                _close_pw_state(expected_gen=my_gen, kill_drivers=True)
                if attempt_reset == 0 and my_gen == _PW_GEN and (deadline - time.monotonic()) >= 4.5:
                    continue
                raise
            for s in pw_candidates[:4]:
                if my_gen != _PW_GEN:
                    raise RuntimeError("pw_gen_superseded")
                if s["id"] in tried_ids:
                    continue
                rem = deadline - time.monotonic()
                if rem < 2.6:
                    timed_out_any = True
                    break
                tried_ids.add(s["id"])
                dom = s.get("primeDomain") or "www.primevideo.com"
                ctx = None
                page = None
                try:
                    ctx = browser.new_context(locale="es-ES")
                    try:
                        ctx.route(_BLOCK_HEAVY_RE, _safe_route_abort)
                    except Exception:
                        pass
                except Exception:
                    _close_pw_state(expected_gen=my_gen, kill_drivers=True)
                    if attempt_reset == 0 and my_gen == _PW_GEN and (deadline - time.monotonic()) >= 4.5:
                        tried_ids.discard(s["id"])
                        break
                    raise
                try:
                    ctx.add_cookies(s["cookies"])
                    page = ctx.new_page()
                    goto_to = int(min(6500, max(2500, (rem - 0.8) * 1000)))
                    page.goto(f"https://{dom}/mytv", wait_until="domcontentloaded", timeout=goto_to)
                    u_low = page.url.lower()
                    if _prime_is_signin_url(u_low):
                        _remove_broken_session(s["id"], "prime_sessions")
                        deleted_labels.append(s["label"])
                        continue

                    rem2 = deadline - time.monotonic()
                    if rem2 < 1.2:
                        timed_out_any = True
                        break

                    pin = page.locator(_PRIME_CODE_SELECTOR).first
                    try:
                        pin.wait_for(state="visible", timeout=int(min(4500, max(1500, (rem2 - 0.4) * 1000))))
                    except Exception:
                        _remove_broken_session(s["id"], "prime_sessions")
                        deleted_labels.append(s["label"])
                        continue

                    try:
                        pre_txt = (page.locator("body").inner_text() or "").lower()
                    except Exception:
                        pre_txt = ""
                    if any(m in pre_txt for m in _PRIME_BILLING_MARKERS + _PRIME_AUTH_MARKERS):
                        _remove_broken_session(s["id"], "prime_sessions")
                        deleted_labels.append(s["label"])
                        continue

                    pin.click()
                    pin.fill(tv_code)
                    sub_btn = page.locator("button[type='submit'], input[type='submit'], button[data-testid*='submit']").first
                    try:
                        if sub_btn.count() > 0 and sub_btn.is_visible():
                            sub_btn.click()
                        else:
                            pin.press("Enter")
                    except Exception:
                        pin.press("Enter")

                    outcome_found = None
                    outcome_msg = ""
                    gone_ticks = 0
                    for tick in range(18):
                        if time.monotonic() >= deadline + 1.0:
                            break
                        page.wait_for_timeout(180)
                        a_url = page.url.lower()
                        try:
                            b_txt = (page.locator("body").inner_text() or "").lower()
                        except Exception:
                            b_txt = ""
                        try:
                            pin_vis = pin.is_visible()
                        except Exception:
                            pin_vis = False

                        if _prime_is_signin_url(a_url):
                            outcome_found = "broken"
                            break
                        if any(m in b_txt for m in _PRIME_BILLING_MARKERS + _PRIME_AUTH_MARKERS):
                            _remove_broken_session(s["id"], "prime_sessions")
                            deleted_labels.append(s["label"])
                            outcome_found = "broken_already_removed"
                            break
                        if any(m in b_txt for m in pv_code_err):
                            outcome_found = "bad_code"
                            outcome_msg = "El código de Prime Video es inválido o expiró en tu TV."
                            break
                        if "/mytv/success" in a_url or any(m in b_txt for m in pv_success):
                            outcome_found = "success"
                            outcome_msg = f"Televisor activado correctamente en {dom}/mytv."
                            break
                        if not pin_vis:
                            gone_ticks += 1
                            if gone_ticks >= 2 and tick >= 2:
                                outcome_found = "success"
                                outcome_msg = f"Televisor activado correctamente en {dom}/mytv."
                                break
                        else:
                            gone_ticks = 0

                    if outcome_found == "broken":
                        _remove_broken_session(s["id"], "prime_sessions")
                        deleted_labels.append(s["label"])
                        continue
                    if outcome_found == "broken_already_removed":
                        continue
                    if outcome_found == "bad_code":
                        return ("bad_code", s, outcome_msg)
                    if outcome_found == "success":
                        return ("success", s, outcome_msg)
                    return ("success", s, f"Código enviado a {dom}/mytv correctamente.")
                except Exception as exc:
                    err_low = str(exc).lower()
                    if "target" in err_low or "closed" in err_low or "crashed" in err_low or "connection" in err_low:
                        _close_pw_state(expected_gen=my_gen, kill_drivers=True)
                        if attempt_reset == 0 and my_gen == _PW_GEN and (deadline - time.monotonic()) >= 5.0:
                            tried_ids.discard(s["id"])
                            break
                        timed_out_any = True
                        break
                    if "timeout" in err_low:
                        timed_out_any = True
                        continue
                    _remove_broken_session(s["id"], "prime_sessions")
                    deleted_labels.append(s["label"])
                    continue
                finally:
                    for obj in (page, ctx):
                        if obj is not None:
                            try:
                                obj.close()
                            except Exception:
                                pass
            else:
                return ("timeout_slow" if timed_out_any else "all_failed", None, "")
        return ("timeout_slow" if timed_out_any else "all_failed", None, "")

    global _ACTIVATE_WAITERS
    _ACTIVATE_WAITERS += 1
    res_status, res_sess, res_msg = ("error", None, "")
    try:
        for try_idx in range(2):
            try:
                rem_submit = max(9.0, min(23.0, hard_end - time.monotonic()))
                res_status, res_sess, res_msg = _pw_submit(_pw_activate_prime, timeout=rem_submit)
                break
            except _PwQueueBusyError:
                return jsonify({"error": "Hay varias activaciones al mismo tiempo; espera 3 segundos e intenta de nuevo."}), 503
            except FuturesTimeoutError:
                if try_idx == 0 and (hard_end - time.monotonic()) >= 8.0:
                    continue
                return jsonify({"error": "Prime Video tardó demasiado en responder; intenta de nuevo."}), 503
            except Exception as exc:
                if "playwright_missing" in str(exc):
                    return jsonify({"error": "Falta Playwright/Chromium en este entorno. En Termux ejecútalo dentro de Ubuntu (proot-distro) con playwright instalado."}), 503
                if try_idx == 0 and (hard_end - time.monotonic()) >= 5.0:
                    continue
                return jsonify({"error": "El navegador interno se reinició por carga; intenta de nuevo."}), 503
    finally:
        _ACTIVATE_WAITERS = max(0, _ACTIVATE_WAITERS - 1)

    if res_status == "bad_code":
        _record_failure("prime", res_sess["label"], tv_code, deleted_labels, res_msg)
        return jsonify({"error": res_msg}), 422
    if res_status == "success":
        _record_success("prime", res_sess["id"], tv_code, deleted_labels, res_msg)
        return jsonify({"ok": True, "message": res_msg})
    if res_status == "timeout_slow":
        return jsonify({"error": "Prime Video tardó demasiado en responder; intenta de nuevo."}), 503
    _record_failure("prime", None, tv_code, deleted_labels, "Las cuentas de Prime Video probadas fallaron y fueron eliminadas.")
    return jsonify({"error": "Ninguna cuenta de Prime Video funcionó y fueron eliminadas automáticamente. Sube archivos nuevos."}), 503


@app.post("/api/activate")
def activate_tv():
    try:
        return _activate_tv_impl()
    except Exception:
        return jsonify({"error": "Error temporal al procesar la activación; intenta de nuevo."}), 503


def _activate_tv_impl():
    body = request.get_json(silent=True) or {}
    service = _norm_service(body.get("service"))
    raw_code = str(body.get("tvCode", ""))

    if service == "prime":
        tv_code = "".join(ch for ch in raw_code.upper() if ch.isalnum())
        if len(tv_code) < 5 or len(tv_code) > 8:
            return jsonify({"error": "Ingresa un código válido de Prime Video (5 a 8 letras/números)."}), 400
        store = load_store()
        return _activate_prime_tv_impl(tv_code, store)

    tv_code = "".join(ch for ch in raw_code if ch.isdigit())
    if len(tv_code) != 8:
        return jsonify({"error": "Ingresa un código válido de 8 dígitos."}), 400

    store = load_store()
    active_sessions = sorted(
        [s for s in store.get("sessions", []) if s.get("status") == "active"],
        key=lambda x: (x.get("lastUsedAt") or "", x.get("successCount", 0)),
    )
    if not active_sessions:
        return jsonify({"error": "Sin sesiones activas de Netflix disponibles. Sube archivos .txt abajo."}), 503

    deleted_labels = []
    started_ts = time.monotonic()

    pw_candidates = []
    net_fallback = []
    dead_http_ids = set()
    scan_idx = 0
    while scan_idx < len(active_sessions) and len(pw_candidates) < 4 and (time.monotonic() - started_ts) < 2.6 and scan_idx < 12:
        batch = active_sessions[scan_idx:scan_idx + 6]
        scan_idx += 6
        pre_pool = ThreadPoolExecutor(max_workers=min(6, len(batch)))
        futs = {
            pre_pool.submit(verify_cookie_session_http, item, False, 2.2, True): item
            for item in batch
        }
        wait_rem = max(0.8, 2.6 - (time.monotonic() - started_ts))
        done_futs, not_done = futures_wait(list(futs.keys()), timeout=wait_rem)
        pre_pool.shutdown(wait=False, cancel_futures=True)
        for cand in batch:
            matched_fut = next((ft for ft, item in futs.items() if item["id"] == cand["id"]), None)
            if matched_fut in done_futs:
                try:
                    chk = matched_fut.result()
                except Exception:
                    chk = {"valid": False, "reason": "net_error"}
                if chk.get("valid"):
                    pw_candidates.append(cand)
                elif chk.get("reason") in ("net_error", "http_error", "redirect_loop"):
                    net_fallback.append(cand)
                else:
                    dead_http_ids.add(cand["id"])
                    deleted_labels.append(cand["label"] + " (pre-filtro)")
            else:
                net_fallback.append(cand)

    if dead_http_ids:
        def _rm_dead_batch(st):
            st["sessions"] = [item for item in st.get("sessions", []) if item["id"] not in dead_http_ids]
        mutate_store(_rm_dead_batch)

    if not pw_candidates and net_fallback:
        pw_candidates = net_fallback[:3]

    if not pw_candidates:
        _record_failure("netflix", None, tv_code, deleted_labels, "Las cuentas disponibles expiraron o tenían error de pago y fueron eliminadas.")
        return jsonify({"error": "Las cuentas disponibles expiraron o tenían error de pago ('El tiempo se acaba') y fueron eliminadas automáticamente. Sube archivos nuevos o intenta de nuevo."}), 503

    hold_markers = tuple(dict.fromkeys([
        *_STRICT_BILLING_MARKERS,
        *_BROWSE_TV_BILLING_MARKERS,
        "membresía pausada",
        "membership is paused",
        "too many",
        "demasiados",
        "demasiadas personas",
        "demasiadas pantallas",
        "límite de pantallas",
        "límite de dispositivos",
        "otro dispositivo está usando",
        "alguien más está usando",
        "screen limit",
        "terlalu banyak",
        "ubicación principal",
        "otra ubicación",
        "household",
        "hogar de netflix",
        "tu hogar con netflix",
        "parte de tu hogar",
        "actualizar tu hogar",
        "actualiza tu cuenta",
        "te enviaremos un sms",
        "tvq-pb-101",
        "nses-500",
        "error e100",
        "código de error e100",
    ]))

    code_err_markers = (
        "código no válido",
        "código inválido",
        "código incorrecto",
        "código erróneo",
        "código expiró",
        "código ha expirado",
        "incorrect code",
        "invalid code",
        "code has expired",
        "code is invalid",
        "vuelve a intentarlo",
        "intenta de nuevo",
        "try again",
        "ese código no funciona",
        "ese código no es válido",
        "no encontramos ese código",
    )

    success_markers = (
        "disfrutando",
        "todo listo",
        "ya está listo",
        "ya estás listo",
        "ya puedes ver",
        "puedes empezar a ver",
        "empieza a ver",
        "comienza a ver",
        "listo para ver",
        "tu televisor",
        "televisor conectado",
        "tv conectada",
        "tv conectado",
        "tu dispositivo está",
        "dispositivo conectado",
        "disfruta de netflix",
        "disfruta netflix",
        "disfruta de tu suscripción",
        "conectado",
        "se conectó",
        "vinculado",
        "se vinculó",
        "activado",
        "ya estás conectado",
        "all set",
        "you're all set",
        "ready to watch",
        "enjoy netflix",
        "start watching",
        "now watching",
        "already linked",
        "tv is now connected",
        "device connected",
        "connected to your account",
        "happy watching",
        "success",
        "activated",
    )

    hard_end = started_ts + 26.0

    def _pw_activate():
        my_gen = _PW_GEN
        deadline = hard_end - 1.5
        timed_out_any = False
        tried_ids = set()
        for attempt_reset in range(2):
            if my_gen != _PW_GEN:
                raise RuntimeError("pw_gen_superseded")
            if time.monotonic() >= deadline - 1.5:
                break
            try:
                browser = _get_pw_browser()
            except Exception:
                _close_pw_state(expected_gen=my_gen, kill_drivers=True)
                if attempt_reset == 0 and my_gen == _PW_GEN and (deadline - time.monotonic()) >= 4.5:
                    continue
                raise
            for s in pw_candidates[:4]:
                if my_gen != _PW_GEN:
                    raise RuntimeError("pw_gen_superseded")
                if s["id"] in tried_ids:
                    continue
                rem = deadline - time.monotonic()
                if rem < 2.6:
                    if len(deleted_labels) < len(dead_http_ids) + len(pw_candidates[:4]):
                        timed_out_any = True
                    break
                tried_ids.add(s["id"])
                ctx = None
                page = None
                try:
                    ctx = browser.new_context(locale="es-ES")
                    try:
                        ctx.route(_BLOCK_HEAVY_RE, _safe_route_abort)
                    except Exception:
                        pass
                except Exception:
                    _close_pw_state(expected_gen=my_gen, kill_drivers=True)
                    if attempt_reset == 0 and my_gen == _PW_GEN and (deadline - time.monotonic()) >= 4.5:
                        tried_ids.discard(s["id"])
                        break
                    raise
                try:
                    ctx.add_cookies(s["cookies"])
                    page = ctx.new_page()

                    # Paso 2: revisar /browse solo si esta sesión no fue verificada limpia recientemente
                    if not (_is_clean_browse_cached(s) or _is_clean_browse_cached(s.get("cookies"))):
                        browse_to = int(min(6000, max(2200, (rem - 1.5) * 1000)))
                        page.goto("https://www.netflix.com/browse", wait_until="domcontentloaded", timeout=browse_to)
                        b_url = page.url.lower()
                        if "/login" in b_url or "/signup" in b_url or "/planform" in b_url or "/simplemember/hold" in b_url or "/paymenthold" in b_url or "/account/hold" in b_url:
                            _remove_broken_session(s["id"])
                            deleted_labels.append(s["label"])
                            continue
                        try:
                            prof_btn = page.locator(".choose-profile a.profile-link, a.profile-link, [data-uia='profile-link'], .profile-gate-container a, li.profile a").first
                            if prof_btn.count() > 0 and prof_btn.is_visible():
                                prof_btn.click(timeout=1200)
                                page.wait_for_timeout(500)
                            else:
                                page.wait_for_timeout(350)
                        except Exception:
                            pass
                        b_url2 = page.url.lower()
                        if "/login" in b_url2 or "/signup" in b_url2 or "/planform" in b_url2 or "/simplemember/hold" in b_url2 or "/paymenthold" in b_url2 or "/account/hold" in b_url2:
                            _remove_broken_session(s["id"])
                            deleted_labels.append(s["label"])
                            continue
                        try:
                            b_text = (page.locator("body").inner_text() or "").lower()
                        except Exception:
                            b_text = ""
                        try:
                            b_html = _decode_netflix_html(page.content() or "")
                        except Exception:
                            b_html = ""
                        b_low = b_text + "\n" + b_html.lower()
                        if any(m in b_low for m in hold_markers) or _has_billing_text(b_text, b_html, include_browse_only=True) or _HOUSEHOLD_JSON_RE.search(b_html):
                            _remove_broken_session(s["id"])
                            deleted_labels.append(s["label"] + " (pago/hogar)")
                            continue
                        _mark_clean_browse(s)
                        _mark_clean_browse(s.get("cookies"))

                        rem = deadline - time.monotonic()
                        if rem < 2.2:
                            timed_out_any = True
                            break

                    goto_to = int(min(6500, max(2200, (rem - 0.8) * 1000)))
                    page.goto("https://www.netflix.com/tv2", wait_until="domcontentloaded", timeout=goto_to)

                    cur_url = page.url.lower()
                    if "/login" in cur_url or "/signup" in cur_url or "/planform" in cur_url or "/simplemember/hold" in cur_url or "/paymenthold" in cur_url:
                        _remove_broken_session(s["id"])
                        deleted_labels.append(s["label"])
                        continue

                    rem2 = deadline - time.monotonic()
                    if rem2 < 1.2:
                        timed_out_any = True
                        break

                    pin = page.locator("input[data-uia='pin-input'], input[name='code'], input[type='tel'], input[inputmode='numeric'], input[maxlength='8']").first
                    try:
                        pin_to = int(min(3500, max(1200, (rem2 - 0.4) * 1000)))
                        pin.wait_for(state="visible", timeout=pin_to)
                    except Exception:
                        _remove_broken_session(s["id"])
                        deleted_labels.append(s["label"])
                        continue

                    try:
                        pre_text = (page.locator("body").inner_text() or "").lower()
                    except Exception:
                        pre_text = ""
                    try:
                        pre_html = _decode_netflix_html(page.content() or "")
                    except Exception:
                        pre_html = ""

                    if (
                        any(m in pre_text for m in hold_markers)
                        or _has_billing_text(pre_text, pre_html, include_browse_only=True)
                        or _HOUSEHOLD_JSON_RE.search(pre_html)
                    ):
                        _remove_broken_session(s["id"])
                        deleted_labels.append(s["label"])
                        continue

                    pin.click()
                    pin.fill(tv_code)
                    try:
                        entered = re.sub(r"[^0-9]", "", pin.input_value() or "")
                    except Exception:
                        entered = ""
                    if entered != tv_code:
                        pin.fill("")
                        page.keyboard.type(tv_code, delay=15)

                    sub_btn = page.locator("button[type='submit'], button[data-uia='tv2-submit-btn'], button[data-uia='action-button']").first
                    try:
                        if sub_btn.is_visible():
                            sub_btn.click()
                        else:
                            pin.press("Enter")
                    except Exception:
                        pin.press("Enter")

                    outcome_found = None
                    outcome_msg = ""
                    gone_ticks = 0

                    for tick in range(18):
                        if time.monotonic() >= deadline + 1.0:
                            break
                        page.wait_for_timeout(180)
                        after_url = page.url.lower()
                        try:
                            body_text = (page.locator("body").inner_text() or "").lower()
                        except Exception:
                            body_text = ""

                        err_text = ""
                        try:
                            err_loc = page.locator("[data-uia*='error'], [data-uia*='tv2-error'], .ui-message-error, .nf-message-contents").first
                            if err_loc.count() > 0 and err_loc.is_visible():
                                err_text = (err_loc.inner_text() or "").strip().lower()
                        except Exception:
                            err_text = ""

                        try:
                            pin_vis = pin.is_visible()
                        except Exception:
                            pin_vis = False

                        if "/login" in after_url or "/signup" in after_url or "/planform" in after_url or "/simplemember/hold" in after_url:
                            outcome_found = "broken"
                            break

                        if any(m in body_text for m in hold_markers) or (err_text and any(m in err_text for m in hold_markers)):
                            _remove_broken_session(s["id"])
                            deleted_labels.append(s["label"] + " (hogar/saturada/pago)")
                            outcome_found = "broken_already_removed"
                            break

                        if any(m in err_text for m in code_err_markers) or any(m in body_text for m in code_err_markers):
                            outcome_found = "bad_code"
                            outcome_msg = "El código de 8 dígitos es inválido o expiró en tu televisor. Genera uno nuevo."
                            break

                        if "/browse" in after_url or "/tv2/success" in after_url or any(m in body_text for m in success_markers):
                            outcome_found = "success"
                            outcome_msg = "Televisor activado correctamente en netflix.com/tv2."
                            break

                        if not pin_vis:
                            gone_ticks += 1
                            if gone_ticks >= 2 and tick >= 2:
                                outcome_found = "success"
                                outcome_msg = "Televisor activado correctamente en netflix.com/tv2."
                                break
                        else:
                            gone_ticks = 0
                            if err_text and not any(m in err_text for m in success_markers) and tick >= 6:
                                outcome_found = "bad_code"
                                outcome_msg = "Netflix rechazó el código o mostró un aviso: verifica los 8 dígitos de tu TV."
                                break

                    if outcome_found == "broken":
                        _remove_broken_session(s["id"])
                        deleted_labels.append(s["label"])
                        continue

                    if outcome_found == "broken_already_removed":
                        continue

                    if outcome_found == "bad_code":
                        return ("bad_code", s, outcome_msg)

                    if outcome_found == "success":
                        return ("success", s, outcome_msg)

                    return ("success", s, "Código enviado a netflix.com/tv2 correctamente.")
                except Exception as exc:
                    err_low = str(exc).lower()
                    if "target" in err_low or "closed" in err_low or "crashed" in err_low or "connection" in err_low:
                        _close_pw_state(expected_gen=my_gen, kill_drivers=True)
                        if attempt_reset == 0 and my_gen == _PW_GEN and (deadline - time.monotonic()) >= 5.0:
                            tried_ids.discard(s["id"])
                            break
                        timed_out_any = True
                        break
                    if "timeout" in err_low:
                        timed_out_any = True
                        continue
                    _remove_broken_session(s["id"])
                    deleted_labels.append(s["label"])
                    continue
                finally:
                    if page is not None:
                        try:
                            page.close()
                        except Exception:
                            pass
                    if ctx is not None:
                        try:
                            ctx.close()
                        except Exception:
                            pass
            else:
                return ("timeout_slow" if timed_out_any else "all_failed", None, "")
        return ("timeout_slow" if timed_out_any else "all_failed", None, "")

    global _ACTIVATE_WAITERS
    _ACTIVATE_WAITERS += 1
    res_status, res_sess, res_msg = ("error", None, "")
    try:
        for try_idx in range(2):
            try:
                rem_submit = max(9.0, min(23.0, hard_end - time.monotonic()))
                res_status, res_sess, res_msg = _pw_submit(_pw_activate, timeout=rem_submit)
                break
            except _PwQueueBusyError:
                return jsonify({"error": "Hay varias activaciones al mismo tiempo; espera 3 segundos y presiona Activar Televisor de nuevo."}), 503
            except FuturesTimeoutError:
                if try_idx == 0 and (hard_end - time.monotonic()) >= 8.0:
                    continue
                return jsonify({"error": "Netflix tardó demasiado en responder; presiona Activar Televisor de nuevo."}), 503
            except Exception as exc:
                if "playwright_missing" in str(exc):
                    return jsonify({"error": "Falta Playwright/Chromium en este entorno. En Termux ejecútalo dentro de Ubuntu (proot-distro) con playwright instalado."}), 503
                if try_idx == 0 and (hard_end - time.monotonic()) >= 5.0:
                    continue
                return jsonify({"error": "El navegador interno se reinició por carga; intenta presionar Activar Televisor de nuevo."}), 503
    finally:
        _ACTIVATE_WAITERS = max(0, _ACTIVATE_WAITERS - 1)

    if res_status == "bad_code":
        _record_failure("netflix", res_sess["label"], tv_code, deleted_labels, res_msg)
        return jsonify({"error": res_msg}), 422

    if res_status == "success":
        _record_success("netflix", res_sess["id"], tv_code, deleted_labels, res_msg)
        return jsonify({"ok": True, "message": res_msg})

    if res_status == "timeout_slow":
        return jsonify({"error": "Netflix tardó demasiado en responder; presiona Activar Televisor de nuevo."}), 503

    _record_failure("netflix", None, tv_code, deleted_labels, "Todos los archivos .txt probados fallaron y fueron eliminados.")
    return jsonify({"error": "Ninguno de los archivos .txt probados funcionó y fueron eliminados automáticamente. Sube archivos nuevos en la lista de cuentas."}), 503


_start_pw_idle_reaper()


if __name__ == "__main__":
    def _background_cleaner():
        time.sleep(90)
        while True:
            try:
                store = load_store()
                active_nf = [s for s in store.get("sessions", []) if s.get("status") == "active"]
                active_pv = [s for s in store.get("prime_sessions", []) if s.get("status") == "active"]
                dead_nf = set()
                dead_pv = set()
                if active_nf:
                    with ThreadPoolExecutor(max_workers=4) as pool:
                        for s, res in pool.map(lambda item: (item, verify_cookie_session_http(item, deep_pw=False)), active_nf):
                            if not res.get("valid") and res.get("reason") not in ("net_error", "http_error", "redirect_loop"):
                                dead_nf.add(s["id"])
                if active_pv:
                    with ThreadPoolExecutor(max_workers=4) as pool:
                        for s, res in pool.map(lambda item: (item, verify_prime_session_http(item, deep_pw=False)), active_pv):
                            if not res.get("valid") and res.get("reason") not in ("needs_pw", "net_error", "http_error", "redirect_loop"):
                                dead_pv.add(s["id"])
                if dead_nf or dead_pv:
                    def _do(st):
                        if dead_nf:
                            st["sessions"] = [s for s in st.get("sessions", []) if s["id"] not in dead_nf]
                        if dead_pv:
                            st["prime_sessions"] = [s for s in st.get("prime_sessions", []) if s["id"] not in dead_pv]
                    mutate_store(_do)
            except Exception:
                pass
            time.sleep(12 * 3600)

    cleaner_thread = threading.Thread(target=_background_cleaner, daemon=True)
    cleaner_thread.start()

    _port = int(os.environ.get("PORT", 3000))
    print(f"TV Pass listo en http://0.0.0.0:{_port} (Netflix + Prime Video · Abierto para todos)")
    app.run(host="0.0.0.0", port=_port, threaded=True)
