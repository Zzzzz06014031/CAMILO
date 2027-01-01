FROM mcr.microsoft.com/playwright/python:v1.52.0-jammy

WORKDIR /app

COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt

RUN playwright install chromium

COPY app.py .

RUN mkdir -p /data
ENV DATA_DIR=/data

CMD ["python", "-u", "app.py"]
