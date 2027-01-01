FROM mcr.microsoft.com/playwright/python:v1.52.0-jammy

WORKDIR /app

# Copiar dependencias e instalar
COPY requirements.txt .
RUN pip install --no-cache-dir -r requirements.txt

# Copiar el código
COPY app.py .

# Crear carpeta de datos
RUN mkdir -p /data

# Variable de entorno para que tu código use /data
ENV DATA_DIR=/data

# Puerto
ENV PORT=3000

# Comando de inicio
CMD ["python", "app.py"]
