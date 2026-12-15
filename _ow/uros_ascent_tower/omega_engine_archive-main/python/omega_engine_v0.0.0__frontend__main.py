"""
Anomalon API - FastAPI Application

Main entry point for the Anomalon Kernel backend.
"""

from fastapi import FastAPI
from fastapi.middleware.cors import CORSMiddleware

from backend.api.analysis import router as analysis_router
from backend.api.education import router as education_router
from anomalon_kernel.infrastructure.logging.api import router as logs_router
from backend.api.messages import router as messages_router
from backend.api.news import router as news_router
from backend.api.profiles import router as profiles_router
from backend.api.sdlc import router as sdlc_router
from backend.logging_config import configure_logging, create_request_logging_middleware, get_logger, get_run_id
from anomalon_kernel.infrastructure.settings import get_settings

settings = get_settings()

# Configure structured logging
configure_logging(
    level="DEBUG" if settings.debug else "INFO",
    json_output=not settings.debug,  # JSON in production, pretty in development
)

log = get_logger(__name__)

# Create FastAPI app

app = FastAPI(
    title="Anomalon API",
    description="Anomalon Kernel - Topos-Theoretic Intelligence Engine",
    version="0.2.0",
    docs_url="/docs",
    redoc_url="/redoc",
)

# CORS middleware for Electron frontend and React dev servers
app.add_middleware(
    CORSMiddleware,
    allow_origins=[
        "http://localhost:3000",
        "http://localhost:4001",
        "http://localhost:4010",
        "http://localhost:5173",
        "http://127.0.0.1:3000",
        "http://127.0.0.1:4001",
        "http://127.0.0.1:4010",
        "http://127.0.0.1:5173",
    ],
    allow_credentials=True,
    allow_methods=["*"],
    allow_headers=["*"],
)

# Add request logging middleware
try:
    RequestLoggingMiddleware = create_request_logging_middleware()
    app.add_middleware(RequestLoggingMiddleware)
    log.info("Request logging middleware enabled")
except Exception as e:
    log.warning("Could not enable request logging middleware", error=str(e))

# Include routers
app.include_router(analysis_router)
app.include_router(education_router)

app.include_router(profiles_router)
app.include_router(messages_router)
app.include_router(logs_router)
app.include_router(sdlc_router)
app.include_router(news_router)

log.info("Anomalon API initialized", version="0.2.0", debug=settings.debug, run_id=get_run_id())


@app.get("/")
async def root():
    """API root - health check."""
    return {
        "status": "ok",
        "app": "Anomalon API",
        "version": "0.2.0",
        "docs": "/docs",
    }


@app.get("/health")
async def health():
    """Health check endpoint."""
    log.debug("Health check requested")
    return {"status": "healthy", "run_id": get_run_id(), "version": "0.2.0"}


if __name__ == "__main__":
    import uvicorn

    uvicorn.run(
        "anomalon_kernel.interfaces.main:app",
        host=settings.api_host,
        port=settings.api_port,
        reload=settings.debug,
    )
