"""
--- yaml
title: logging_config
file_name: logging_config.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/logging/logging_config.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Structured Logging Configuration - Serilog/Seq style logging for Python.

Provides:
- Structured JSON logging for production
- Pretty console logging for development
- Correlation IDs for request tracing
- Context enrichment (user, session, profile, etc.)
- Performance timing
- Log levels with filtering
"""

from __future__ import annotations

import logging
import sys
import time
import uuid
from contextvars import ContextVar
from datetime import datetime
from functools import wraps
from typing import Any, Callable, List, Optional

try:
    import structlog

    STRUCTLOG_AVAILABLE = True
except ImportError:
    STRUCTLOG_AVAILABLE = False

# Global run_id - generated once at startup, identifies this process instance
_run_id: str = str(uuid.uuid4())[:8]

# Context variables for request-scoped data
correlation_id_ctx: ContextVar[str] = ContextVar("correlation_id", default="")
user_ctx: ContextVar[str] = ContextVar("user", default="None")
session_id_ctx: ContextVar[int] = ContextVar("session_id", default=0)
profile_id_ctx: ContextVar[int] = ContextVar("profile_id", default=0)


def get_run_id() -> str:
    """Get the application run ID (generated at startup)."""
    return _run_id


def set_run_id(run_id: str):
    """Set a custom run ID (for testing or coordination)."""
    global _run_id
    _run_id = run_id


class LogLevel:
    """Log level constants matching Serilog."""

    VERBOSE = 5  # Most detailed, rarely used
    DEBUG = logging.DEBUG  # 10
    INFORMATION = logging.INFO  # 20
    WARNING = logging.WARNING  # 30
    ERROR = logging.ERROR  # 40
    FATAL = logging.CRITICAL  # 50


class AnomalonLogger:
    """
    Structured logger for Anomalon Kernel.

    Usage:
        from backend.logging_config import get_logger

        log = get_logger(__name__)
        log.info("User logged in", user_id=123, ip_address="192.168.1.1")
        log.warning("Payment declined", amount=50.00, reason="insufficient_funds")
        log.error("Database connection failed", error=str(e), retry_count=3)
    """

    def __init__(self, name: str, min_level: int = LogLevel.DEBUG):
        self.name = name
        self.min_level = min_level
        self._logger = logging.getLogger(name)

        if STRUCTLOG_AVAILABLE:
            self._struct_logger = structlog.get_logger(name)
        else:
            self._struct_logger = None

    def _should_log(self, level: int) -> bool:
        return level >= self.min_level

    def _enrich_context(self, **kwargs) -> dict:
        """Add standard context to all log entries."""
        context = {
            "timestamp": datetime.utcnow().isoformat() + "Z",
            "logger": self.name,
            "run_id": _run_id,
            "correlation_id": correlation_id_ctx.get() or str(uuid.uuid4())[:8],
        }

        # Add request-scoped context if available (check against default values)
        if user_ctx.get() and user_ctx.get() != "None":
            context["user"] = user_ctx.get()
        if session_id_ctx.get() != 0:
            context["session_id"] = str(session_id_ctx.get())
        if profile_id_ctx.get() != 0:
            context["profile_id"] = str(profile_id_ctx.get())

        # Merge with provided kwargs
        context.update(kwargs)
        return context

    def _format_message(self, message: str, level_name: str, **kwargs) -> str:
        """Format message for console output."""
        context = self._enrich_context(**kwargs)

        # Build structured key=value pairs
        extras = " ".join(f"{k}={v!r}" for k, v in kwargs.items() if k not in ("timestamp", "logger", "correlation_id"))

        correlation = context.get("correlation_id", "")[:8]

        if extras:
            return f"[{correlation}] {message} | {extras}"
        return f"[{correlation}] {message}"

    def verbose(self, message: str, **kwargs):
        """Most detailed logging level."""
        if self._should_log(LogLevel.VERBOSE):
            self._log(LogLevel.VERBOSE, "VERBOSE", message, **kwargs)

    def debug(self, message: str, **kwargs):
        """Debug-level logging for development."""
        if self._should_log(LogLevel.DEBUG):
            self._log(LogLevel.DEBUG, "DEBUG", message, **kwargs)

    def info(self, message: str, **kwargs):
        """Information-level logging for normal operations."""
        if self._should_log(LogLevel.INFORMATION):
            self._log(LogLevel.INFORMATION, "INFO", message, **kwargs)

    def warning(self, message: str, **kwargs):
        """Warning-level logging for potential issues."""
        if self._should_log(LogLevel.WARNING):
            self._log(LogLevel.WARNING, "WARN", message, **kwargs)

    def error(self, message: str, **kwargs):
        """Error-level logging for failures."""
        if "error" in kwargs:
             kwargs["exc_info"] = True
        if self._should_log(LogLevel.ERROR):
            self._log(LogLevel.ERROR, "ERROR", message, **kwargs)

    def fatal(self, message: str, **kwargs):
        """Fatal-level logging for critical failures."""
        if self._should_log(LogLevel.FATAL):
            self._log(LogLevel.FATAL, "FATAL", message, **kwargs)

    def _log(self, level: int, level_name: str, message: str, **kwargs):
        """Internal logging method."""
        context = self._enrich_context(**kwargs)

        if self._struct_logger:
            # Use structlog for structured output
            log_method = getattr(self._struct_logger, level_name.lower(), self._struct_logger.info)
            log_method(message, **context)
        else:
            # Fallback to standard logging with formatted message
            formatted = self._format_message(message, level_name, **kwargs)
            self._logger.log(level, formatted)

    def timed(self, operation: str):
        """Context manager for timing operations."""
        return TimedOperation(self, operation)

    def operation(self, name: str, **initial_context):
        """Decorator for logging function execution with timing."""

        def decorator(func: Callable):
            @wraps(func)
            async def async_wrapper(*args, **kwargs):
                start = time.perf_counter()
                self.debug(f"Starting {name}", **initial_context)
                try:
                    result = await func(*args, **kwargs)
                    elapsed = (time.perf_counter() - start) * 1000
                    self.info(f"Completed {name}", elapsed_ms=round(elapsed, 2), **initial_context)
                    return result
                except Exception as e:
                    elapsed = (time.perf_counter() - start) * 1000
                    self.error(f"Failed {name}", error=str(e), elapsed_ms=round(elapsed, 2), **initial_context)
                    raise

            @wraps(func)
            def sync_wrapper(*args, **kwargs):
                start = time.perf_counter()
                self.debug(f"Starting {name}", **initial_context)
                try:
                    result = func(*args, **kwargs)
                    elapsed = (time.perf_counter() - start) * 1000
                    self.info(f"Completed {name}", elapsed_ms=round(elapsed, 2), **initial_context)
                    return result
                except Exception as e:
                    elapsed = (time.perf_counter() - start) * 1000
                    self.error(f"Failed {name}", error=str(e), elapsed_ms=round(elapsed, 2), **initial_context)
                    raise

            import asyncio

            if asyncio.iscoroutinefunction(func):
                return async_wrapper
            return sync_wrapper

        return decorator


class TimedOperation:
    """Context manager for timing operations."""

    def __init__(self, logger: AnomalonLogger, operation: str):
        self.logger = logger
        self.operation = operation
        self.start_time = None

    def __enter__(self):
        self.start_time = time.perf_counter()
        self.logger.debug(f"Starting {self.operation}")
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        elapsed = (time.perf_counter() - self.start_time) * 1000
        if exc_type:
            self.logger.error(f"Failed {self.operation}", error=str(exc_val), elapsed_ms=round(elapsed, 2))
        else:
            self.logger.info(f"Completed {self.operation}", elapsed_ms=round(elapsed, 2))
        return False


# Logger registry
_loggers: dict[str, AnomalonLogger] = {}


def get_logger(name: str, min_level: int = LogLevel.DEBUG) -> AnomalonLogger:
    """Get or create a logger instance."""
    if name not in _loggers:
        _loggers[name] = AnomalonLogger(name, min_level)
    return _loggers[name]


# Seq Sink Implementation
import queue
import threading
import json
import os
from urllib.request import Request, urlopen

_SEQ_QUEUE_MAXSIZE = 10_000
# Using a global queue for the Seq sink
_seq_queue: queue.Queue[Callable[[], None] | None] = queue.Queue(maxsize=_SEQ_QUEUE_MAXSIZE)
_seq_thread: threading.Thread | None = None
_seq_thread_lock = threading.Lock()

def _seq_worker(endpoint: str, headers: dict[str, str]) -> None:
    """Background thread: drain queue and POST CLEF to Seq. Closes response to avoid leaks."""
    logger = logging.getLogger("seq_worker")
    while True:
        try:
            task = _seq_queue.get()
            if task is None:
                break
            task()
        except Exception as exc:
            # Worker must not exit on a single failure; log and continue draining.
            logger.warning("seq_sink_worker_task_failed: %s", exc, exc_info=True)
        finally:
            try:
                _seq_queue.task_done()
            except ValueError:
                pass

def _make_seq_processor(endpoint: str, headers: dict[str, str]) -> Callable[..., dict[str, Any]]:
    # Capture logger for the processor closure
    _logger = logging.getLogger("seq_processor")
    
    def processor(logger: Any, method_name: str, event_dict: dict[str, Any]) -> dict[str, Any]:
        # Build CLEF and enqueue send (non-blocking).
        ts = event_dict.get("timestamp", "")
        if hasattr(ts, "isoformat"):
            ts = ts.isoformat()
        clef: dict[str, Any] = {
            "@t": ts,
            "@mt": event_dict.get("event", "Log"),
            "@l": event_dict.get("level", "Information"),
        }
        for k, v in event_dict.items():
            if k in ("timestamp", "event", "level"):
                continue
            try:
                json.dumps(v)
                clef[k] = v
            except (TypeError, ValueError):
                clef[k] = str(v)
        
        app_name = (os.getenv("SEQ_APPLICATION") or os.getenv("APPLICATION_NAME") or "anomalon_kernel").strip()
        clef["Application"] = app_name
        payload = (json.dumps(clef) + "\n").encode("utf-8")

        def send_one() -> None:
            try:
                req = Request(endpoint, data=payload, headers=headers, method="POST")
                with urlopen(req, timeout=5) as resp:
                    resp.read(8192)
            except OSError as exc:
                _logger.debug("seq_send_failed: %s endpoint=%s", exc, endpoint)

        try:
            _seq_queue.put_nowait(send_one)
        except queue.Full:
            # Drop event to avoid blocking logging; optional one-time log.
            _logger.debug("seq_queue_full_dropped endpoint=%s", endpoint)
        return event_dict

    return processor

def configure_logging(level: str = "DEBUG", json_output: bool = False, log_file: Optional[str] = None):
    """
    Configure the logging system.

    Args:
        level: Minimum log level (DEBUG, INFO, WARNING, ERROR)
        json_output: If True, output structured JSON logs
        log_file: Optional file path for log output. Do not use for workflow/worker:
                  workflow visibility is console + Seq (SEQ_SERVER_URL), not file.
    """
    log_level = getattr(logging, level.upper(), logging.DEBUG)

    # Configure root logger
    root_logger = logging.getLogger()
    root_logger.setLevel(log_level)

    # Clear existing handlers
    root_logger.handlers.clear()

    # Console handler
    console_handler = logging.StreamHandler(sys.stdout)
    console_handler.setLevel(log_level)

    if json_output:
        # JSON format for production
        formatter = logging.Formatter(
            '{"timestamp": "%(asctime)s", "level": "%(levelname)s", "logger": "%(name)s", "message": "%(message)s"}'
        )
    else:
        # Pretty format for development
        formatter = logging.Formatter("%(asctime)s | %(levelname)-5s | %(name)s | %(message)s", datefmt="%H:%M:%S")

    console_handler.setFormatter(formatter)
    root_logger.addHandler(console_handler)

    # File handler if specified
    if log_file:
        file_handler = logging.FileHandler(log_file)
        file_handler.setLevel(log_level)
        file_handler.setFormatter(
            logging.Formatter(
                '{"timestamp": "%(asctime)s", "level": "%(levelname)s", "logger": "%(name)s", "message": "%(message)s"}'
            )
        )
        root_logger.addHandler(file_handler)

    # Configure structlog if available
    if STRUCTLOG_AVAILABLE:
        # Check for Seq configuration
        import os
        seq_url = (os.getenv("SEQ_SERVER_URL") or "").strip()
        seq_processor = None
        
        if seq_url:
            endpoint = seq_url.rstrip("/") + "/ingest/clef"
            headers = {"Content-Type": "application/vnd.serilog.clef"}
            api_key = (os.getenv("SEQ_API_KEY") or "").strip()
            if api_key:
                headers["X-Seq-ApiKey"] = api_key
            
            # Start background thread if needed
            global _seq_thread
            if _seq_thread is None or not _seq_thread.is_alive():
                with _seq_thread_lock:
                    if _seq_thread is None or not _seq_thread.is_alive():
                        _seq_thread = threading.Thread(
                            target=_seq_worker,
                            args=(endpoint, headers),
                            daemon=True,
                        )
                        _seq_thread.start()
            
            seq_processor = _make_seq_processor(endpoint, headers)

        processors: List[Any] = [
            structlog.stdlib.filter_by_level,
            structlog.stdlib.add_logger_name,
            structlog.stdlib.add_log_level,
            structlog.stdlib.PositionalArgumentsFormatter(),
            structlog.processors.TimeStamper(fmt="iso"),
            structlog.processors.StackInfoRenderer(),
            structlog.processors.format_exc_info,
            structlog.processors.UnicodeDecoder(),
        ]
        
        if seq_processor:
            processors.append(seq_processor)

        if json_output:
            processors.append(structlog.processors.JSONRenderer())
        else:
            processors.append(structlog.dev.ConsoleRenderer(colors=True))

        structlog.configure(
            processors=processors,
            wrapper_class=structlog.stdlib.BoundLogger,
            context_class=dict,
            logger_factory=structlog.stdlib.LoggerFactory(),
            cache_logger_on_first_use=True,
        )


# FastAPI middleware for request logging
def create_request_logging_middleware():
    """Create FastAPI middleware for request logging."""
    from starlette.middleware.service_base import BaseHTTPMiddleware
    from starlette.requests import Request

    log = get_logger("http")

    class RequestLoggingMiddleware(BaseHTTPMiddleware):
        async def dispatch(self, request: Request, call_next):
            # Generate correlation ID
            correlation_id = request.headers.get("X-Correlation-ID", str(uuid.uuid4())[:8])
            correlation_id_ctx.set(correlation_id)

            start_time = time.perf_counter()

            log.info(
                "Request started",
                method=request.method,
                path=request.url.path,
                client_ip=request.client.host if request.client else "unknown",
            )

            try:
                response = await call_next(request)
                elapsed = (time.perf_counter() - start_time) * 1000

                log.info(
                    "Request completed",
                    method=request.method,
                    path=request.url.path,
                    status_code=response.status_code,
                    elapsed_ms=round(elapsed, 2),
                )

                # Add correlation ID and run_id to response
                response.headers["X-Correlation-ID"] = correlation_id
                response.headers["X-Run-ID"] = _run_id
                return response

            except Exception as e:
                elapsed = (time.perf_counter() - start_time) * 1000
                log.error(
                    "Request failed",
                    method=request.method,
                    path=request.url.path,
                    error=str(e),
                    elapsed_ms=round(elapsed, 2),
                )
                raise

    return RequestLoggingMiddleware


# Convenience function for setting context
def set_context(user: Optional[str] = None, session_id: Optional[int] = None, profile_id: Optional[int] = None):
    """Set logging context for the current request/operation."""
    if user:
        user_ctx.set(user)
    if session_id:
        session_id_ctx.set(session_id)
    if profile_id:
        profile_id_ctx.set(profile_id)


# Export common items
__all__ = [
    "get_logger",
    "configure_logging",
    "create_request_logging_middleware",
    "set_context",
    "get_run_id",
    "set_run_id",
    "correlation_id_ctx",
    "LogLevel",
    "AnomalonLogger",
]
