"""
--- yaml
title: structlog_adapter
file_name: structlog_adapter.py
file_location: ~/anomalon/anomalon_kernel/agents/workflow_metadata/infrastructure/
status: Goo
invariance_level: Tier 5
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

"""Logger adapters: structlog implementation and null implementation for no-op."""

from typing import Any

try:
    import structlog
except ImportError:
    structlog = None  # type: ignore[assignment]


class StructLogService:
    """Wraps structlog. Satisfies ILogger. Swap for ELK/Prometheus by changing only this file."""

    def __init__(self, component_name: str) -> None:
        if structlog is None:
            raise RuntimeError("structlog is not installed")
        self._logger: Any = structlog.get_logger(component_name)

    def info(self, event: str, **kwargs: Any) -> None:
        self._logger.info(event, **kwargs)

    def warning(self, event: str, **kwargs: Any) -> None:
        self._logger.warning(event, **kwargs)

    def error(self, event: str, error: Exception | None = None, **kwargs: Any) -> None:
        if error is not None:
            kwargs["error"] = str(error)
            kwargs["exc_info"] = True
        self._logger.error(event, **kwargs)


class NullLogService:
    """No-op logger when structlog is unavailable. Satisfies domain ILogger."""

    def info(self, event: str, **kwargs: Any) -> None:
        pass

    def warning(self, event: str, **kwargs: Any) -> None:
        pass

    def error(self, event: str, error: Exception | None = None, **kwargs: Any) -> None:
        pass
