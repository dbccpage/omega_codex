"""
--- yaml
title: structlog_adapter
file_name: structlog_adapter.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/logging/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from typing import Any
from .logging_config import get_logger, AnomalonLogger as StructLogService

class NullLogService:
    """No-op logger. Satisfies ILogger."""

    def info(self, event: str, **kwargs: Any) -> None:
        pass

    def warning(self, event: str, **kwargs: Any) -> None:
        pass

    def error(self, event: str, error: Exception | None = None, **kwargs: Any) -> None:
        pass
