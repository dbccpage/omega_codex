"""
--- yaml
title: logging_init
file_name: __init__.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/logging/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from .logging_config import configure_logging, get_logger
from .structlog_adapter import NullLogService, StructLogService

__all__ = ["StructLogService", "NullLogService", "configure_logging", "get_logger"]
