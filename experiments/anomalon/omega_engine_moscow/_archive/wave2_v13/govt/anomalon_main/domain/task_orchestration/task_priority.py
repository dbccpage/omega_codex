from __future__ import annotations

from enum import Enum


class TaskPriority(str, Enum):
    """Execution priority levels for work packets."""

    LOW = "LOW"
    NORMAL = "NORMAL"
    HIGH = "HIGH"
    CRITICAL = "CRITICAL"
