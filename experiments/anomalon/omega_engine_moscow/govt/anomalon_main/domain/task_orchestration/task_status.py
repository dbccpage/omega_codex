from __future__ import annotations

from enum import Enum


class TaskStatus(str, Enum):
    """State machine states for task dispatch."""

    PENDING = "PENDING"
    SCHEDULED = "SCHEDULED"
    RUNNING = "RUNNING"
    COMPLETED = "COMPLETED"
    BLOCKED = "BLOCKED"
    FAILED = "FAILED"
