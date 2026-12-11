from __future__ import annotations

from enum import Enum


class IdentityStatus(str, Enum):
    """Lifecycle state of an agent identity."""

    ACTIVE = "ACTIVE"
    SUSPENDED = "SUSPENDED"
    REVOKED = "REVOKED"
    EXPIRED = "EXPIRED"
