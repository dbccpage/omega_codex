from __future__ import annotations

import enum
from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any, Dict, Sequence


@dataclass(frozen=True)
class EvidenceObservation:
    """Individual observation recorded during an operad evaluation pass."""

    key: str
    value: Any
    timestamp: str = field(default_factory=lambda: datetime.now(timezone.utc).isoformat())
