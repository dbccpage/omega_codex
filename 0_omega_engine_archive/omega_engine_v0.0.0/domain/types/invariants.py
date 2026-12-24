"""
--- yaml
title: invariant_types
file_name: invariants.py
file_location: anomalon_kernel/domain/types/invariants.py
status: Diamond
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
description: |
  Domain types for Invariant Violations and Manifold Points.
---
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass, field
from datetime import datetime
from enum import Enum
from typing import TypedDict

class InvariantSeverity(str, Enum):
    """Severity levels for invariant violations."""
    INFO = "info"
    WARNING = "warning"
    ERROR = "error"
    FATAL = "fatal"

@dataclass(frozen=True)
class InvariantViolation:
    """A single invariant violation detected by the Omega Engine."""
    rule_id: str
    rule_name: str
    file_path: str
    line: int
    message: str
    severity: InvariantSeverity = InvariantSeverity.WARNING
    fixable: bool = False
    fingerprint: str = ""

    def __post_init__(self):
        if not self.fingerprint:
            raw = f"{self.rule_id}:{self.file_path}:{self.line}:{self.message}"
            object.__setattr__(
                self, "fingerprint",
                hashlib.sha256(raw.encode()).hexdigest()[:16]
            )

@dataclass
class ManifoldPoint:
    """A single point on the violation manifold."""
    fingerprint: str
    rule_id: str
    file_path: str
    line: int
    message: str
    severity: str
    first_seen: str
    last_seen: str
    occurrence_count: int = 1
    resolved: bool = False

class ManifoldSummaryDict(TypedDict):
    """ManifoldTracker.summary() return type."""
    total_points: int
    unresolved: int
    resolved: int
    by_rule: dict[str, int]
    by_severity: dict[str, int]
