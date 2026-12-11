from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


@dataclass(frozen=True)
class QualityFinding:
    """A typed, machine-readable obstruction found by the quality gate."""

    code: str
    path: str
    line: int
    detail: str
    actual: int | None = None
    limit: int | None = None
    enforced: bool = True
