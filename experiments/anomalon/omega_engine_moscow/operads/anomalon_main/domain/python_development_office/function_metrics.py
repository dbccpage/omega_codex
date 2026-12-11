from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


@dataclass(frozen=True)
class FunctionMetrics:
    """Mechanical metrics for one function or method."""

    qualified_name: str
    line: int
    span: int
    nesting_depth: int
    arguments: int
