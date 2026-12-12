from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from .function_metrics import FunctionMetrics


@dataclass(frozen=True)
class FileQualityRecord:
    """Classified inventory row for one Python file."""

    path: str
    source_class: str
    classification_rationale: str
    enforce_metrics: bool
    physical_loc: int
    source_sha256: str
    functions: tuple[FunctionMetrics, ...]
