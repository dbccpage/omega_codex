from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from .python_source_class import PythonSourceClass


@dataclass(frozen=True)
class ClassificationRule:
    """Ordered glob rule assigning a lifecycle class."""

    source_class: PythonSourceClass
    patterns: tuple[str, ...]
    rationale: str
    enforce_metrics: bool

    def __post_init__(self) -> None:
        if not self.patterns:
            raise ValueError("classification rule patterns must not be empty")
        if not self.rationale.strip():
            raise ValueError("classification rule rationale must not be empty")
