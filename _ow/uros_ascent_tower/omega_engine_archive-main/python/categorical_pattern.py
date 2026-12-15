"""Best-effort shell mirror of Rust `simplicial/categorical_pattern.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class CategoricalPattern:
    """Shell record for `categorical_pattern`."""

    name: str
    underlying_simplicial_ref: str
    marked_edge_count: int = 0
    classification_diagram_ref: str = ""
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> CategoricalPattern:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("categorical_pattern name must be non-empty")
        if not self.underlying_simplicial_ref:
            raise ValueError("underlying_simplicial_ref required")
