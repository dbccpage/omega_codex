"""Best-effort shell mirror of Rust `higher_category/tricategory.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class Tricategory:
    """Shell record for `tricategory`."""

    name: str
    object_count: int = 0
    max_cell_dimension: int = 3
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> Tricategory:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("tricategory name must be non-empty")
        if self.max_cell_dimension > 3:
            raise ValueError("tricategory tracks at most dim 3")
