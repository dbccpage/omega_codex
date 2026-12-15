"""Best-effort shell mirror of Rust `higher_category/tetracategory.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class Tetracategory:
    """Shell record for `tetracategory`."""

    name: str
    object_count: int = 0
    max_cell_dimension: int = 4
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> Tetracategory:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("tetracategory name must be non-empty")
        if self.max_cell_dimension > 4:
            raise ValueError("tetracategory tracks at most dim 4")
