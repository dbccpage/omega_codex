"""Best-effort shell mirror of Rust `higher_category/bicategory.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class Bicategory:
    """Shell record for `bicategory`."""

    name: str
    object_count: int = 0
    one_cell_count: int = 0
    two_cell_count: int = 0
    associators_declared: bool = False
    unitors_declared: bool = False
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> Bicategory:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("bicategory name must be non-empty")
