"""Best-effort shell mirror of Rust `higher_category/two_category.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class TwoCategory:
    """Shell record for `two_category`."""

    name: str
    object_count: int = 0
    one_cell_count: int = 0
    two_cell_count: int = 0
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> TwoCategory:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("two_category name must be non-empty")
