"""Best-effort shell mirror of Rust `higher_category/opposite_infinity_category.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class OppositeInfinityCategory:
    """Shell record for `opposite_infinity_category`."""

    name: str
    base_ref: str
    cell_counts: List[int]
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> OppositeInfinityCategory:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("opposite_infinity_category name must be non-empty")
        if not self.base_ref:
            raise ValueError("base_ref required")
        if not self.cell_counts:
            raise ValueError("cell_counts must be non-empty")
