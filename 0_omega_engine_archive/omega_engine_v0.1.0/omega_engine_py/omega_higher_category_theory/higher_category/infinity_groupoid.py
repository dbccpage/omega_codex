"""Best-effort shell mirror of Rust `higher_category/infinity_groupoid.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class InfinityGroupoid:
    """Shell record for `infinity_groupoid`."""

    name: str
    cell_counts: List[int]
    all_invertible_declared: bool = True
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> InfinityGroupoid:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("infinity_groupoid name must be non-empty")
        if not self.cell_counts:
            raise ValueError("cell_counts must be non-empty")
