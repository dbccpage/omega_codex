"""Best-effort shell mirror of Rust `higher_category/infinity_category.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List, Optional


@dataclass
class InfinityCategory:
    """Shell record for `infinity_category`."""

    name: str
    cell_counts: List[int]
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> InfinityCategory:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("infinity_category name must be non-empty")
        if not self.cell_counts:
            raise ValueError("cell_counts must be non-empty")

    def max_dimension(self) -> Optional[int]:
        return len(self.cell_counts) - 1 if self.cell_counts else None

    def cells_in_dimension(self, k: int) -> int:
        return self.cell_counts[k] if k < len(self.cell_counts) else 0
