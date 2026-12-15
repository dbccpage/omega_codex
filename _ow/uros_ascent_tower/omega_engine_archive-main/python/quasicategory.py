"""Best-effort shell mirror of Rust `simplicial/quasicategory.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class QuasiCategory:
    """Shell record for `quasicategory`."""

    name: str
    simplex_counts: List[int]
    inner_horn_filling: bool = False
    max_checked_dimension: int = 0
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> QuasiCategory:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("quasicategory name must be non-empty")
        if not self.simplex_counts:
            raise ValueError("simplex_counts must be non-empty")

    def claims_inner_horn_filling(self) -> bool:
        return self.inner_horn_filling
