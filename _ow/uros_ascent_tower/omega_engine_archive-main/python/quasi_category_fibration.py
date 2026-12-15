"""Best-effort shell mirror of Rust `simplicial/quasi_category_fibration.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class QuasiCategoryFibration:
    """Shell record for `quasi_category_fibration`."""

    name: str
    total_ref: str
    base_ref: str
    inner_fibration_declared: bool = False
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> QuasiCategoryFibration:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("quasi_category_fibration name must be non-empty")
        if not self.total_ref or not self.base_ref:
            raise ValueError("total_ref and base_ref required")
