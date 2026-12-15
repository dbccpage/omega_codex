"""Best-effort shell mirror of Rust `higher_category/weak_omega_category.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class WeakOmegaCategory:
    """Shell record for `weak_omega_category`."""

    name: str
    tracked_dimension: int = 0
    coherence_cells_declared: bool = False
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> WeakOmegaCategory:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("weak_omega_category name must be non-empty")
