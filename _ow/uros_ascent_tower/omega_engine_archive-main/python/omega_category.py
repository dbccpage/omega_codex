"""Best-effort shell mirror of Rust `higher_category/omega_category.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class OmegaCategory:
    """Shell record for `omega_category`."""

    name: str
    tracked_dimension: int = 0
    strict_composition_declared: bool = False
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> OmegaCategory:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("omega_category name must be non-empty")
