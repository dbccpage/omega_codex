"""Best-effort shell mirror of Rust `simplicial/simplicial_object.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class SimplicialObject:
    """Shell record for `simplicial_object`."""

    name: str
    ambient_category_ref: str
    levels: int = 0
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> SimplicialObject:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("simplicial_object name must be non-empty")
        if not self.ambient_category_ref:
            raise ValueError("ambient_category_ref required")
