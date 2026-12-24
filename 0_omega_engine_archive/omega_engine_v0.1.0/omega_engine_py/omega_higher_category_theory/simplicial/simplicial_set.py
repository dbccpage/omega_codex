"""Best-effort shell mirror of Rust `simplicial/simplicial_set.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List, Optional


@dataclass
class SimplicialSet:
    """Shell record for `simplicial_set`."""

    name: str
    simplex_counts: List[int]
    faces_declared: bool = False
    degeneracies_declared: bool = False
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> SimplicialSet:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("simplicial_set name must be non-empty")
        if not self.simplex_counts:
            raise ValueError("simplex_counts must be non-empty")

    def max_dimension(self) -> Optional[int]:
        return len(self.simplex_counts) - 1 if self.simplex_counts else None
