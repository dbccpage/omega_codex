"""Best-effort shell mirror of Rust `simplicial/kan_complex.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class KanComplex:
    """Shell record for `kan_complex`."""

    name: str
    simplex_counts: List[int]
    all_horns_fill: bool = False
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> KanComplex:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("kan_complex name must be non-empty")
        if not self.simplex_counts:
            raise ValueError("simplex_counts must be non-empty")
