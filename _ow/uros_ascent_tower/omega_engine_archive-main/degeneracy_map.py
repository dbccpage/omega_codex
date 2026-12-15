"""Best-effort shell mirror of Rust `simplicial/degeneracy_map.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class DegeneracyMap:
    """Shell record for `degeneracy_map`."""

    name: str
    dimension: int
    degeneracy_index: int
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> DegeneracyMap:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("degeneracy_map name must be non-empty")
        if self.degeneracy_index > self.dimension:
            raise ValueError("degeneracy index out of range")
