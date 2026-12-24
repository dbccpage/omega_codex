"""Best-effort shell mirror of Rust `simplicial/complete_segal_space.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class CompleteSegalSpace:
    """Shell record for `complete_segal_space`."""

    name: str
    simplicial_space_ref: str
    segal_maps_equivalences: bool = False
    completeness_declared: bool = False
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> CompleteSegalSpace:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("complete_segal_space name must be non-empty")
        if not self.simplicial_space_ref:
            raise ValueError("simplicial_space_ref required")
