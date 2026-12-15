"""Best-effort shell mirror of Rust `simplicial/horn_lifting.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class HornLifting:
    """Shell record for `horn_lifting`."""

    name: str
    horn_dimension: int
    missing_face: int
    filler_declared: bool = False
    filler_ref: str = ""
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> HornLifting:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("horn_lifting name must be non-empty")
        if self.horn_dimension == 0:
            raise ValueError("horn dimension >= 1")
        if self.missing_face > self.horn_dimension:
            raise ValueError("missing face out of range")
        if self.filler_declared and not self.filler_ref:
            raise ValueError("filler_ref required when filler_declared")
