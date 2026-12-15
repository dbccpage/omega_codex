"""Best-effort shell mirror of Rust `simplicial/homotopy_nerve.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class HomotopyNerve:
    """Shell record for `homotopy_nerve`."""

    name: str
    source_ref: str
    max_dimension: int = 0
    simplex_count: int = 0
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> HomotopyNerve:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("homotopy_nerve name must be non-empty")
        if not self.source_ref:
            raise ValueError("source_ref required")
