"""Best-effort shell mirror of Rust `higher_category/join.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class Join:
    """Shell record for `join`."""

    name: str
    left_ref: str
    right_ref: str
    result_ref: str = ""
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> Join:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("join name must be non-empty")
        if not self.left_ref or not self.right_ref:
            raise ValueError("left_ref and right_ref required")
