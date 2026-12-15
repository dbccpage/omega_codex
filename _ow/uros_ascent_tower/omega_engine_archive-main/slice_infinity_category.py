"""Best-effort shell mirror of Rust `higher_category/slice_infinity_category.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class SliceInfinityCategory:
    """Shell record for `slice_infinity_category`."""

    name: str
    base_ref: str
    apex_ref: str
    over_slice: bool = True
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> SliceInfinityCategory:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("slice_infinity_category name must be non-empty")
        if not self.base_ref or not self.apex_ref:
            raise ValueError("base_ref and apex_ref required")
