"""Best-effort shell mirror of Rust `higher_category/infinity_functor.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class InfinityFunctor:
    """Shell record for `infinity_functor`."""

    name: str
    source_ref: str
    target_ref: str
    preserves_composition_declared: bool = False
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> InfinityFunctor:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("infinity_functor name must be non-empty")
        if not self.source_ref or not self.target_ref:
            raise ValueError("source_ref and target_ref required")
