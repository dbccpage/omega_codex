"""Best-effort shell mirror of Rust `higher_category/infinity_natural_transformation.rs`.

AuthorityEffect: None. Structural/diagnostic only; not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class InfinityNaturalTransformation:
    """Shell record for `infinity_natural_transformation`."""

    name: str
    source_functor_ref: str
    target_functor_ref: str
    notes: List[str] = field(default_factory=list)

    def with_note(self, note: str) -> InfinityNaturalTransformation:
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        """Raise ValueError if shell invariants fail."""
        if not self.name:
            raise ValueError("infinity_natural_transformation name must be non-empty")
        if not self.source_functor_ref or not self.target_functor_ref:
            raise ValueError("functor refs required")
