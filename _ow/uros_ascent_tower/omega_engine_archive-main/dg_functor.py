"""dg_functor shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class DgFunctor:
    """Best-effort shell for `dg_functor`."""

    label: str
    target_ref: str = ""
    source_ref: str = ""
    object_map: List[str] = field(default_factory=list)
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "DgFunctor":
        return cls(label=label)

    def with_note(self, note: str) -> "DgFunctor":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")

        for i, item in enumerate(self.object_map):
            if not item:
                raise ValueError(f"empty object_map label at index {i}")
