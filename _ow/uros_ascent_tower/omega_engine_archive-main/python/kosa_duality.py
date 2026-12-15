"""kosa_duality shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class KosaDuality:
    """Best-effort shell for `kosa_duality`."""

    label: str
    operad_ref: str = ""
    dual_ref: str = ""
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "KosaDuality":
        return cls(label=label)

    def with_note(self, note: str) -> "KosaDuality":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
