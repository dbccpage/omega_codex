"""combinatorial_model_category shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class CombinatorialModelCategory:
    """Best-effort shell for `combinatorial_model_category`."""

    label: str
    generating_cofibrations: List[str] = field(default_factory=list)
    generating_trivial_cofibrations: List[str] = field(default_factory=list)
    model_category_ref: str = ""
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "CombinatorialModelCategory":
        return cls(label=label)

    def with_note(self, note: str) -> "CombinatorialModelCategory":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")

        for i, item in enumerate(self.generating_cofibrations):
            if not item:
                raise ValueError(f"empty generating_cofibrations label at index {i}")
        for i, item in enumerate(self.generating_trivial_cofibrations):
            if not item:
                raise ValueError(
                    f"empty generating_trivial_cofibrations label at index {i}"
                )
