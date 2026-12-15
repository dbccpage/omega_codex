"""model_category shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
Three classes of morphisms as Vec labels (cofibrations, fibrations, weqs).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class ModelCategory:
    """Best-effort shell for a model category (Quillen)."""

    label: str
    cofibrations: List[str] = field(default_factory=list)
    fibrations: List[str] = field(default_factory=list)
    weqs: List[str] = field(default_factory=list)
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "ModelCategory":
        return cls(label=label)

    def with_note(self, note: str) -> "ModelCategory":
        self.notes.append(note)
        return self

    def with_cofibration(self, morphism_label: str) -> "ModelCategory":
        self.cofibrations.append(morphism_label)
        return self

    def with_fibration(self, morphism_label: str) -> "ModelCategory":
        self.fibrations.append(morphism_label)
        return self

    def with_weq(self, morphism_label: str) -> "ModelCategory":
        self.weqs.append(morphism_label)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
        for i, m in enumerate(self.cofibrations):
            if not m:
                raise ValueError(f"empty cofibration label at index {i}")
        for i, m in enumerate(self.fibrations):
            if not m:
                raise ValueError(f"empty fibration label at index {i}")
        for i, m in enumerate(self.weqs):
            if not m:
                raise ValueError(f"empty weq label at index {i}")
