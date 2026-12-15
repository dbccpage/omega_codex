"""bousfield_localization shell for omega_higher_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class BousfieldLocalization:
    """Best-effort shell for `bousfield_localization`."""

    label: str
    inverted_class: List[str] = field(default_factory=list)
    source_model_ref: str = ""
    localized_model_ref: str = ""
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "BousfieldLocalization":
        return cls(label=label)

    def with_note(self, note: str) -> "BousfieldLocalization":
        self.notes.append(note)
        return self

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")

        for i, item in enumerate(self.inverted_class):
            if not item:
                raise ValueError(f"empty inverted_class label at index {i}")
