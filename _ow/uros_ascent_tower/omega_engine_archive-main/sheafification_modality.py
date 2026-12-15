"""sheafification_modality shell. AuthorityEffect: None."""

from __future__ import annotations
from dataclasses import dataclass, field
from typing import List


@dataclass
class SheafificationModality:
    label: str
    notes: List[str] = field(default_factory=list)

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
