"""enriched_presheaf shell for omega_category_theory.

AuthorityEffect: None. Not PROVED / GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import List


@dataclass
class EnrichedPresheaf:
    """Best-effort enriched presheaf shell."""

    label: str
    domain_enriched: str = ""
    base_monoidal_v: str = ""
    object_map_ref: str = ""
    action_ref: str = ""
    notes: List[str] = field(default_factory=list)

    @classmethod
    def new(cls, label: str) -> "EnrichedPresheaf":
        return cls(label=label)

    @classmethod
    def on(
        cls, label: str, domain_enriched: str, base_monoidal_v: str
    ) -> "EnrichedPresheaf":
        return cls(
            label=label,
            domain_enriched=domain_enriched,
            base_monoidal_v=base_monoidal_v,
        )

    def validate_shell(self) -> None:
        if not self.label:
            raise ValueError("empty label")
        if not self.domain_enriched:
            raise ValueError("empty domain_enriched")
        if not self.base_monoidal_v:
            raise ValueError("empty base_monoidal_v")
