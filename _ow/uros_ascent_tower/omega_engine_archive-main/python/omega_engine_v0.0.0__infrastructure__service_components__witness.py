"""
--- yaml
title: witness
file_name: witness.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/service_components/witness.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---

Witness[T]: value + proofs; only verified artifacts can be committed. Sprint 139 – STORY-139-004.

[WT-001] Refinement type: only verified artifacts get committed.
"""

from __future__ import annotations

from dataclasses import dataclass
from types import MappingProxyType
from typing import Generic, Mapping, TypeVar

T = TypeVar("T")


@dataclass(frozen=True)
class Witness(Generic[T]):
    """Immutable carrier of value and proofs; verify() true iff proofs non-empty.

    proofs is stored as an immutable mapping so callers cannot mutate in-place.
    """

    value: T
    proofs: Mapping[str, str]

    def __post_init__(self) -> None:
        # Defensive copy and wrap so proofs cannot be mutated.
        object.__setattr__(self, "proofs", MappingProxyType(dict(self.proofs)))

    def add_proof(self, name: str, hash_or_score: str) -> Witness[T]:
        """Return a new Witness with an additional proof (immutability preserved)."""
        new_proofs = {**self.proofs, name: hash_or_score}
        return Witness(value=self.value, proofs=new_proofs)

    def verify(self) -> bool:
        """True iff proofs non-empty (extended checks can be added)."""
        return bool(self.proofs)
