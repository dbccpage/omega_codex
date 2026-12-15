"""FamilyRegistry — in-memory shape-keyed residual-class lookup.

Mirror of ``omega_engine/crates/omega_residual_families/src/registry.rs``.
Diagnostic-only; mints no authority.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Dict, Iterator, Optional

from .record import Gamma2ClassId, Q1ClassId, ResidualClassRecord
from .signature import ShapeSignature


class RegistryWriteKind(str, Enum):
    INSERTED = "Inserted"
    HIT = "Hit"


@dataclass(frozen=True)
class RegistryWrite:
    """Outcome of ``FamilyRegistry.record``."""

    kind: RegistryWriteKind
    collision: bool = False

    @classmethod
    def inserted(cls) -> "RegistryWrite":
        return cls(kind=RegistryWriteKind.INSERTED, collision=False)

    @classmethod
    def hit(cls, *, collision: bool) -> "RegistryWrite":
        return cls(kind=RegistryWriteKind.HIT, collision=collision)

    def is_inserted(self) -> bool:
        return self.kind is RegistryWriteKind.INSERTED

    def is_hit(self) -> bool:
        return self.kind is RegistryWriteKind.HIT

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, RegistryWrite):
            return NotImplemented
        return self.kind == other.kind and self.collision == other.collision


@dataclass(frozen=True)
class FamilyConsultation:
    """Result of consulting a shape key before class ids are derived."""

    _signature: ShapeSignature
    _prior: Optional[ResidualClassRecord]

    def signature(self) -> ShapeSignature:
        return self._signature

    def prior(self) -> Optional[ResidualClassRecord]:
        return self._prior

    def was_hit(self) -> bool:
        return self._prior is not None


class FamilyRegistry:
    """In-memory shape-keyed registry of residual-class records."""

    def __init__(self) -> None:
        self._table: Dict[ShapeSignature, ResidualClassRecord] = {}

    def lookup(self, sig: ShapeSignature) -> Optional[ResidualClassRecord]:
        return self._table.get(sig)

    def consult(self, signature: ShapeSignature) -> FamilyConsultation:
        prior = self.lookup(signature)
        return FamilyConsultation(_signature=signature, _prior=prior)

    def record(
        self,
        sig: ShapeSignature,
        q1: Q1ClassId,
        g2: Gamma2ClassId,
    ) -> RegistryWrite:
        existing = self._table.get(sig)
        if existing is None:
            self._table[sig] = ResidualClassRecord.new(sig, q1, g2)
            return RegistryWrite.inserted()
        collision = (existing.q1_class_id, existing.gamma2_class_id) != (q1, g2)
        # Do not silently overwrite class ids (d1 single-valuedness).
        new_hits = existing.hits + 1 if existing.hits < (2**64 - 1) else existing.hits
        self._table[sig] = ResidualClassRecord(
            signature=existing.signature,
            q1_class_id=existing.q1_class_id,
            gamma2_class_id=existing.gamma2_class_id,
            hits=new_hits,
        )
        return RegistryWrite.hit(collision=collision)

    def __len__(self) -> int:
        return len(self._table)

    def is_empty(self) -> bool:
        return not self._table

    def iter_records(self) -> Iterator[ResidualClassRecord]:
        return iter(self._table.values())
