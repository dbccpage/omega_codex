"""ResidualClassRecord + opaque local id newtypes.

Q1ClassId and Gamma2ClassId are LOCAL ids only. They carry NO authority.
Mirror of ``omega_engine/crates/omega_residual_families/src/record.rs``.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .signature import ShapeSignature


class Q1ClassId:
    """Local opaque id for a Q¹ residual class (low 64 bits of blake3)."""

    __slots__ = ("_bits",)

    def __init__(self, bits: int) -> None:
        if not isinstance(bits, int):
            raise TypeError("Q1ClassId bits must be int")
        if bits < 0 or bits > 0xFFFF_FFFF_FFFF_FFFF:
            raise ValueError("Q1ClassId must fit in u64")
        self._bits = bits

    @classmethod
    def from_u64(cls, bits: int) -> "Q1ClassId":
        return cls(bits)

    def as_u64(self) -> int:
        return self._bits

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Q1ClassId) and self._bits == other._bits

    def __hash__(self) -> int:
        return hash(self._bits)

    def __repr__(self) -> str:
        return f"Q1ClassId(0x{self._bits:016x})"


class Gamma2ClassId:
    """Local opaque id for a Γ₂ closure-defect class (low 64 bits of blake3)."""

    __slots__ = ("_bits",)

    def __init__(self, bits: int) -> None:
        if not isinstance(bits, int):
            raise TypeError("Gamma2ClassId bits must be int")
        if bits < 0 or bits > 0xFFFF_FFFF_FFFF_FFFF:
            raise ValueError("Gamma2ClassId must fit in u64")
        self._bits = bits

    @classmethod
    def from_u64(cls, bits: int) -> "Gamma2ClassId":
        return cls(bits)

    def as_u64(self) -> int:
        return self._bits

    def __eq__(self, other: object) -> bool:
        return isinstance(other, Gamma2ClassId) and self._bits == other._bits

    def __hash__(self) -> int:
        return hash(self._bits)

    def __repr__(self) -> str:
        return f"Gamma2ClassId(0x{self._bits:016x})"


@dataclass(frozen=True)
class ResidualClassRecord:
    """One residual-class record: shape key + (q1, gamma2) + hit counter."""

    signature: "ShapeSignature"
    q1_class_id: Q1ClassId
    gamma2_class_id: Gamma2ClassId
    hits: int = 1

    @classmethod
    def new(
        cls,
        signature: "ShapeSignature",
        q1_class_id: Q1ClassId,
        gamma2_class_id: Gamma2ClassId,
    ) -> "ResidualClassRecord":
        return cls(
            signature=signature,
            q1_class_id=q1_class_id,
            gamma2_class_id=gamma2_class_id,
            hits=1,
        )
