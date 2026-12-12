from __future__ import annotations

from dataclasses import dataclass
from .colour_signature import ColourSignature


@dataclass(frozen=True)
class OperadOperation:
    """Immutable declaration of an operadic morphism in the colored operad."""

    skill_id: str
    name: str
    signature: ColourSignature
    arity: int
    residual_effect: str = "unknown"
    equivariant: bool = False

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        assert isinstance(other, OperadOperation)
        return (
            self.skill_id == other.skill_id
            and self.name == other.name
            and (self.signature == other.signature)
            and (self.arity == other.arity)
            and (self.residual_effect == other.residual_effect)
            and (self.equivariant == other.equivariant)
        )

    def __hash__(self) -> int:
        return hash(
            (
                type(self),
                self.skill_id,
                self.name,
                self.signature,
                self.arity,
                self.residual_effect,
                self.equivariant,
            )
        )
