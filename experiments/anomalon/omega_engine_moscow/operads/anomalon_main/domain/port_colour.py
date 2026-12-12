from __future__ import annotations

from dataclasses import dataclass

from .planar_substitution_support import OPERAD_COLOURS, SETTLED_SUBCOLOURS


@dataclass(frozen=True, slots=True)
class PortColour:
    """Validated OP-18 port colour: a C_10 base colour or one of 8 settled Base.sub wires."""

    base: str
    subcolour: str | None = None
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if type(self.base) is not str or self.base not in OPERAD_COLOURS:
            raise ValueError(f"Base colour {self.base!r} is outside closed C_10")
        if self.authority_effect != "None":
            raise ValueError("PortColour must carry authority_effect == 'None'")
        if self.subcolour is not None:
            if type(self.subcolour) is not str or self.subcolour not in SETTLED_SUBCOLOURS:
                raise ValueError(f"Undeclared subcolour {self.subcolour!r}")
            owner = self.subcolour.split(".", 1)[0]
            if owner != self.base:
                raise ValueError(f"Subcolour {self.subcolour!r} does not refine {self.base!r}")

    @property
    def raw(self) -> str:
        return self.subcolour if self.subcolour is not None else self.base

    @property
    def is_subcolour(self) -> bool:
        return self.subcolour is not None

    def erase(self) -> str:
        """Erasure projection: Base.sub -> Base."""
        return self.base
