from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class ColourSignature:
    """Immutable signature defining source colours and target colour."""

    source_colours: tuple[str, ...]
    target_colour: str

    def __post_init__(self) -> None:
        if not isinstance(self.source_colours, tuple):
            object.__setattr__(self, "source_colours", tuple(self.source_colours))

    @property
    def arity(self) -> int:
        return len(self.source_colours)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        assert isinstance(other, ColourSignature)
        return (
            self.source_colours == other.source_colours
            and self.target_colour == other.target_colour
        )

    def __hash__(self) -> int:
        return hash((type(self), self.source_colours, self.target_colour))
