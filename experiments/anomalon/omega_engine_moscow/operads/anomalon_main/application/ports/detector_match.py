from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from typing import Protocol, Sequence
from .immune_screen_port_support import DANGER_SEVERITIES, _count, _text


@dataclass(frozen=True, slots=True)
class DetectorMatch:
    """One Signal 1 match: the epitope label, the matched text and its offset."""

    epitope: str
    matched_text: str
    offset: int

    def __post_init__(self) -> None:
        _text(self.epitope, "epitope")
        _text(self.matched_text, "matched_text")
        _count(self.offset, "offset")
