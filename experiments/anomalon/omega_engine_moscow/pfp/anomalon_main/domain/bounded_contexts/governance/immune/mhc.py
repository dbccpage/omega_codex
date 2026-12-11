"""Major Histocompatibility Complex (MHC) Antigen Presentation Window (U16).

Slices long strings/code/diffs into bounded partial observation windows; the
windows are computed in Rust (``omega_epistemic_immune_system::pfp_turn_loop``).
AuthorityEffect: None.
"""
from __future__ import annotations

from dataclasses import dataclass
from typing import List

from .ports import decide


@dataclass(frozen=True, slots=True)
class EpitopeSlice:
    slice_index: int
    start_offset: int
    end_offset: int
    content: str


@dataclass(frozen=True, slots=True)
class MhcPresentationWindow:
    window_size: int = 64
    stride: int = 32

    def __post_init__(self) -> None:
        if not isinstance(self.window_size, int) or self.window_size < 1:
            raise ValueError("window_size must be integer >= 1")
        if not isinstance(self.stride, int) or self.stride < 1:
            raise ValueError("stride must be integer >= 1")

    def present_slices(self, payload: str) -> List[EpitopeSlice]:
        answer = decide({
            "operation": "mhc",
            "window_size": self.window_size,
            "stride": self.stride,
            "payload": payload,
        })
        return [EpitopeSlice(**item) for item in answer["slices"]]
