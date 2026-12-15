from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from typing import Protocol, Sequence
from .immune_screen_port_support import DANGER_SEVERITIES, _count, _text


@dataclass(frozen=True, slots=True)
class SensorReading:
    """One sensor's exact signal for the allosteric gate."""

    sensor_id: str
    value: int | Fraction

    def __post_init__(self) -> None:
        _text(self.sensor_id, "sensor_id")
        if type(self.value) not in (int, Fraction):
            raise ValueError("value must be an exact int or Fraction")
