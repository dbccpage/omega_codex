from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime
from typing import Any, NamedTuple
from .skill_observation import SkillObservation


@dataclass(frozen=True, slots=True)
class GardenSnapshot:
    now_us: int
    first_us: int | None
    last_us: int | None
    roster: tuple[str, ...]
    last_used: tuple[SkillObservation, ...]
    births: tuple[SkillObservation, ...]
    parity_green: bool | None
