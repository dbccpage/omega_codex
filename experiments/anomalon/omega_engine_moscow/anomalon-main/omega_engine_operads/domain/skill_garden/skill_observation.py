from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime
from typing import Any, NamedTuple


@dataclass(frozen=True, slots=True)
class SkillObservation:
    skill_id: str
    at_us: int
    date: str
