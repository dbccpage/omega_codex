"""Law outcome enum definition."""

from __future__ import annotations

import enum


class LawOutcome(enum.Enum):
    CONFIRMED = "CONFIRMED"
    REFUTED = "REFUTED"
    UNVERIFIABLE = "UNVERIFIABLE"
