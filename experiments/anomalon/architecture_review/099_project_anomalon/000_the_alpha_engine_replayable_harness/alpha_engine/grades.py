"""Grades, not vibes.

A claim may be made at or below the grade its evidence attains.
"""

from __future__ import annotations

from enum import IntEnum


class Grade(IntEnum):
    REPRESENTATION = 1
    DERIVATION = 2
    RECOVERY = 3
    PREDICTION = 4


def supports(evidence_grade: Grade, claimed_grade: Grade) -> bool:
    """True iff evidence at `evidence_grade` may back a claim at `claimed_grade`."""
    return int(evidence_grade) >= int(claimed_grade)
