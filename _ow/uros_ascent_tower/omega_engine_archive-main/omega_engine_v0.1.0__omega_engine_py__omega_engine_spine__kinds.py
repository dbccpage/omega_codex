"""GTLA-facing kinds and effects for the Python spine.

Separate from omega_contract_core.kinds.AuthorityEffect (broader contract enum).
This module is the small dual used by TransitionRecord / host OOP.

AuthorityEffect: None by default.
"""

from __future__ import annotations

from enum import Enum


class AuthorityKind(str, Enum):
    """Non-ladder kinds (doctrine §2)."""

    EVALUATE = "Evaluate"
    CALCULATE = "Calculate"
    TRANSPORT = "Transport"
    SUBMIT = "Submit"
    USE_AS_PREMISE = "UseAsPremise"
    ACT = "Act"


KIND_NON_LADDER: tuple[AuthorityKind, ...] = (
    AuthorityKind.EVALUATE,
    AuthorityKind.CALCULATE,
    AuthorityKind.TRANSPORT,
    AuthorityKind.SUBMIT,
    AuthorityKind.USE_AS_PREMISE,
    AuthorityKind.ACT,
)


class Grade(str, Enum):
    """Object-level grade (Part I)."""

    NONE = "None"
    PROMOTED = "Promoted"


class TransitionEffect(str, Enum):
    """Authority effect of one transition."""

    NONE = "None"
    PROMOTE = "Promote"  # requires certificate_id
    REFUSE = "Refuse"
    PENDING = "Pending"


def effect_default() -> TransitionEffect:
    return TransitionEffect.NONE


def grade_default() -> Grade:
    return Grade.NONE


def kind_rank(kind: AuthorityKind) -> int:
    return KIND_NON_LADDER.index(kind)


def free_upgrade_forbidden(src: AuthorityKind, dst: AuthorityKind) -> bool:
    """True if dst is strictly higher on the non-ladder without an adapter."""
    return kind_rank(dst) > kind_rank(src)
