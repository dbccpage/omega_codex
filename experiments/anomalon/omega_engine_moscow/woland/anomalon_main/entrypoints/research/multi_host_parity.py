"""Fail-closed multi-host skill parity drift gate (SCALE-007 S2).

Consumes census-style presence_gaps (from scripts/multi_host_skill_census.py).
Does not mint AuthorityEffect. Drift refuse ≠ GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any, Dict, Sequence

AUTHORITY_EFFECT = "None"
SCHEMA_VERSION = "omega.oears.multi_host_parity.v1"
SPRINT = "sprint_ort_oears_scale_007_s2"
RESIDUAL_DRIFT = "OEARS-SCALE-007-MULTI-HOST-PARITY-DRIFT"


class MultiHostParityError(ValueError):
    """Illegal multi-host parity state (drift refused)."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


@dataclass(frozen=True)
class MultiHostParityReceipt:
    status: str  # PASS | REFUSED_DRIFT
    presence_gap_count: int
    residual_open_ids: tuple[str, ...] = field(default_factory=tuple)
    notes: tuple[str, ...] = field(default_factory=tuple)
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    schema_version: str = SCHEMA_VERSION
    sprint: str = SPRINT
    created_at_utc: str = field(default_factory=_utc_now)

    def __post_init__(self) -> None:
        if self.authority_effect != AUTHORITY_EFFECT:
            raise MultiHostParityError("authority_effect must be None")
        if self.claims_global_green:
            raise MultiHostParityError("must not claim GlobalGreen")

    def to_dict(self) -> Dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "sprint": self.sprint,
            "status": self.status,
            "presence_gap_count": self.presence_gap_count,
            "residual_open_ids": list(self.residual_open_ids),
            "notes": list(self.notes),
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "created_at_utc": self.created_at_utc,
            "law": "parity drift refuse; measurement only; AuthorityEffect None",
        }


def refuse_if_presence_drift(
    presence_gaps: Sequence[Dict[str, Any]] | Sequence[Any],
    *,
    note: str = "",
) -> MultiHostParityReceipt:
    """
    PASS when presence_gaps empty; else raise MultiHostParityError (Soviet refuse).

    Also returns PASS receipt for callers that want a dict without exception.
    """
    gaps = list(presence_gaps or [])
    if gaps:
        raise MultiHostParityError(
            f"{RESIDUAL_DRIFT}: multi-host presence drift refused "
            f"(gap_rows={len(gaps)}); repair via sync_cross_host_skills.py"
        )
    return MultiHostParityReceipt(
        status="PASS",
        presence_gap_count=0,
        residual_open_ids=(),
        notes=(note or "no presence gaps",),
    )


def evaluate_presence_gaps(
    presence_gaps: Sequence[Dict[str, Any]] | Sequence[Any],
) -> MultiHostParityReceipt:
    """Non-raising evaluation: PASS or REFUSED_DRIFT receipt."""
    gaps = list(presence_gaps or [])
    if not gaps:
        return MultiHostParityReceipt(
            status="PASS",
            presence_gap_count=0,
            residual_open_ids=(),
            notes=("no presence gaps",),
        )
    return MultiHostParityReceipt(
        status="REFUSED_DRIFT",
        presence_gap_count=len(gaps),
        residual_open_ids=(RESIDUAL_DRIFT,),
        notes=(f"gap_rows={len(gaps)}", "not GlobalGreen"),
    )
