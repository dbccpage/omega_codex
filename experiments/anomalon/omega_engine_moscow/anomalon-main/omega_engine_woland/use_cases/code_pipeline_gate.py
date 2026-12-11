"""Wave-0 record for the linear settlement seeds.

AuthorityEffect: None.

Kind order matches the settlement fixture selector
``(schema_and_fee_drift, infeasible_contract, clean_control)[seed % 3]``.
This module does not import ``workflows.*``. The verdict name is the
``LggrGluingAdapter.evaluate_boundary`` result for the exhibited bits.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

from omega_engine_woland.infrastructure.lggr_adapter import LggrGluingAdapter

_KINDS = ("schema_and_fee_drift", "infeasible_contract", "clean_control")
_NET_CENTS = 900
_GROSS_CENTS = 1080
_FEE_BPS = 300


class LinearKind(Enum):
    schema_and_fee_drift = "schema_and_fee_drift"
    infeasible_contract = "infeasible_contract"
    clean_control = "clean_control"


class WaveOutcome(Enum):
    completed = "completed"
    blocked_unresolved = "blocked_unresolved"


@dataclass(frozen=True)
class FeeDrift:
    missing_key: str
    fee_base_drift_cents: int
    expected_fee_cents: int
    observed_fee_cents: int


@dataclass(frozen=True)
class InfeasibleCaps:
    upstream_max: int
    downstream_min: int


@dataclass(frozen=True)
class LinearWave0:
    seed: int
    kind: LinearKind
    local_green: int
    global_green: int
    defect: int
    verdict_name: str
    api_attempts: int
    waves_run: int
    escalations: int
    outcome: WaveOutcome
    authority_effect: None
    fee: FeeDrift | None
    caps: InfeasibleCaps | None


def _fee_drift() -> FeeDrift:
    expected = (_NET_CENTS * _FEE_BPS) // 10000
    observed = (_GROSS_CENTS * _FEE_BPS) // 10000
    return FeeDrift(
        missing_key="net_amount_cents",
        fee_base_drift_cents=observed - expected,
        expected_fee_cents=expected,
        observed_fee_cents=observed,
    )


def _exhibited_bits(kind: LinearKind) -> tuple[int, int]:
    if kind is LinearKind.clean_control:
        return 1, 1
    return 1, 0


def classify_linear_seed(seed: int) -> LinearWave0:
    kind = LinearKind(_KINDS[seed % 3])
    local_green, global_green = _exhibited_bits(kind)
    boundary = LggrGluingAdapter().evaluate_boundary({"pipeline": local_green}, global_green)
    # Global red with zero escalations stays blocked. It is not an escalation.
    if global_green == 1:
        outcome = WaveOutcome.completed
    else:
        outcome = WaveOutcome.blocked_unresolved
    fee = _fee_drift() if kind is LinearKind.schema_and_fee_drift else None
    caps = None
    if kind is LinearKind.infeasible_contract:
        caps = InfeasibleCaps(upstream_max=3, downstream_min=5)
    return LinearWave0(
        seed=seed,
        kind=kind,
        local_green=local_green,
        global_green=global_green,
        defect=boundary.gluing_defect_delta,
        verdict_name=boundary.verdict_name,
        api_attempts=0,
        waves_run=0,
        escalations=0,
        outcome=outcome,
        authority_effect=None,
        fee=fee,
        caps=caps,
    )
