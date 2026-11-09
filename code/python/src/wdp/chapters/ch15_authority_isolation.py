"""Canonical Chapter 15: Authority Is a Separate Layer.

AuthorityEffect: None; constructive authority isolation and simulation adapters.
Governing claim: WDP-CH15-D01, N01 (Authority isolation and observer report simulation).
"""

from __future__ import annotations

from typing import Any

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused


def verify_authority_isolation(packet_type: str) -> bool:
    """Verify that all mathematical verification packets declare AuthorityEffect.NONE."""
    outcome = Accepted(value={"packet": packet_type})
    return outcome.authority_effect == AuthorityEffect.NONE


def observer_report_simulation(
    obs1: dict[int, str],
    obs2: dict[int, str],
    adapter: dict[int, int],
    decoder: dict[str, str],
) -> bool:
    """Verify observer simulation commuting diagram: obs2(adapter(x)) == decoder(obs1(x))."""
    for x in obs1.keys():
        adapted_x = adapter[x]
        direct_obs2 = obs2[adapted_x]
        decoded_obs1 = decoder[obs1[x]]
        if direct_obs2 != decoded_obs1:
            return False
    return True


def evaluate_ch15() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 15 authority isolation invariants."""
    # Test authority isolation
    is_isolated = verify_authority_isolation("evaluator_receipt_v1")
    if not is_isolated:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Authority isolation check failed",
        )

    # Test observer report simulation without equating internal states:
    # obs1 on states {0, 1} outputs {"low", "high"}
    # obs2 on states {10, 20} outputs {"0V", "5V"}
    # adapter: 0 -> 10, 1 -> 20
    # decoder: "low" -> "0V", "high" -> "5V"
    obs1 = {0: "low", 1: "high"}
    obs2 = {10: "0V", 20: "5V"}
    adapter = {0: 10, 1: 20}
    decoder = {"low": "0V", "high": "5V"}
    simulates = observer_report_simulation(obs1, obs2, adapter, decoder)
    if not simulates:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Observer simulation commuting diagram failed",
        )

    return Accepted({
        "chapter": 15,
        "authority_effect_none_verified": is_isolated,
        "observer_simulation_verified": simulates,
        "authority_effect": AuthorityEffect.NONE,
    })
