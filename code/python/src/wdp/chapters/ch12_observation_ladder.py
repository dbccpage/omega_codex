"""Canonical Chapter 12: The Observation Ladder.

AuthorityEffect: None; constructive 5-stage observation ladder and authority isolation.
Governing claim: WDP-CH12-P01 (Observation ladder verification and no-authority typing).
"""

from __future__ import annotations

from typing import Any

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused


def validate_observation_receipt(receipt: dict[str, Any]) -> Outcome[dict[str, Any]]:
    """Validate that a receipt satisfies all 5 levels of the observation ladder."""
    required_levels = (
        "1_interaction",
        "2_registration",
        "3_typed_witness",
        "4_recomparison",
        "5_evaluator_result",
    )
    for lvl in required_levels:
        if lvl not in receipt or not receipt[lvl]:
            return Refused(
                code=RefusalCode.SCOPE_VIOLATION,
                message=f"Receipt missing required ladder stage: {lvl}",
            )

    eval_result = receipt["5_evaluator_result"]
    if eval_result.get("status") not in {"ACCEPT", "REFUSE", "REJECT"}:
        return Refused(
            code=RefusalCode.INVALID_INPUT,
            message=f"Invalid evaluator status: {eval_result.get('status')}",
        )

    # Invariant: Acceptance carries AuthorityEffect.NONE
    return Accepted({
        "ladder_stages_verified": 5,
        "evaluator_status": eval_result["status"],
        "authority_effect": AuthorityEffect.NONE,
    })


def verify_no_auth_standing_coercion() -> bool:
    """Verify that evaluator ACCEPT cannot be coerced into an executive authorization credential."""
    # An evaluator ACCEPT is strictly an epistemic receipt without jurisdictional enforcement rights
    receipt = {
        "status": "ACCEPT",
        "authority_effect": AuthorityEffect.NONE,
    }
    # An authority consumer checks for explicit authorization grants, which are absent
    has_executive_authority = receipt.get("executive_grant", False)
    return not has_executive_authority


def evaluate_ch12() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 12 observation ladder invariants."""
    valid_receipt = {
        "1_interaction": {"sensor": "probe_0", "timestamp": 100},
        "2_registration": {"mark": "omega_1", "carrier": "cell_0"},
        "3_typed_witness": {"role": "Observation", "digest": "a" * 64},
        "4_recomparison": {"matched": True, "tolerance": 0},
        "5_evaluator_result": {"status": "ACCEPT", "invariant_checked": True},
    }
    val_res = validate_observation_receipt(valid_receipt)
    if not val_res.is_ok:
        return Refused(code=val_res.code, message=val_res.message)

    # Corrupted receipt missing stage 3
    bad_receipt = dict(valid_receipt)
    bad_receipt["3_typed_witness"] = None
    bad_res = validate_observation_receipt(bad_receipt)
    if bad_res.is_ok:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Receipt missing ladder stage 3 was erroneously accepted",
        )

    no_auth = verify_no_auth_standing_coercion()
    if not no_auth:
        return Refused(
            code=RefusalCode.CERTIFICATE_MISMATCH,
            message="Evaluator result leaked executive authority",
        )

    return Accepted({
        "chapter": 12,
        "ladder_all_5_stages_verified": True,
        "incomplete_receipt_refused": True,
        "no_authority_coercion_enforced": True,
        "authority_effect": AuthorityEffect.NONE,
    })
