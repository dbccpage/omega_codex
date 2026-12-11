"""Executable witness for PROD-KERNEL-KILL (Evaluate kernel kill conditions on a pilot workflow)."""

from __future__ import annotations

import copy
from omega_engine_applications.wdp_products.kernel.adapter import (
    evaluate_pilot_kernel_kill_conditions,
    pilot_agent_loop_certificate,
)
from omega_engine_applications.wdp_products.kernel.contracts import TypedRefusal


def witness() -> dict[str, object]:
    res = evaluate_pilot_kernel_kill_conditions()
    if any(res[name] is None for name in (
        "kill_no_finite_arena", "kill_receipts_unreplayed", "any_kill_condition_holds",
    )):
        raise RuntimeError("WDP_NATIVE_CHECK_UNAVAILABLE: pilot kill conditions are undecided")
    if res["any_kill_condition_holds"]:
        raise RuntimeError("expected no kernel kill conditions to hold on the pilot workflow")
    return {
        "goal_id": str(res["goal_id"]),
        "task_id": str(res["task_id"]),
        "usable_budget": str(res["usable_budget"]),
        "initial_value": str(res["initial_value"]),
        "kill_no_finite_arena": bool(res["kill_no_finite_arena"]),
        "kill_receipts_unreplayed": bool(res["kill_receipts_unreplayed"]),
        "any_kill_condition_holds": bool(res["any_kill_condition_holds"]),
        "authority_effect": str(res["authority_effect"]),
    }


def refuse_tampered_pilot_certificate() -> TypedRefusal:
    bad_cert = copy.deepcopy(pilot_agent_loop_certificate())
    bad_cert["task_id"] = "tampered"
    res = evaluate_pilot_kernel_kill_conditions(certificate=bad_cert)
    # None is undecided. False missed the kill. True is the accepted refusal.
    flag = res["kill_no_finite_arena"]
    if flag is None:
        raise RuntimeError("WDP_NATIVE_CHECK_UNAVAILABLE: tampered certificate was not checked")
    if flag is not True:
        raise RuntimeError("kill_no_finite_arena: tampered certificate was not rejected")
    return TypedRefusal(
        code="kill_no_finite_arena",
        reason="tampered certificate rejected by checker",
        authority_effect="None",
    )
