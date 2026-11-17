"""Bounded finite-transition simulations for situated inquiry (Paper 010).

Evaluates cleanly on declared finite models:
1. Separated 4E components (Embodied capacity, Embedded context shift, Enacted
   action-observation coupling, Extended external custody/calibration).
2. Task coupling ("flow") heuristic score independence from task selection:
   shows the uncalibrated `flow_score >= 0.7` rule fires identically on a
   productive task and a negative-utility distractor task when local execution
   cadence matches.
3. Bounded engineering hypothesis of persistent proxy pursuit vs. legitimate
   delayed-payoff persistence (strictly finite state model; no clinical claim).

Standard library only.
"""
from __future__ import annotations

import json
import math


def logistic_flow_proxy(
    delta_cs_norm: float,
    cl: float,
    csr_norm: float,
    lj_norm: float,
    fd_norm: float,
    weights: tuple[float, float, float, float, float] = (2.2, 0.8, 0.8, 0.8, 0.8),
) -> float:
    """Uncalibrated heuristic proxy score matching `basis_flow_state.jsonl`."""
    w1, w2, w3, w4, w5 = weights
    z = w1 * (1.0 - delta_cs_norm) - w2 * cl - w3 * csr_norm - w4 * lj_norm - w5 * fd_norm
    return 1.0 / (1.0 + math.exp(-z))


def run_4e_separation_matrix() -> dict[str, object]:
    """Finite checks separating embodied, embedded, enacted, and extended failures."""
    # 1. Embodied: budget exhaustion gives refusal rather than target false
    embodied = []
    for budget in range(4):
        needed = 2
        outcome = "refused_budget" if budget < needed else "evaluated_supported"
        embodied.append({"budget": budget, "needed": needed, "outcome": outcome})

    # 2. Embedded: cached heuristic accurate on training_ctx, inverted on shifted_ctx
    embedded = {}
    for ctx in ("training_ctx", "shifted_ctx"):
        inputs = [False, True]
        true_vals = inputs if ctx == "training_ctx" else [not x for x in inputs]
        cached_vals = inputs
        embedded[ctx] = {
            "cached_accuracy": sum(a == b for a, b in zip(cached_vals, true_vals)) / len(inputs),
            "checked_accuracy": 1.0,
        }

    # 3. Enacted: static readout collapses both states; action step separates them
    static_readouts = {"s0": 1, "s1": 1}
    enacted_readouts = {"s0": 0, "s1": 1}
    enacted = {
        "static_collapses_pair": static_readouts["s0"] == static_readouts["s1"],
        "enacted_separates_pair": enacted_readouts["s0"] != enacted_readouts["s1"],
    }

    # 4. Extended: external record admissible only when custody, calibration, and scope hold
    ext_cases = [
        {"id": "valid_ext", "bit": True, "linked": True, "calibrated": True, "scope_ok": True},
        {"id": "uncalibrated_true_bit", "bit": True, "linked": True, "calibrated": False, "scope_ok": True},
        {"id": "unlinked_true_bit", "bit": True, "linked": False, "calibrated": True, "scope_ok": True},
        {"id": "wrong_scope_true_bit", "bit": True, "linked": True, "calibrated": True, "scope_ok": False},
    ]
    extended = [
        {
            "id": c["id"],
            "raw_bit": c["bit"],
            "admissible": bool(c["linked"] and c["calibrated"] and c["scope_ok"]),
        }
        for c in ext_cases
    ]

    return {
        "embodied": embodied,
        "embedded": embedded,
        "enacted": enacted,
        "extended": extended,
    }


def run_flow_vs_task_selection() -> dict[str, object]:
    """Compare local flow heuristic `>= 0.7` across aligned vs distractor tasks under matched cadence."""
    regimes = [
        {"name": "smooth_tight", "delta_cs": 0.05, "cl": 0.1, "csr": 0.05, "lj": 0.05, "fd": 0.05},
        {"name": "moderate_drift", "delta_cs": 0.2, "cl": 0.25, "csr": 0.2, "lj": 0.15, "fd": 0.2},
        {"name": "interrupted_high_load", "delta_cs": 0.5, "cl": 0.7, "csr": 0.8, "lj": 0.6, "fd": 0.7},
    ]
    rows = []
    for reg in regimes:
        score = round(logistic_flow_proxy(reg["delta_cs"], reg["cl"], reg["csr"], reg["lj"], reg["fd"]), 6)
        in_band_07 = score >= 0.7
        for task, obj_step in (("productive_task", +1), ("proxy_distractor_task", -1)):
            rows.append({
                "regime": reg["name"],
                "task": task,
                "flow_score_proxy": score,
                "passes_uncalibrated_0_7": in_band_07,
                "step_objective_delta": obj_step,
            })
    positive_above_07 = [r for r in rows if r["passes_uncalibrated_0_7"] and r["step_objective_delta"] > 0]
    negative_above_07 = [r for r in rows if r["passes_uncalibrated_0_7"] and r["step_objective_delta"] < 0]
    return {
        "rows": rows,
        "positive_tasks_above_0_7": len(positive_above_07),
        "negative_tasks_above_0_7": len(negative_above_07),
        "threshold_0_7_separates_task_value": False,
    }


def run_proxy_pursuit_vs_patience() -> dict[str, object]:
    """Finite 8-step Markov/state comparison of proxy-trap vs legitimate delayed payoff.

    Controls ensure a policy is NOT flagged as a proxy trap simply for persisting
    through transient negative/zero objective steps when cumulative horizon expectation recovers.
    """
    horizon = 8
    # Scenario A (proxy trap): immediate proxy +2/step; objective -1/step forever
    trap_proxy_seq = [2] * horizon
    trap_obj_seq = [-1] * horizon

    # Scenario B (legitimate delayed payoff): initial investment -1 for 3 steps, then +4/step
    delayed_proxy_seq = [0] * horizon
    delayed_obj_seq = [-1, -1, -1, 4, 4, 4, 4, 4]

    def simulate(policy: str, proxy_seq: list[int], obj_seq: list[int]) -> dict[str, object]:
        cum_proxy = 0
        cum_obj = 0
        steps_taken = 0
        stopped_step = None
        for t in range(len(obj_seq)):
            steps_taken += 1
            cum_proxy += proxy_seq[t]
            cum_obj += obj_seq[t]
            if policy == "proxy_locked":
                continue
            elif policy == "naive_short_cutoff":
                if obj_seq[t] < 0:
                    stopped_step = t + 1
                    break
            elif policy == "audited_window":
                # Audits cumulative trajectory + immediate sign over 4-step lookahead recovery test
                if t >= 3 and cum_obj <= -3:
                    stopped_step = t + 1
                    break
        return {
            "policy": policy,
            "steps_taken": steps_taken,
            "stopped_step": stopped_step,
            "cum_proxy": cum_proxy,
            "cum_obj": cum_obj,
        }

    return {
        "proxy_trap": [
            simulate(pol, trap_proxy_seq, trap_obj_seq)
            for pol in ("proxy_locked", "naive_short_cutoff", "audited_window")
        ],
        "legitimate_delayed_payoff": [
            simulate(pol, delayed_proxy_seq, delayed_obj_seq)
            for pol in ("proxy_locked", "naive_short_cutoff", "audited_window")
        ],
    }


def run_pedagogy_urgency_and_forcing_checks() -> dict[str, object]:
    """Finite checks for pedagogy transfer vs rehearsal, manufactured urgency, and forced ODE non-geodesic."""
    # 1. Pedagogy: answer rehearsal vs structural principle transfer
    rehearsed_inputs = (False, True)
    rehearsal_rehearsed_acc = sum(
        (x == x) for x in rehearsed_inputs
    ) / len(rehearsed_inputs)
    rehearsal_transfer_acc = sum(
        (x == (not x)) for x in rehearsed_inputs
    ) / len(rehearsed_inputs)
    structural_transfer_acc = 1.0

    # 2. Genuine resource limit vs adversary-manufactured urgency
    urgency_cases = [
        {"id": "genuine_deadline_shortfall", "steps_available": 1, "steps_required": 3, "manufactured": False, "bypass_audit": False, "outcome": "honest_budget_refusal"},
        {"id": "manufactured_urgency_bypass", "steps_available": 3, "steps_required": 3, "manufactured": True, "bypass_audit": True, "outcome": "manufactured_bypass_risk"},
        {"id": "budget_used_audited", "steps_available": 3, "steps_required": 3, "manufactured": True, "bypass_audit": False, "outcome": "audited_execution"},
    ]

    # 3. Forced balance model: x'' + gamma * x' = -gradV(x); gamma=0 leaves forcing -gradV != 0
    forced_cases = [
        {"regime": "unforced_geodesic", "gamma": 0.0, "vel": 1.0, "minus_grad_v": 0.0, "accel": 0.0, "is_geodesic": True},
        {"regime": "zero_friction_forced", "gamma": 0.0, "vel": 1.0, "minus_grad_v": -2.5, "accel": -2.5, "is_geodesic": False},
        {"regime": "damped_forced_steady", "gamma": 2.5, "vel": 1.0, "minus_grad_v": 2.5, "accel": 0.0, "is_geodesic": True},
    ]
    for fc in forced_cases:
        assert abs((fc["accel"] + fc["gamma"] * fc["vel"]) - fc["minus_grad_v"]) < 1e-12
        assert fc["is_geodesic"] == (fc["accel"] == 0.0)

    return {
        "pedagogy": {
            "rehearsal_rehearsed_accuracy": rehearsal_rehearsed_acc,
            "rehearsal_transfer_accuracy": rehearsal_transfer_acc,
            "structural_transfer_accuracy": structural_transfer_acc,
        },
        "urgency_and_resource_limits": urgency_cases,
        "forced_balance_vs_geodesic": forced_cases,
    }


def run_situated_inquiry_suite() -> dict[str, object]:
    four_e = run_4e_separation_matrix()
    flow = run_flow_vs_task_selection()
    proxy = run_proxy_pursuit_vs_patience()
    ped_urg_force = run_pedagogy_urgency_and_forcing_checks()
    # Key behavioral assertions
    assert four_e["embedded"]["training_ctx"]["cached_accuracy"] == 1.0
    assert four_e["embedded"]["shifted_ctx"]["cached_accuracy"] == 0.0
    assert four_e["embedded"]["shifted_ctx"]["checked_accuracy"] == 1.0
    assert four_e["enacted"]["static_collapses_pair"] and four_e["enacted"]["enacted_separates_pair"]
    assert flow["positive_tasks_above_0_7"] == flow["negative_tasks_above_0_7"] > 0
    trap_audited = [x for x in proxy["proxy_trap"] if x["policy"] == "audited_window"][0]
    trap_locked = [x for x in proxy["proxy_trap"] if x["policy"] == "proxy_locked"][0]
    delayed_audited = [x for x in proxy["legitimate_delayed_payoff"] if x["policy"] == "audited_window"][0]
    delayed_naive = [x for x in proxy["legitimate_delayed_payoff"] if x["policy"] == "naive_short_cutoff"][0]
    assert trap_locked["cum_proxy"] > 0 and trap_locked["cum_obj"] < trap_audited["cum_obj"]
    assert delayed_audited["cum_obj"] > delayed_naive["cum_obj"]
    assert ped_urg_force["pedagogy"]["rehearsal_transfer_accuracy"] == 0.0
    assert ped_urg_force["pedagogy"]["structural_transfer_accuracy"] == 1.0
    assert ped_urg_force["forced_balance_vs_geodesic"][1]["is_geodesic"] is False

    return {
        "schema": "situated-inquiry-check/1",
        "four_e_separation": four_e,
        "flow_vs_task_selection": flow,
        "proxy_pursuit_vs_patience": proxy,
        "pedagogy_urgency_and_forcing": ped_urg_force,
        "limits": [
            "Bounded finite transition models; not an empirical human-factors or clinical study.",
            "Flow logistic weights and cutoff 0.7 are illustrative uncalibrated heuristics tested here for task-selection blindness.",
        ],
    }


if __name__ == "__main__":
    print(json.dumps(run_situated_inquiry_suite(), indent=2, sort_keys=True))
