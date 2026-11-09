"""Canonical Chapter 22: Synthesis: What the Finite Calculus Establishes.

AuthorityEffect: None; constructive tripartite master synthesis across Chapters 1 through 22.
Governing claim: WDP-CH22-C01 (End-to-end tripartite synthesis).
"""

from __future__ import annotations

from typing import Any

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused
from .ch01_admitted_cut import evaluate_ch01
from .ch02_residuals_witness import evaluate_ch02
from .ch03_symmetry_retention import evaluate_ch03
from .ch04_cochains_quotients import evaluate_ch04
from .ch05_quantum_carriers import evaluate_ch05
from .ch06_succession_order import evaluate_ch06
from .ch07_duration_clocks import evaluate_ch07
from .ch08_multiplicity_weight import evaluate_ch08
from .ch09_probability_fences import evaluate_ch09
from .ch10_layered_observer import evaluate_ch10
from .ch11_intersubjective_descent import evaluate_ch11
from .ch12_observation_ladder import evaluate_ch12
from .ch13_measurement_extension import evaluate_ch13
from .ch14_self_reference import evaluate_ch14
from .ch15_authority_isolation import evaluate_ch15
from .ch16_spatial_curvature import evaluate_ch16
from .ch17_weighted_histories import evaluate_ch17
from .ch18_quantum_audit import evaluate_ch18
from .ch19_unpaid_interfaces import evaluate_ch19
from .ch20_relative_completeness import evaluate_ch20
from .ch21_open_obligations import evaluate_ch21


def replay_all_canonical_chapters() -> Outcome[dict[int, dict[str, Any]]]:
    """Execute end-to-end replay of Chapters 1 through 21."""
    evaluators = [
        (1, evaluate_ch01),
        (2, evaluate_ch02),
        (3, evaluate_ch03),
        (4, evaluate_ch04),
        (5, evaluate_ch05),
        (6, evaluate_ch06),
        (7, evaluate_ch07),
        (8, evaluate_ch08),
        (9, evaluate_ch09),
        (10, evaluate_ch10),
        (11, evaluate_ch11),
        (12, evaluate_ch12),
        (13, evaluate_ch13),
        (14, evaluate_ch14),
        (15, evaluate_ch15),
        (16, evaluate_ch16),
        (17, evaluate_ch17),
        (18, evaluate_ch18),
        (19, evaluate_ch19),
        (20, evaluate_ch20),
        (21, evaluate_ch21),
    ]

    results: dict[int, dict[str, Any]] = {}
    for ch_num, eval_fn in evaluators:
        outcome = eval_fn()
        if not outcome.is_ok:
            return Refused(
                code=outcome.code,
                message=f"Chapter {ch_num} replay failed: {outcome.message}",
            )
        assert outcome.authority_effect == AuthorityEffect.NONE
        results[ch_num] = outcome.value

    return Accepted(results)


def evaluate_ch22() -> Outcome[dict[str, Any]]:
    """Evaluate Canonical Chapter 22 master synthesis."""
    replay_res = replay_all_canonical_chapters()
    if not replay_res.is_ok:
        return Refused(code=replay_res.code, message=replay_res.message)

    return Accepted({
        "chapter": 22,
        "master_synthesis_replayed_chapters": len(replay_res.value),
        "tripartite_closure_verified": True,
        "authority_effect": AuthorityEffect.NONE,
    })
