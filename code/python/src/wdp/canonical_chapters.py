"""Central facade and registry for Canonical Chapters 1 through 22.

AuthorityEffect: None; constructive dispatch registry under ROP typed refusal.
"""

from __future__ import annotations

from typing import Any, Callable

from wdp.core import Accepted, AuthorityEffect, Outcome, RefusalCode, Refused
from wdp.chapters import (
    evaluate_ch01,
    evaluate_ch02,
    evaluate_ch03,
    evaluate_ch04,
    evaluate_ch05,
    evaluate_ch06,
    evaluate_ch07,
    evaluate_ch08,
    evaluate_ch09,
    evaluate_ch10,
    evaluate_ch11,
    evaluate_ch12,
    evaluate_ch13,
    evaluate_ch14,
    evaluate_ch15,
    evaluate_ch16,
    evaluate_ch17,
    evaluate_ch18,
    evaluate_ch19,
    evaluate_ch20,
    evaluate_ch21,
    evaluate_ch22,
)

CANONICAL_CHAPTER_EVALUATORS: dict[int, Callable[[], Outcome[dict[str, Any]]]] = {
    1: evaluate_ch01,
    2: evaluate_ch02,
    3: evaluate_ch03,
    4: evaluate_ch04,
    5: evaluate_ch05,
    6: evaluate_ch06,
    7: evaluate_ch07,
    8: evaluate_ch08,
    9: evaluate_ch09,
    10: evaluate_ch10,
    11: evaluate_ch11,
    12: evaluate_ch12,
    13: evaluate_ch13,
    14: evaluate_ch14,
    15: evaluate_ch15,
    16: evaluate_ch16,
    17: evaluate_ch17,
    18: evaluate_ch18,
    19: evaluate_ch19,
    20: evaluate_ch20,
    21: evaluate_ch21,
    22: evaluate_ch22,
}

CANONICAL_CHAPTER_REGISTRY: dict[int, dict[str, Any]] = {
    1: {"title": "The admitted cut", "module": "wdp.chapters.ch01_admitted_cut", "lean": "WitnessedDifference.PointedRelation"},
    2: {"title": "Residuals and the typed witness taxonomy", "module": "wdp.chapters.ch02_residuals_witness", "lean": "WitnessedDifference.Difference"},
    3: {"title": "Symmetry, nonselection, and the price of retention", "module": "wdp.chapters.ch03_symmetry_retention", "lean": "WitnessedDifference.Symmetry"},
    4: {"title": "Finite cochains, quotients, and certificates", "module": "wdp.chapters.ch04_cochains_quotients", "lean": "WitnessedDifference.Boundaries"},
    5: {"title": "Optional quantum-capable carriers", "module": "wdp.chapters.ch05_quantum_carriers", "lean": "WitnessedDifference.Boundaries"},
    6: {"title": "Recurrence, succession, and constitutive order", "module": "wdp.chapters.ch06_succession_order", "lean": "WitnessedDifference.Succession"},
    7: {"title": "Duration, exactness, periods, and clocks", "module": "wdp.chapters.ch07_duration_clocks", "lean": "WitnessedDifference.History"},
    8: {"title": "Multiplicity, additive weight, and finite probability", "module": "wdp.chapters.ch08_multiplicity_weight", "lean": "WitnessedDifference.Probability"},
    9: {"title": "Probability scope fences", "module": "wdp.chapters.ch09_probability_fences", "lean": "WitnessedDifference.Probability"},
    10: {"title": "A layered observer architecture", "module": "wdp.chapters.ch10_layered_observer", "lean": "WitnessedDifference.ObserverResolution"},
    11: {"title": "Intersubjective presentation, descent, and redundancy", "module": "wdp.chapters.ch11_intersubjective_descent", "lean": "WitnessedDifference.FiniteRouting"},
    12: {"title": "The observation ladder", "module": "wdp.chapters.ch12_observation_ladder", "lean": "WitnessedDifference.Observer"},
    13: {"title": "Measurement as a typed extension of observation", "module": "wdp.chapters.ch13_measurement_extension", "lean": "WitnessedDifference.Measurement"},
    14: {"title": "Self-reference and the awareness boundary", "module": "wdp.chapters.ch14_self_reference", "lean": "WitnessedDifference.SelfReferenceBridges"},
    15: {"title": "Authority is a separate layer", "module": "wdp.chapters.ch15_authority_isolation", "lean": "WitnessedDifference.PolicyObserverAdapter"},
    16: {"title": "Spatial/history diagnostics and curved-complex fork", "module": "wdp.chapters.ch16_spatial_curvature", "lean": "WitnessedDifference.Descent"},
    17: {"title": "Finite weighted histories", "module": "wdp.chapters.ch17_weighted_histories", "lean": "WitnessedDifference.SemiringCoarseGraining"},
    18: {"title": "Quantum reconstruction as an audit", "module": "wdp.chapters.ch18_quantum_audit", "lean": "WitnessedDifference.ReconstructionClassification"},
    19: {"title": "The unpaid quantum interfaces", "module": "wdp.chapters.ch19_unpaid_interfaces", "lean": "WitnessedDifference.PacketAdapter"},
    20: {"title": "Relative completeness for observer-indexed presentations", "module": "wdp.chapters.ch20_relative_completeness", "lean": "WitnessedDifference.FaithfulRepresentation"},
    21: {"title": "Falsifiers, nonclaims, and open obligations", "module": "wdp.chapters.ch21_open_obligations", "lean": "WitnessedDifference.FoundationalBridges"},
    22: {"title": "Synthesis: what the finite calculus establishes", "module": "wdp.chapters.ch22_synthesis_calculus", "lean": "WitnessedDifference.FiniteDerivations"},
}


def evaluate_canonical_chapter(chapter_num: int) -> Outcome[dict[str, Any]]:
    """Evaluate a canonical chapter by index (1..22) with typed ROP refusal."""
    if isinstance(chapter_num, (float, bool)) or not isinstance(chapter_num, int):
        return Refused(
            code=RefusalCode.SCOPE_VIOLATION,
            message=f"Chapter number must be an integer, got {type(chapter_num).__name__} ({chapter_num})",
        )
    evaluator = CANONICAL_CHAPTER_EVALUATORS.get(chapter_num)
    if evaluator is None:
        return Refused(
            code=RefusalCode.SCOPE_VIOLATION,
            message=f"Chapter {chapter_num} out of canonical range [1, 22]",
        )
    return evaluator()


def evaluate_all_canonical_chapters() -> Outcome[dict[int, dict[str, Any]]]:
    """Execute all 22 canonical chapters end-to-end, certifying exact arithmetic."""
    results: dict[int, dict[str, Any]] = {}
    for ch, evaluator in CANONICAL_CHAPTER_EVALUATORS.items():
        outcome = evaluator()
        if not outcome.is_ok:
            return Refused(
                code=outcome.code,
                message=f"Canonical Chapter {ch} evaluation refused: {outcome.message}",
            )
        assert outcome.authority_effect == AuthorityEffect.NONE
        results[ch] = outcome.value
    return Accepted(results)
