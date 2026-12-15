"""Fixture presence for experiments A, B, and C.

This module does not edit papers and does not run a Lake build.
``same_profile_holds`` checks the finite equation shape only.
"""
from __future__ import annotations

from pathlib import Path

SEARCH_PATHS = (
    "fm/lean/Aleph/0.0.0.0.3.Obstruction.lean",
    "fm/lean/Math/InformationTheory/ReportFiberDescent.lean",
    "fm/lean/Math/AlgebraicTopology/FiniteCochain.lean",
    "fm/lean/Aleph/0.4.0.0.0.CyclePeriod.lean",
    "fm/aleph_ir/bridge/finite_lift_obstruction.py",
    "fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean",
    "atlas/papers/000_anomalon_cosmos/ANA-666-ONE/paper.md",
    "atlas/papers/000_anomalon_cosmos/ANA-668-ALEPH/paper.md",
)


def same_profile_holds(weights, values):
    """Per-index check of ``w p * total v = v p * total w``.

    The result is one boolean per index on these two rows. It is not a
    Lean replay of ``WeightProfile.lean``.
    """
    if len(weights) != len(values):
        raise ValueError("weight and value rows differ in length")
    total_w = sum(weights)
    total_v = sum(values)
    return [weights[index] * total_v == values[index] * total_w
            for index in range(len(weights))]


def fixture_report(repo_root):
    root = Path(repo_root)
    fixtures = []
    for rel in SEARCH_PATHS:
        fixtures.append({"path": rel, "exists": (root / rel).is_file()})
    return {
        "fixtures": fixtures,
        "lean_replay": "not-run",
        "experiment_a": "not-run",
        "experiment_b_lean": "not-run",
        "experiment_c_lean": "not-run",
        "experiment_c_python": "equation-only",
        "papers_changed": False,
        "one_derivation": "not-manufactured",
        "blocker": "Lean replay of experiments A, B, and C needs a Lake build; it was not run",
    }
