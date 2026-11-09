"""Unit tests for wdp.genesis_and_sn: demand accounting, identity vs profile, S(n) Postnikov, and realification."""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.core import GaussianRational
from wdp.genesis_and_sn import (
    all_pairs_count,
    carrier_cut_genesis_witness,
    closed_baseline_tree_census,
    demand_step,
    first_separation_cost_floor,
    realify_2x2,
    verify_identity_is_index_not_profile,
    verify_mirror_non_identification,
    verify_primitive_difference_laws,
    verify_sn_postnikov_refusal,
    verify_torsor_and_operations,
    verify_zero_equivalence_quotient,
)


def test_all_pairs_demand_accounting():
    assert all_pairs_count(0) == 0
    assert all_pairs_count(1) == 0
    assert all_pairs_count(2) == 1
    assert all_pairs_count(3) == 3
    assert all_pairs_count(4) == 6

    # Step: prev={p1, p2}, discharge {p1}, born {p3}
    step = demand_step(
        prev=frozenset(["p1", "p2"]),
        discharged=frozenset(["p1"]),
        born=frozenset(["p3"]),
    )
    assert step.s == 2
    assert step.d == 1
    assert step.b == 1
    assert step.s_next == 2
    assert step.nxt == frozenset(["p2", "p3"])


def test_identity_is_index_not_profile():
    res = verify_identity_is_index_not_profile()
    assert res["distinct_indices"] is True
    assert res["profiles_coincide"] is True
    assert res["identity_separated_from_profile"] is True


def test_sn_postnikov_refusal():
    res = verify_sn_postnikov_refusal()
    assert res["pi0_s0"] == 0
    assert res["pi0_s1"] == 1
    assert res["sn_tower_refuted"] is True


def test_first_separation_cost_floor():
    res = first_separation_cost_floor()
    assert res["separation_cost_floor"] == 2
    assert res["cannot_separate_at_cost_one"] is True


def test_realify_2x2():
    # Identity matrix in Q(i)
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    mat_c = ((one, zero), (zero, one))

    r4 = realify_2x2(mat_c)
    assert len(r4) == 4
    assert len(r4[0]) == 4

    # Real trace of realification is 2 * Re(tr(A)) = 2 * (1 + 1) = 4
    tr_r4 = r4[0][0] + r4[1][1] + r4[2][2] + r4[3][3]
    assert tr_r4 == Fraction(4, 1)


def test_closed_baseline_tree_census():
    res = closed_baseline_tree_census()
    assert res["all_terminate"] is True
    assert res["total_branches"] == 4


def test_carrier_cut_genesis_witness():
    w = carrier_cut_genesis_witness()
    assert w["inert_seed_requires_external_supply"] is True
    assert w["admissible_irreflexive_cut_cost_floor"] == 2


def test_verify_genesis_record_seed_baseline():
    """Verify scripts/verify_genesis_record.py seed hash-manifest baseline (DER-20)."""
    from pathlib import Path
    import sys

    repo_root = Path(__file__).resolve().parents[4]
    scripts_dir = str(repo_root / "scripts")
    if scripts_dir not in sys.path:
        sys.path.insert(0, scripts_dir)
    import verify_genesis_record

    summary = verify_genesis_record.verify(repo_root)
    assert summary["verified"] is True
    assert summary["answers"] == 25
    assert summary["conversations"] == 9


def test_primitive_difference_torsor_mirror_and_zero_equivalence():
    """Verify DER-01..05 and DER-29 difference, torsor, mirror, and zero-equivalence laws."""
    res_pd = verify_primitive_difference_laws()
    assert res_pd["all_laws_hold"] is True

    res_tor = verify_torsor_and_operations()
    assert res_tor["torsor_verified"] is True

    res_mir = verify_mirror_non_identification()
    assert res_mir["non_identified"] is True
    assert res_mir["two_torsion_obstruction"] is True

    res_ze = verify_zero_equivalence_quotient()
    assert res_ze["reflexive_ok"] is True
    assert res_ze["symmetric_ok"] is True
    assert res_ze["distinct_quotient_classes"] == 2


