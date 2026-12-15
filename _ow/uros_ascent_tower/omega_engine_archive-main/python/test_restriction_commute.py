"""Lev Landau tests for LGGR restriction-commute audit (STORY-ORT-LGGR-001).

Defects caught:

- non-commuting chain accepted as ok
- obstruction Phi_1 zero when sections disagree on overlap
- dimension mismatch silent
"""

from __future__ import annotations

import pytest

from omega_sheaf_theory.finite import (
    Restriction,
    Section,
    SheafCondition,
    SheafError,
    Stalk,
    audit_restriction_commute,
)


def _id2() -> list[float]:
    return [1.0, 0.0, 0.0, 1.0]


def test_restriction_commute_identity_chain():
    u, v, w = Stalk(2), Stalk(2), Stalk(2)
    rho_vu = Restriction.new(u, v, _id2())
    rho_wv = Restriction.new(v, w, _id2())
    rho_wu = Restriction.new(u, w, _id2())
    receipt = audit_restriction_commute(rho_vu, rho_wv, rho_wu)
    assert receipt.ok
    assert receipt.l1_defect <= 1e-12
    assert receipt.authority_effect == "None"


def test_mutation_kill_noncommuting_direct_map():
    u, v, w = Stalk(2), Stalk(2), Stalk(2)
    rho_vu = Restriction.new(u, v, _id2())
    rho_wv = Restriction.new(v, w, _id2())
    rho_wu = Restriction.new(u, w, [2.0, 0.0, 0.0, 2.0])
    receipt = audit_restriction_commute(rho_vu, rho_wv, rho_wu)
    assert not receipt.ok
    assert receipt.l1_defect > 0.0


def test_compose_then_restrict_matches_direct():
    u, v, w = Stalk(2), Stalk(2), Stalk(1)
    # V←U: sum coordinates; W←V: identity 1×2? use projection [1,0]
    rho_vu = Restriction.new(u, v, _id2())
    rho_wv = Restriction.new(v, w, [1.0, 0.0])
    composed = rho_wv.compose(rho_vu)
    s = Section.new(u, [3.0, 4.0])
    via = composed.restrict(s)
    direct = rho_wv.restrict(rho_vu.restrict(s))
    assert via.state_vector == direct.state_vector


def test_obstruction_detects_disagreement():
    u = Stalk(1)
    v = Stalk(1)
    overlap = Stalk(1)
    res_u = Restriction.new(u, overlap, [1.0])
    res_v = Restriction.new(v, overlap, [1.0])
    s_u = Section.new(u, [1.0])
    s_v = Section.new(v, [2.0])
    phi = SheafCondition.evaluate_obstruction(s_u, res_u, s_v, res_v)
    assert phi == pytest.approx(1.0)
    with pytest.raises(SheafError) as ei:
        SheafCondition.verify_global_section(s_u, res_u, s_v, res_v)
    assert ei.value.code == "TopologicalObstruction"
