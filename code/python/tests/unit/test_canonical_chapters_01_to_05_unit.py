"""Unit tests for Canonical Chapters 01 through 05.

Tier 1: Local invariants, exact rational identities, and zero external I/O.
"""

from __future__ import annotations

from fractions import Fraction
import pytest

from wdp.chapters import (
    PointedRelation,
    WitnessRole,
    adapt_witness_role,
    check_pointed_relation_predicates,
    closed_form_pointed_census,
    commutator_trace_obstruction,
    connection_laplacian_hermitian_psd,
    create_typed_witness,
    discrete_wigner_signed_valuation,
    enumerate_pointed_relations,
    evaluate_ch01,
    evaluate_ch02,
    evaluate_ch03,
    evaluate_ch04,
    evaluate_ch05,
    find_fixed_points,
    mub_rank1_projector_sum_identity,
    partition_refinement_congruence,
    solve_triangle_circulation_certificate,
    verify_growth_monotonicity,
    verify_no_equivariant_selection,
)
from wdp.core import AuthorityEffect, GaussianRational, RefusalCode


def test_ch01_pointed_relation_census():
    """Verify enumeration matches closed form counts for n=1, 2."""
    for n in (1, 2):
        enum_rels = enumerate_pointed_relations(n)
        cf = closed_form_pointed_census(n)
        assert len(enum_rels) == cf.total

        rel_count = sum(1 for r in enum_rels if (r.a, r.b) in r.relation)
        assert rel_count == cf.related

        dist_count = sum(1 for r in enum_rels if r.a != r.b)
        assert dist_count == cf.distinct

        # Countermodel 1: R = {(0, 0)} on Fin 1 has R(a, b) but not a != b
        cm1 = PointedRelation(carrier=(0,), relation=frozenset([(0, 0)]), a=0, b=0)
        p1 = check_pointed_relation_predicates(cm1)
        assert p1["is_related"] is True
        assert p1["is_distinct"] is False

        # Countermodel 2: Empty relation on Fin 2 has a != b but not R(a, b)
        cm2 = PointedRelation(carrier=(0, 1), relation=frozenset(), a=0, b=1)
        p2 = check_pointed_relation_predicates(cm2)
        assert p2["is_related"] is False
        assert p2["is_distinct"] is True

    res = evaluate_ch01()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch02_witness_role_isolation():
    """Verify strict isolation among all 7 witness roles."""
    tok_res = create_typed_witness(WitnessRole.REGISTRATION, "tag_0", {"k": "v"})
    assert tok_res.is_ok
    token = tok_res.value
    assert token.role == WitnessRole.REGISTRATION
    assert len(token.digest) == 64

    # Every unadapted cross-role coercion must fail with SCOPE_VIOLATION
    for target in WitnessRole:
        if target != token.role:
            coercion = adapt_witness_role(token, target, declared_hypotheses=())
            assert not coercion.is_ok
            assert coercion.code == RefusalCode.SCOPE_VIOLATION

    # Lawful coercion succeeds with explicit adapter
    valid_hyp = f"ADAPTER_{token.role.name}_TO_{WitnessRole.RECEIPT.name}"
    adapted = adapt_witness_role(token, WitnessRole.RECEIPT, declared_hypotheses=(valid_hyp,))
    assert adapted.is_ok
    assert adapted.value.role == WitnessRole.RECEIPT

    res = evaluate_ch02()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch03_symmetry_and_retention():
    """Verify nonselection under Sym(n) and Hopcroft partition refinement."""
    assert verify_no_equivariant_selection(2) is True
    assert verify_no_equivariant_selection(3) is True

    # Hopcroft congruence on 4 states with clone pair {1, 2}
    states = (0, 1, 2, 3)
    transitions = {"a": {0: 1, 1: 3, 2: 3, 3: 3}}
    readouts = {0: "start", 1: "mid", 2: "mid", 3: "end"}
    blocks = partition_refinement_congruence(states, transitions, readouts)
    assert len(blocks) == 3
    assert frozenset({1, 2}) in blocks

    res = evaluate_ch03()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_ch04_cochains_and_dual_certificates():
    """Verify filled triangle K3 dual certificate and growth monotonicity."""
    cert = solve_triangle_circulation_certificate()
    assert cert.phi1 == Fraction(2, 1)
    assert cert.gamma2 == Fraction(2, 1)
    assert cert.d1_norm == Fraction(1, 1)
    assert cert.r_cl == Fraction(1, 1)
    assert cert.dual_circulation == (Fraction(1, 1), Fraction(1, 1), Fraction(-1, 1))

    # Dual circulation divergence-free check
    div0 = -cert.dual_circulation[0] - cert.dual_circulation[2]
    div1 = cert.dual_circulation[0] - cert.dual_circulation[1]
    div2 = cert.dual_circulation[1] + cert.dual_circulation[2]
    assert div0 == 0 and div1 == 0 and div2 == 0

    # Growth monotonicity
    assert verify_growth_monotonicity(Fraction(2, 1), Fraction(3, 1)) is True
    assert verify_growth_monotonicity(Fraction(2, 1), Fraction(1, 1)) is False

    res = evaluate_ch04()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE


def test_genuine_triangle_circulation_duality():
    """Assert triangle circulation solves exact 2-phase simplex with zero duality gap."""
    res = solve_triangle_circulation_certificate()
    assert res.phi1 == Fraction(2, 1)
    assert res.gamma2 == Fraction(2, 1)
    assert res.d1_norm == Fraction(1, 1)
    assert res.r_cl == Fraction(1, 1)
    assert res.dual_circulation == (Fraction(1, 1), Fraction(1, 1), Fraction(-1, 1))
    assert res.potential == (Fraction(0, 1), Fraction(0, 1), Fraction(0, 1))



def test_ch05_quantum_carriers_and_valuations():
    """Verify connection Laplacian PSD property, commutator obstruction, and Wigner negativity."""
    vertices = (0, 1)
    edges = ((0, 1),)
    transports = {(0, 1): GaussianRational.from_parts(0, 1)}
    weights = {(0, 1): Fraction(1, 1)}
    is_herm, is_psd = connection_laplacian_hermitian_psd(vertices, edges, transports, weights)
    assert is_herm is True
    assert is_psd is True

    # Commutator trace obstruction in dim 2, 3, 4
    for d in (2, 3, 4):
        assert commutator_trace_obstruction(d, Fraction(1, 1)) is True

    # Wigner valuation in dim 3
    wigner = discrete_wigner_signed_valuation(3)
    assert wigner["wigner_origin_value"] == Fraction(-1, 3)
    assert wigner["has_negative_quasiprobability"] is True

    # MUB identity in dim 3
    assert mub_rank1_projector_sum_identity(3) is True

    res = evaluate_ch05()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE
