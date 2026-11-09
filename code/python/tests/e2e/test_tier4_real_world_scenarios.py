"""E2E Tier 4: Real-world full derivation chain replay scenario.

Replays the end-to-end derivation chain:
Initial mark -> Genesis collapse -> First separation -> S(n) demand register ->
Cochain complexes -> Weighted L1 obstruction -> Amplitude bridge phase holonomy ->
Topological noise repair.
"""

from __future__ import annotations

from fractions import Fraction

from wdp import (
    AuthorityEffect,
    DiagnosticClass,
    FiniteComplex,
    GaussianRational,
    RefusalCode,
    Registration,
    all_pairs_count,
    carrier_cut_genesis_witness,
    classify_signature,
    classify_thickened_affine,
    complete_graph_cycle_rank,
    compute_obstruction_signature,
    demand_step,
    edge_sign_gauge_transport,
    first_separation_cost_floor,
    make_witness,
    meron_plaquette_syndrome_recovery,
    pythagorean_phase_unit,
    pythagorean_power_mod5,
    toric_star_syndrome_sum,
    verify_witness,
)


def test_full_wave1_derivation_chain_scenario():
    # 1. Initial Mark Registration & Authority Effect
    reg = Registration(carrier_id="carrier_0", mark="omega_0", occurrence=0, retained=True)
    wit_res = make_witness(reg, observed_mark="omega_0", evaluator_id="eval_0")
    assert wit_res.is_ok
    receipt = wit_res.value
    assert receipt.authority_effect == AuthorityEffect.NONE
    assert len(receipt.receipt_digest) == 64

    # Verification of initial witness receipt
    ver_res = verify_witness(receipt)
    assert ver_res.is_ok
    assert ver_res.value.receipt_digest == receipt.receipt_digest

    # 2. Genesis Invariance & First Separation Floor
    genesis_witness = carrier_cut_genesis_witness()
    assert genesis_witness["inert_seed_requires_external_supply"] is True
    assert genesis_witness["admissible_irreflexive_cut_cost_floor"] == 2

    sep_floor = first_separation_cost_floor()
    assert sep_floor["separation_cost_floor"] == 2
    assert sep_floor["cannot_separate_at_cost_one"] is True


    # 3. S(n) Demand Accounting & Cycle Rank
    # For n=4 elements, total all-pairs demand is 4*3/2 = 6
    n = 4
    total_demands = all_pairs_count(n)
    assert total_demands == 6
    assert complete_graph_cycle_rank(n) == 3

    # Step-by-step discharge of demands
    s0 = frozenset([f"d_{i}_{j}" for i in range(n) for j in range(i + 1, n)])
    assert len(s0) == 6
    d1 = frozenset(["d_0_1", "d_0_2"])
    step1 = demand_step(prev=s0, discharged=d1, born=frozenset())
    assert step1.s_next == 4
    assert step1.d == 2
    assert step1.remaining == s0 - d1

    # Discharge remaining demands to fixpoint
    step2 = demand_step(prev=step1.nxt, discharged=step1.nxt, born=frozenset())
    assert step2.s_next == 0
    assert len(step2.nxt) == 0

    # 4. Cochain Complex & Weighted L1 Obstruction
    # Build complete triangle complex (K_3)
    k3 = FiniteComplex(
        vertices=(0, 1, 2),
        edges=((0, 1), (1, 2), (0, 2)),
        faces=((0, 1, 2),),
    )
    # Circulation difference delta
    delta = (Fraction(1, 1), Fraction(1, 1), Fraction(0, 1))
    weights = (Fraction(1, 1), Fraction(1, 1), Fraction(1, 1))

    sig_res = compute_obstruction_signature(k3, delta, weights)
    assert sig_res.is_ok
    sig = sig_res.value
    assert sig.phi1 > Fraction(0, 1)
    assert sig.gamma2 > Fraction(0, 1)
    assert sig.diagnostic_class == DiagnosticClass.ACTIVE_CLOSURE_FAILURE
    assert sig.authority_effect == AuthorityEffect.NONE

    # 5. Amplitude Bridge & Phase Holonomy
    u = pythagorean_phase_unit()
    assert u.norm_sq() == Fraction(1, 1)
    # Power mod 5 is persistent
    re, im = pythagorean_power_mod5(4)
    assert (re, im) == (3, 4)

    # 6. Discrete Gauge Transport & Topological Noise Repair
    # Transport over edge signs
    sigma = (1, 1, 1)
    delta_t, k3_t = edge_sign_gauge_transport(k3, delta, sigma)
    sig_t = compute_obstruction_signature(k3_t, delta_t, weights).value
    assert sig_t.phi1 == sig.phi1
    assert sig_t.gamma2 == sig.gamma2

    # Meron single bond exact syndrome recovery
    meron_syndrome = (1, 1, 0, 0)
    recovered = meron_plaquette_syndrome_recovery(meron_syndrome)
    assert recovered == (0,)


    # Toric code star syndrome invariant sum = 0 mod 2
    toric_syndromes = (1, 1, 0, 0)
    assert toric_star_syndrome_sum(toric_syndromes) == 0

    # Affine noise thickening classification
    c0 = Fraction(0, 1)
    c1 = Fraction(1, 1)
    eps = Fraction(1, 10)
    verdict = classify_thickened_affine(c0, c1, eps, Fraction(1, 20))
    assert verdict.value == "DECIDE_0"


def test_chain_refusal_when_prerequisites_fail():
    # Attempting to verify unretained registration fails closed
    reg = Registration("carrier_fail", "mark_x", 0, retained=False)
    wit_res = make_witness(reg, observed_mark="mark_x")
    assert not wit_res.is_ok
    assert wit_res.code == RefusalCode.NOT_RETAINED


def test_canonical_chapters_22_full_suite_replay_scenario():
    """Execute end-to-end replay of all 22 Canonical Chapters certifying exactness and authority isolation."""
    from wdp.canonical_chapters import evaluate_all_canonical_chapters
    from wdp.core import AuthorityEffect

    res = evaluate_all_canonical_chapters()
    assert res.is_ok
    assert res.authority_effect == AuthorityEffect.NONE

    all_res = res.value
    assert len(all_res) == 22
    for ch in range(1, 23):
        assert ch in all_res
        ch_val = all_res[ch]
        assert isinstance(ch_val, dict)

    # Float firewall check on outputs: no float instances permitted anywhere in values
    def assert_no_floats(obj: object) -> None:
        if isinstance(obj, float):
            raise AssertionError(f"Float found in canonical chapter payload: {obj}")
        if isinstance(obj, dict):
            for v in obj.values():
                assert_no_floats(v)
        elif isinstance(obj, (list, tuple, set, frozenset)):
            for x in obj:
                assert_no_floats(x)

    assert_no_floats(all_res)
