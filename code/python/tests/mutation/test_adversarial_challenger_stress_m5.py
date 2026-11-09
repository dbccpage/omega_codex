"""Milestone 5 Adversarial Challenger Stress Harness and Empirical Falsification Suite.

Role: Empirical Challenger
Scope:
1. Adversarially stress test runtime float/bool firewalls in wdp.core, quantum_supplements, and genesis_bridges.
2. Adversarially stress test Helstrom state discrimination, Born rule bounds, Pythagorean unitary reachability,
   and Peres-Horodecki PPT entanglement witnesses.
3. Empirically verify fail-closed invariants and document exact boundary conditions.

AuthorityEffect: None; exact rational arithmetic and claim hygiene enforcement.
"""

from __future__ import annotations

from fractions import Fraction
import math
import numpy as np
import pytest

from wdp.core import (
    Accepted,
    GaussianRational,
    Outcome,
    RefusalCode,
    Refused,
    require_fraction,
    require_gaussian,
    require_gaussian_matrix,
    require_int,
    require_matrix,
    require_vector,
)
from wdp.quantum_supplements import (
    compute_helstrom_bound,
    compute_toric_syndrome_dimension,
    construct_entanglement_witness,
    discrete_unitary_orbit,
    evaluate_born_difference,
    evaluate_sorkin_i3,
    evaluate_trotter_m1_dimension,
    partial_transpose_b,
    pythagorean_unitary_2x2,
    check_ray_reachability,
    spectral_projector_difference,
    verify_davis_kahan_bound,
    verify_entanglement_witness,
    verify_frame_rigidity,
    verify_helstrom_certificate,
    verify_orthogonal_basis,
    verify_phase_boundary_telescoping,
    verify_readout_nonselection,
    verify_sesquilinear_symmetry,
    verify_state_effect_readout,
    verify_trotter_pair_normalization,
)
from wdp.genesis_bridges import (
    compute_sharp_completion_dimensions,
    deterministic_replay,
    evaluate_future_horizon_compression,
    root_gauge_normalize,
    scale_factor_difference,
    verify_arity_cost_uniqueness,
    verify_horizon_collision_at_2h_plus_1,
    verify_marked_transport,
    verify_swap_diamond,
)
from wdp.quantum_supplements.linalg_utils import (
    gmat_dagger,
    gmat_eye,
    gmat_mul,
    gmat_trace,
    gmat_zeros,
)


# =====================================================================
# 1. Adversarial Firewall Stress Testing: Primitive Types
# =====================================================================

def test_adversarial_firewall_primitive_types():
    """Verify strict fail-closed rejection of Python/numpy floats, booleans, and complex numbers."""
    adversarial_floats = [
        0.5,
        1.0,
        -2.71828,
        1e-10,
        1e300,
        float("inf"),
        float("-inf"),
        float("nan"),
    ]
    adversarial_np_floats = [
        np.float64(0.5),
        np.float64(1.0),
        np.float32(0.5),
        np.float32(1.0),
    ]
    adversarial_bools = [
        True,
        False,
        np.bool_(True),
        np.bool_(False),
    ]
    adversarial_complex = [
        1.0 + 2.0j,
        0.0 + 1.0j,
        complex(0.5, 0.5),
        np.complex128(1.0 + 2.0j),
    ]

    # Test require_int
    for val in adversarial_floats + adversarial_np_floats + adversarial_bools + adversarial_complex:
        with pytest.raises(TypeError):
            require_int(val)

    # Valid ints must pass require_int
    assert require_int(0) == 0
    assert require_int(42) == 42
    assert require_int(-999) == -999
    assert require_int(10**30) == 10**30

    # Test require_fraction
    for val in adversarial_floats + adversarial_np_floats + adversarial_bools + adversarial_complex:
        with pytest.raises(TypeError):
            require_fraction(val)

    # Valid rationals must pass require_fraction
    assert require_fraction(5) == Fraction(5, 1)
    assert require_fraction(Fraction(3, 7)) == Fraction(3, 7)

    # Test require_gaussian
    for val in adversarial_floats + adversarial_np_floats + adversarial_bools + adversarial_complex:
        with pytest.raises(TypeError):
            require_gaussian(val)

    # Valid gaussians must pass require_gaussian
    assert require_gaussian(3) == GaussianRational.from_parts(3, 0)
    assert require_gaussian(Fraction(1, 2)) == GaussianRational.from_parts(Fraction(1, 2), 0)
    assert require_gaussian(GaussianRational.from_parts(1, 2)) == GaussianRational.from_parts(1, 2)

    # Test GaussianRational construction firewalls
    for bad in [0.5, 1e-10, True, False, np.float64(1.0), np.bool_(True)]:
        with pytest.raises(TypeError):
            GaussianRational(bad, 0)
        with pytest.raises(TypeError):
            GaussianRational(0, bad)
        with pytest.raises(TypeError):
            GaussianRational.from_parts(bad, 0)
        with pytest.raises(TypeError):
            GaussianRational.from_parts(0, bad)


# =====================================================================
# 2. Adversarial Firewall Stress Testing: Vectors and Matrices
# =====================================================================

def test_adversarial_firewall_vectors_and_matrices():
    """Verify strict fail-closed rejection of ragged, non-sequence, or float-tainted matrices."""
    # Vectors
    with pytest.raises(TypeError):
        require_vector([1, 2, 0.5])
    with pytest.raises(TypeError):
        require_vector([1, True, 3])
    with pytest.raises(TypeError):
        require_vector([np.float64(1.0)])
    assert require_vector([]) == ()
    assert require_vector([1, Fraction(2, 3)]) == (Fraction(1, 1), Fraction(2, 3))

    # Matrices
    malformed_matrices = [
        "not a matrix",
        12345,
        [1, 2, 3],                         # Rows are not sequences
        [[1, 2], [3]],                     # Non-uniform row length (ragged)
        [[1, 2, 3], [4, 5]],               # Non-uniform row length
        [[1, 0], 2],                       # One row is a scalar
        [[1, 0.5], [0, 1]],                # Float injection
        [[True, 0], [0, 1]],               # Boolean injection
        [[np.float64(1.0), 0], [0, 1]],    # NumPy float injection
        [[1, 2j], [0, 1]],                 # Complex injection
    ]

    for m in malformed_matrices:
        with pytest.raises((TypeError, ValueError)):
            require_matrix(m)
        with pytest.raises((TypeError, ValueError)):
            require_gaussian_matrix(m)

    # Valid empty matrices
    assert require_matrix([]) == ()
    assert require_gaussian_matrix([]) == ()


# =====================================================================
# 3. Adversarial Firewall Stress Testing: Quantum Supplements
# =====================================================================

def test_adversarial_quantum_supplements_firewalls():
    """Verify all quantum supplement entry points fail-closed on float/bool injection."""
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    rho_valid = ((one, zero), (zero, zero))
    rho_float = ((0.5, zero), (zero, 0.5))
    rho_bool = ((True, zero), (zero, False))
    rho_ragged = ((one, zero), (zero,))

    # 1. compute_helstrom_bound
    assert not compute_helstrom_bound(rho_valid, rho_valid, 0.5).is_ok
    assert not compute_helstrom_bound(rho_valid, rho_valid, True).is_ok
    assert not compute_helstrom_bound(rho_valid, rho_valid, 1e-10).is_ok
    assert not compute_helstrom_bound(rho_float, rho_valid, Fraction(1, 2)).is_ok
    assert not compute_helstrom_bound(rho_bool, rho_valid, Fraction(1, 2)).is_ok
    assert not compute_helstrom_bound(rho_ragged, rho_valid, Fraction(1, 2)).is_ok
    # Non-Hermitian
    rho_non_herm = ((one, one), (zero, zero))
    assert not compute_helstrom_bound(rho_non_herm, rho_valid, Fraction(1, 2)).is_ok

    # 2. evaluate_born_difference
    assert not evaluate_born_difference(rho_float, rho_valid, rho_valid).is_ok
    assert not evaluate_born_difference(rho_valid, rho_bool, rho_valid).is_ok
    assert not evaluate_born_difference(rho_valid, rho_valid, rho_float).is_ok

    # 3. verify_state_effect_readout
    assert not verify_state_effect_readout(rho_float, [rho_valid]).is_ok
    assert not verify_state_effect_readout(rho_valid, [rho_bool]).is_ok

    # 4. pythagorean_unitary_2x2
    assert not pythagorean_unitary_2x2(3.0, 4, 5).is_ok
    assert not pythagorean_unitary_2x2(3, True, 5).is_ok
    assert not pythagorean_unitary_2x2(3, 4, 5.0).is_ok
    assert not pythagorean_unitary_2x2(3, 4, 0).is_ok
    assert not pythagorean_unitary_2x2(3, 4, 6).is_ok  # 9 + 16 != 36

    # 5. check_ray_reachability
    assert not check_ray_reachability([0.5, 0], [1, 0]).is_ok
    assert not check_ray_reachability([True, 0], [1, 0]).is_ok
    assert not check_ray_reachability([one, zero], [zero, zero]).is_ok  # Zero vector

    # 6. discrete_unitary_orbit
    u_valid = pythagorean_unitary_2x2(3, 4, 5).value
    assert not discrete_unitary_orbit(rho_float, [one, zero], 2).is_ok
    assert not discrete_unitary_orbit(u_valid, [0.5, zero], 2).is_ok
    assert not discrete_unitary_orbit(u_valid, [one, zero], 2.0).is_ok
    assert not discrete_unitary_orbit(u_valid, [one, zero], True).is_ok

    # 7. construct_entanglement_witness
    assert not construct_entanglement_witness(rho_float, 2, 2).is_ok
    assert not construct_entanglement_witness(rho_valid, 2.0, 2).is_ok
    assert not construct_entanglement_witness(rho_valid, 2, True).is_ok

    # 8. verify_entanglement_witness
    assert not verify_entanglement_witness(rho_float, rho_valid, 2, 2).is_ok
    assert not verify_entanglement_witness(rho_valid, rho_bool, 2, 2).is_ok

    # 9. spectral_projector_difference
    assert not spectral_projector_difference(rho_float, rho_valid).is_ok
    assert not spectral_projector_difference(rho_valid, rho_bool).is_ok

    # 10. verify_davis_kahan_bound
    assert not verify_davis_kahan_bound(rho_valid, rho_valid, rho_valid, rho_valid, gap=0.5).is_ok
    assert not verify_davis_kahan_bound(rho_valid, rho_valid, rho_valid, rho_valid, gap=True).is_ok
    assert not verify_davis_kahan_bound(rho_valid, rho_valid, rho_valid, rho_valid, gap=Fraction(0, 1)).is_ok

    # 11. Other quantum supplements
    assert not verify_sesquilinear_symmetry([[1.0, 0], [0, 1]]).is_ok
    assert not verify_orthogonal_basis([[1.0, 0], [0, 1]]).is_ok
    assert not verify_frame_rigidity([1.0, 2.0]).is_ok
    assert not evaluate_sorkin_i3(1.0, 1, 1, 1, 1, 1, 1).is_ok
    assert not verify_phase_boundary_telescoping([1.0, 2.0]).is_ok
    assert not compute_toric_syndrome_dimension(1.0).is_ok
    assert not verify_trotter_pair_normalization([[1.0, 0], [0, 1]], [[0, 1], [1, 0]]).is_ok
    assert not evaluate_trotter_m1_dimension(2.0).is_ok


# =====================================================================
# 4. Adversarial Firewall Stress Testing: Genesis Bridges
# =====================================================================

def test_adversarial_genesis_bridges_firewalls():
    """Verify all genesis bridge entry points fail-closed on float/bool injection."""
    # 1. deterministic_replay
    assert not deterministic_replay(1.0).is_ok
    assert not deterministic_replay([123]).is_ok

    # 2. scale_factor_difference
    assert not scale_factor_difference([1.0, 2.0], [0], [1]).is_ok
    assert not scale_factor_difference([True, False], [0], [1]).is_ok
    assert not scale_factor_difference([1, 2], [1.0], [1]).is_ok
    assert not scale_factor_difference([1, 2], [True], [1]).is_ok
    assert not scale_factor_difference([1, 2], [5], [1]).is_ok  # Index out of bounds

    # 3. verify_arity_cost_uniqueness
    assert not verify_arity_cost_uniqueness(lambda k: Fraction(k, 1), max_k=1.0).is_ok
    assert not verify_arity_cost_uniqueness(lambda k: Fraction(k, 1), max_k=True).is_ok
    assert not verify_arity_cost_uniqueness(lambda k: Fraction(k, 1), max_k=1).is_ok  # max_k < 2
    with pytest.raises(TypeError):
        verify_arity_cost_uniqueness(lambda k: float(k), max_k=3)
    with pytest.raises(TypeError):
        verify_arity_cost_uniqueness(lambda k: True, max_k=3)

    # 4. root_gauge_normalize
    assert not root_gauge_normalize([[1.0, 0], [0, 1]]).is_ok
    assert not root_gauge_normalize([[True, 0], [0, 1]]).is_ok
    assert not root_gauge_normalize([[1, 0], [0]]).is_ok  # Non-square

    # 5. verify_marked_transport
    assert not verify_marked_transport([[1.0, 0], [0, 1]], [(0, 1, 0)]).is_ok
    assert not verify_marked_transport([[1, 0], [0, 1]], [(True, 1, 0)]).is_ok
    assert not verify_marked_transport([[1, 0], [0, 1]], [(0, 5, 0)]).is_ok  # Out of bounds

    # 6. verify_swap_diamond
    assert not verify_swap_diamond({"p_uv1": 0.5, "p_v1w": 1, "p_uv2": 1, "p_v2w": 0.5}).is_ok
    assert not verify_swap_diamond({"p_uv1": True, "p_v1w": 1, "p_uv2": 1, "p_v2w": 1}).is_ok

    # 7. compute_sharp_completion_dimensions
    assert not compute_sharp_completion_dimensions([[1.0, 0]], [[1.0, 0]]).is_ok

    # 8. evaluate_future_horizon_compression
    assert not evaluate_future_horizon_compression([1.0, 2], h=2).is_ok
    assert not evaluate_future_horizon_compression([True, 2], h=2).is_ok
    assert not evaluate_future_horizon_compression([1, 2], h=2.0).is_ok
    assert not evaluate_future_horizon_compression([1, 2], h=True).is_ok
    assert not evaluate_future_horizon_compression([-1, 2], h=2).is_ok  # Negative count
    assert not evaluate_future_horizon_compression([1, 2], h=-1).is_ok  # Negative h
    # Scope violation: T > 2h
    res_scope = evaluate_future_horizon_compression([3, 2], h=2)  # T=5 > 2h=4
    assert not res_scope.is_ok
    assert res_scope.code == RefusalCode.SCOPE_VIOLATION

    # 9. verify_horizon_collision_at_2h_plus_1
    assert not verify_horizon_collision_at_2h_plus_1(2.0).is_ok
    assert not verify_horizon_collision_at_2h_plus_1(True).is_ok
    assert not verify_horizon_collision_at_2h_plus_1(0).is_ok  # h < 1


# =====================================================================
# 5. Quantum Algorithm: Helstrom State Discrimination Boundary Tests
# =====================================================================

def test_quantum_helstrom_exact_boundary_conditions():
    """Verify Helstrom bound at boundary trace distance 0 (identical) and 1 (orthogonal)."""
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)

    # Boundary 1: Identical states (trace distance = 0)
    rho_pure = ((one, zero), (zero, zero))
    for p_num, p_den, expected_succ in [
        (1, 2, Fraction(1, 2)),
        (1, 3, Fraction(2, 3)),
        (3, 4, Fraction(3, 4)),
        (0, 1, Fraction(1, 1)),
        (1, 1, Fraction(1, 1)),
    ]:
        p = Fraction(p_num, p_den)
        res = compute_helstrom_bound(rho_pure, rho_pure, p)
        assert res.is_ok
        cert = res.value
        assert cert.trace_distance == Fraction(0, 1)
        assert cert.p_succ == expected_succ
        v = verify_helstrom_certificate(cert)
        assert v.is_ok and v.value is True

    # Boundary 2: Orthogonal computational basis states (trace distance = 1)
    rho_0 = ((one, zero), (zero, zero))
    rho_1 = ((zero, zero), (zero, one))
    res_ortho = compute_helstrom_bound(rho_0, rho_1, Fraction(1, 2))
    assert res_ortho.is_ok
    cert_ortho = res_ortho.value
    assert cert_ortho.trace_distance == Fraction(1, 1)
    assert cert_ortho.p_succ == Fraction(1, 1)
    assert verify_helstrom_certificate(cert_ortho).is_ok

    # Boundary 3: Orthogonal rotated basis states in Q(i)
    # |psi> = 3/5|0> + 4/5|1>, |psi_perp> = -4/5|0> + 3/5|1>
    p_9 = GaussianRational.from_parts(Fraction(9, 25), 0)
    p_12 = GaussianRational.from_parts(Fraction(12, 25), 0)
    p_m12 = GaussianRational.from_parts(Fraction(-12, 25), 0)
    p_16 = GaussianRational.from_parts(Fraction(16, 25), 0)
    rho_rot = ((p_9, p_12), (p_12, p_16))
    sigma_rot = ((p_16, p_m12), (p_m12, p_9))

    res_rot = compute_helstrom_bound(rho_rot, sigma_rot, Fraction(1, 2))
    assert res_rot.is_ok
    cert_rot = res_rot.value
    assert cert_rot.trace_distance == Fraction(1, 1)
    assert cert_rot.p_succ == Fraction(1, 1)
    assert verify_helstrom_certificate(cert_rot).is_ok

    # Boundary 4: Overlapping states with rational trace distance
    # |0> vs (3/5|0> + 4/5|1>): overlap = 9/25, trace distance = 4/5, P_succ = 9/10
    res_overlap = compute_helstrom_bound(rho_0, rho_rot, Fraction(1, 2))
    assert res_overlap.is_ok
    cert_overlap = res_overlap.value
    assert cert_overlap.trace_distance == Fraction(4, 5)
    assert cert_overlap.p_succ == Fraction(9, 10)
    assert verify_helstrom_certificate(cert_overlap).is_ok


# =====================================================================
# 6. Quantum Algorithm: Born Rule Exact Bounds and Invariants
# =====================================================================

def test_quantum_born_rule_exact_bounds_and_invariants():
    """Verify Born rule normalization, non-negativity, trace distance bound, and nonselection."""
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    p0 = ((one, zero), (zero, zero))
    p1 = ((zero, zero), (zero, one))

    # Mixed state: 3/4 |0><0| + 1/4 |1><1|
    p_3_4 = GaussianRational.from_parts(Fraction(3, 4), 0)
    p_1_4 = GaussianRational.from_parts(Fraction(1, 4), 0)
    rho_mixed = ((p_3_4, zero), (zero, p_1_4))

    # 1. Normalization: complete POVM {P0, P1} sums to 1
    v_norm = verify_state_effect_readout(rho_mixed, [p0, p1])
    assert v_norm.is_ok and v_norm.value is True

    # 2. Incomplete POVM: sum != 1 refused
    v_incomplete = verify_state_effect_readout(rho_mixed, [p0])
    assert not v_incomplete.is_ok
    assert v_incomplete.code == RefusalCode.CERTIFICATE_MISMATCH

    # 3. Negative effect refused
    neg_one = GaussianRational.from_parts(-1, 0)
    two = GaussianRational.from_parts(2, 0)
    p_neg = ((neg_one, zero), (zero, zero))
    p_two = ((two, zero), (zero, one))
    v_neg = verify_state_effect_readout(rho_mixed, [p_neg, p_two])
    assert not v_neg.is_ok
    assert v_neg.code == RefusalCode.CERTIFICATE_MISMATCH

    # 4. Equality saturation of trace distance bound |Tr(E(rho - sigma))| <= 1/2 ||rho - sigma||_1
    res_hel = compute_helstrom_bound(rho_mixed, p0, Fraction(1, 2))
    assert res_hel.is_ok
    pi_plus = res_hel.value.pi_plus
    diff_report = evaluate_born_difference(rho_mixed, p0, pi_plus)
    assert diff_report.is_ok
    rep = diff_report.value
    assert rep.satisfies_bound is True
    # The Helstrom projector exactly saturates the trace distance bound
    assert rep.diff == rep.trace_distance_bound == Fraction(1, 4)

    # 5. Nonselection of quadratic R2 vs quartic R4 readouts
    # Superposition (3/5, 4/5)
    amp1 = GaussianRational.from_parts(Fraction(3, 5), 0)
    amp2 = GaussianRational.from_parts(Fraction(4, 5), 0)
    non_sel = verify_readout_nonselection([amp1, amp2])
    assert non_sel.is_ok
    assert non_sel.value.is_r2_unit is True
    assert non_sel.value.r4_differs is True
    # R4 = (81/625 + 256/625) / 1 = 337/625
    assert non_sel.value.r4_value == Fraction(337, 625)


# =====================================================================
# 7. Quantum Algorithm: Pythagorean Unitaries and Orbit Conservation
# =====================================================================

def test_quantum_pythagorean_unitary_conservation_and_reachability():
    """Verify U^dagger U = I over Q(i), state norm conservation, and two-squares reachability."""
    # 1. Exact unitarity across diverse Pythagorean triples
    pythagorean_triples = [
        (3, 4, 5),
        (5, 12, 13),
        (8, 15, 17),
        (7, 24, 25),
        (20, 21, 29),
        (-3, 4, 5),
        (3, -4, 5),
        (3, 4, -5),
    ]
    eye2 = gmat_eye(2)
    for a, b, c in pythagorean_triples:
        res = pythagorean_unitary_2x2(a, b, c)
        assert res.is_ok
        u = res.value
        # U^dagger U == I
        assert gmat_mul(gmat_dagger(u), u) == eye2
        # U U^dagger == I
        assert gmat_mul(u, gmat_dagger(u)) == eye2

    # 2. Multi-step discrete orbit state purity / norm-squared conservation
    res_u = pythagorean_unitary_2x2(3, 4, 5)
    u = res_u.value
    psi0 = (GaussianRational.from_parts(1, 0), GaussianRational.from_parts(0, 0))
    orbit_res = discrete_unitary_orbit(u, psi0, 20)
    assert orbit_res.is_ok
    orbit = orbit_res.value
    assert len(orbit) == 21
    for step_idx, st in enumerate(orbit):
        norm_sq = st[0].norm_sq() + st[1].norm_sq()
        assert norm_sq == Fraction(1, 1), f"Purity violated at step {step_idx}: {norm_sq}"

    # 3. Two-squares rational ray reachability oracle
    # Ratio = 1: (1, 0) to (3/5, 4/5)
    r1 = check_ray_reachability(
        psi0,
        (GaussianRational.from_parts(Fraction(3, 5), 0), GaussianRational.from_parts(Fraction(4, 5), 0)),
    )
    assert r1.is_ok and r1.value.reachable is True

    # Ratio = 1/2 = (1/2)^2 + (1/2)^2: (1, 0) to (1, 1)
    r2 = check_ray_reachability(
        psi0,
        (GaussianRational.from_parts(1, 0), GaussianRational.from_parts(1, 0)),
    )
    assert r2.is_ok and r2.value.reachable is True

    # Ratio = 1/5: 5 is 1 mod 4 prime (5 = 1^2 + 2^2)
    r5 = check_ray_reachability(
        psi0,
        (GaussianRational.from_parts(2, 0), GaussianRational.from_parts(1, 0)),
    )
    assert r5.is_ok and r5.value.reachable is True

    # Unreachable: Ratio = 1/3 (prime 3 = 3 mod 4 has odd exponent -1)
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    v_3 = (one, one, one)
    r3 = check_ray_reachability((one, zero, zero), v_3)
    assert r3.is_ok and r3.value.reachable is False

    # Unreachable: Ratio = 1/7 (prime 7 = 3 mod 4 has odd exponent -1)
    v_7 = (GaussianRational.from_parts(2, 0), one, one, one)  # 4 + 1 + 1 + 1 = 7
    r7 = check_ray_reachability((one, zero, zero, zero), v_7)
    assert r7.is_ok and r7.value.reachable is False


# =====================================================================
# 8. Quantum Algorithm: PPT Entanglement Witness on Separable States
# =====================================================================

def test_quantum_ppt_entanglement_witness_separable_states():
    """Verify that separable product and mixed states pass the PPT criterion."""
    zero = GaussianRational.from_parts(0, 0)
    one = GaussianRational.from_parts(1, 0)
    half = GaussianRational.from_parts(Fraction(1, 2), 0)
    quarter = GaussianRational.from_parts(Fraction(1, 4), 0)

    # 1. Pure product state |00><00|
    rho_00 = (
        (one, zero, zero, zero),
        (zero, zero, zero, zero),
        (zero, zero, zero, zero),
        (zero, zero, zero, zero),
    )
    cert_00 = construct_entanglement_witness(rho_00, 2, 2)
    assert cert_00.is_ok
    assert cert_00.value.is_entangled is False

    # 2. Pure product state |01><01|
    rho_01 = (
        (zero, zero, zero, zero),
        (zero, one, zero, zero),
        (zero, zero, zero, zero),
        (zero, zero, zero, zero),
    )
    cert_01 = construct_entanglement_witness(rho_01, 2, 2)
    assert cert_01.is_ok
    assert cert_01.value.is_entangled is False

    # 3. Maximally mixed state 1/4 I_4
    rho_mixed = tuple(tuple(quarter if i == j else zero for j in range(4)) for i in range(4))
    cert_mixed = construct_entanglement_witness(rho_mixed, 2, 2)
    assert cert_mixed.is_ok
    assert cert_mixed.value.is_entangled is False

    # 4. Classical mixture of product states 1/2 |00><00| + 1/2 |11><11|
    rho_sep = (
        (half, zero, zero, zero),
        (zero, zero, zero, zero),
        (zero, zero, zero, zero),
        (zero, zero, zero, half),
    )
    cert_sep = construct_entanglement_witness(rho_sep, 2, 2)
    assert cert_sep.is_ok
    assert cert_sep.value.is_entangled is False

    # 5. Negative controls for verify_entanglement_witness
    # Witness that is positive everywhere (e.g. Identity matrix)
    w_identity = tuple(tuple(one if i == j else zero for j in range(4)) for i in range(4))
    res_fake1 = verify_entanglement_witness(rho_00, w_identity, 2, 2)
    assert not res_fake1.is_ok
    assert res_fake1.code == RefusalCode.CERTIFICATE_MISMATCH

    # Witness that is negative on a product state |00>
    neg_half = GaussianRational.from_parts(Fraction(-1, 2), 0)
    w_fake2 = (
        (neg_half, zero, zero, zero),
        (zero, half, zero, zero),
        (zero, zero, half, zero),
        (zero, zero, zero, half),
    )
    res_fake2 = verify_entanglement_witness(rho_00, w_fake2, 2, 2)
    assert not res_fake2.is_ok
    assert res_fake2.code == RefusalCode.CERTIFICATE_MISMATCH

    # Non-Hermitian witness
    w_non_herm = (
        (one, one),
        (zero, one),
    )
    res_fake3 = verify_entanglement_witness(rho_00, w_non_herm, 1, 2)
    assert not res_fake3.is_ok
    assert res_fake3.code in (RefusalCode.CERTIFICATE_MISMATCH, RefusalCode.INVALID_INPUT)


# =====================================================================
# 9. Empirical Falsification: Defect Analysis in construct_entanglement_witness
# =====================================================================

def test_quantum_ppt_entanglement_witness_bell_states_defect_finding():
    """Empirically document the defect in construct_entanglement_witness across the 4 Bell states.

    FINDING:
    construct_entanglement_witness currently checks only the (1, 2) submatrix of rho_pt
    and hardcodes the witness P_{|psi->}^{T_B}. Consequently:
    - |phi+> is detected (is_entangled=True) because its coherence is mapped by partial
      transpose to (1, 2).
    - |psi-> (canonical Bell singlet), |psi+>, and |phi-> are MISIDENTIFIED as unentangled
      (is_entangled=False) despite having negative partial transpose eigenvalues (-1/2).

    This test verifies:
    1. The exact current defect on |psi->, |psi+>, |phi->.
    2. The mathematically correct dual-block certification oracle proving all 4 Bell states
       are certified when both (0, 3) and (1, 2) submatrices of rho_pt are evaluated.
    """
    zero = GaussianRational.from_parts(0, 0)
    half = GaussianRational.from_parts(Fraction(1, 2), 0)
    neg_half = GaussianRational.from_parts(Fraction(-1, 2), 0)

    # All 4 maximally entangled Bell states
    rho_phi_plus = ((half, zero, zero, half), (zero, zero, zero, zero), (zero, zero, zero, zero), (half, zero, zero, half))
    rho_phi_minus = ((half, zero, zero, neg_half), (zero, zero, zero, zero), (zero, zero, zero, zero), (neg_half, zero, zero, half))
    rho_psi_plus = ((zero, zero, zero, zero), (zero, half, half, zero), (zero, half, half, zero), (zero, zero, zero, zero))
    rho_psi_minus = ((zero, zero, zero, zero), (zero, half, neg_half, zero), (zero, neg_half, half, zero), (zero, zero, zero, zero))

    # --- Current Implementation Behavior ---
    cert_phi_p = construct_entanglement_witness(rho_phi_plus, 2, 2)
    assert cert_phi_p.is_ok
    assert cert_phi_p.value.is_entangled is True
    assert cert_phi_p.value.entangled_value == Fraction(-1, 2)

    # Remediated Behavior: All 4 Bell states certified as entangled with value -1/2
    cert_phi_m = construct_entanglement_witness(rho_phi_minus, 2, 2)
    assert cert_phi_m.is_ok
    assert cert_phi_m.value.is_entangled is True
    assert cert_phi_m.value.entangled_value == Fraction(-1, 2)

    cert_psi_p = construct_entanglement_witness(rho_psi_plus, 2, 2)
    assert cert_psi_p.is_ok
    assert cert_psi_p.value.is_entangled is True
    assert cert_psi_p.value.entangled_value == Fraction(-1, 2)

    cert_psi_m = construct_entanglement_witness(rho_psi_minus, 2, 2)
    assert cert_psi_m.is_ok
    assert cert_psi_m.value.is_entangled is True
    assert cert_psi_m.value.entangled_value == Fraction(-1, 2)

    # --- Verification of Full Dual-Block Certification Oracle ---
    def _exact_sqrt(f: Fraction) -> Fraction | None:
        if f < 0:
            return None
        sn, sd = math.isqrt(f.numerator), math.isqrt(f.denominator)
        return Fraction(sn, sd) if sn * sn == f.numerator and sd * sd == f.denominator else None

    def dual_block_witness_oracle(r_mat):
        rho_pt = partial_transpose_b(r_mat, 2, 2)
        # Check Block (0, 3)
        a0, d0, b0 = rho_pt[0][0].re, rho_pt[3][3].re, rho_pt[0][3]
        disc0 = (a0 - d0) ** 2 + 4 * b0.norm_sq()
        s0 = _exact_sqrt(disc0)
        if s0 is not None and ((a0 + d0 - s0) / 2 < 0):
            lam = (a0 + d0 - s0) / 2
            vx = -b0 if b0 != zero else (GaussianRational.from_parts(1, 0) if a0 < d0 else zero)
            vy = GaussianRational.from_parts(a0 - lam, 0) if b0 != zero else (GaussianRational.from_parts(1, 0) if a0 >= d0 else zero)
            norm_v = vx.norm_sq() + vy.norm_sq()
            p = [[zero] * 4 for _ in range(4)]
            p[0][0] = GaussianRational.from_parts(vx.norm_sq() / norm_v, 0)
            p[0][3] = vx * vy.conj() * GaussianRational.from_parts(Fraction(1, 1) / norm_v, 0)
            p[3][0] = vy * vx.conj() * GaussianRational.from_parts(Fraction(1, 1) / norm_v, 0)
            p[3][3] = GaussianRational.from_parts(vy.norm_sq() / norm_v, 0)
            w = partial_transpose_b(tuple(tuple(r) for r in p), 2, 2)
            val = gmat_trace(gmat_mul(w, r_mat)).re
            return w, val, (val < 0)

        # Check Block (1, 2)
        a1, d1, b1 = rho_pt[1][1].re, rho_pt[2][2].re, rho_pt[1][2]
        disc1 = (a1 - d1) ** 2 + 4 * b1.norm_sq()
        s1 = _exact_sqrt(disc1)
        if s1 is not None and ((a1 + d1 - s1) / 2 < 0):
            lam = (a1 + d1 - s1) / 2
            vx = -b1 if b1 != zero else (GaussianRational.from_parts(1, 0) if a1 < d1 else zero)
            vy = GaussianRational.from_parts(a1 - lam, 0) if b1 != zero else (GaussianRational.from_parts(1, 0) if a1 >= d1 else zero)
            norm_v = vx.norm_sq() + vy.norm_sq()
            p = [[zero] * 4 for _ in range(4)]
            p[1][1] = GaussianRational.from_parts(vx.norm_sq() / norm_v, 0)
            p[1][2] = vx * vy.conj() * GaussianRational.from_parts(Fraction(1, 1) / norm_v, 0)
            p[2][1] = vy * vx.conj() * GaussianRational.from_parts(Fraction(1, 1) / norm_v, 0)
            p[2][2] = GaussianRational.from_parts(vy.norm_sq() / norm_v, 0)
            w = partial_transpose_b(tuple(tuple(r) for r in p), 2, 2)
            val = gmat_trace(gmat_mul(w, r_mat)).re
            return w, val, (val < 0)

        return rho_pt, Fraction(0, 1), False

    # Under the dual-block oracle, all 4 Bell states are certified and pass verify_entanglement_witness
    for name, st in [
        ("|phi+>", rho_phi_plus),
        ("|phi->", rho_phi_minus),
        ("|psi+>", rho_psi_plus),
        ("|psi->", rho_psi_minus),
    ]:
        w, val, is_ent = dual_block_witness_oracle(st)
        assert is_ent is True, f"Failed to certify entanglement for {name}"
        assert val == Fraction(-1, 2), f"Expected value -1/2 for {name}, got {val}"
        v_res = verify_entanglement_witness(st, w, 2, 2)
        assert v_res.is_ok and v_res.value is True, f"Witness verification failed for {name}"
