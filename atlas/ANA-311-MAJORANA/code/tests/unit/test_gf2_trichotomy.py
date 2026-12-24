"""
Unit tests for GF(2) matrix operations, nilpotency refusal, residual trichotomy,
exact Q(zeta_16) Ising braid identities, parity sectors, and LP dual lower bounds.
AuthorityEffect: None.
"""

from fractions import Fraction
import time

import numpy as np
import pytest

from majorana_evaluator import (
    Cyclotomic16,
    ExactCyclotomicMatrix,
    F2CochainComplex,
    GF2Matrix,
    IsingFusionAlgebra,
    ParityAlgebraModel,
    TrichotomyClass,
    certify_coset_weight_lp_dual,
    classify_residual,
    kitaev_ring_parity_product,
    pfaffian_z2_invariant,
    verify_norm_equivalence,
    verify_phi1_lp_dual_witness,
)
from majorana_mzm_ising import ONE, ONE_OVER_SQRT2, SQRT2, ZERO, ZETA


def test_gf2_matrix_rank_and_solve():
    ident = GF2Matrix.from_array([[1, 0, 0], [0, 1, 0], [0, 0, 1]])
    assert ident.rank() == 3

    b = np.array([1, 1, 0])
    sol = ident.solve(b)
    assert sol is not None
    assert np.array_equal(sol, b)

    sing = GF2Matrix.from_array([[1, 1], [1, 1]])
    assert sing.rank() == 1
    assert sing.solve(np.array([1, 1])) is not None
    assert sing.solve(np.array([1, 0])) is None


def test_cochain_nilpotency_and_refusal():
    d0_data = [
        [1, 1, 0],
        [0, 1, 1],
        [1, 0, 1],
    ]
    d1_data = [[1, 1, 1]]

    complex_valid = F2CochainComplex(
        n0=3,
        n1=3,
        n2=1,
        d0=GF2Matrix.from_array(d0_data),
        d1=GF2Matrix.from_array(d1_data),
    )
    assert complex_valid.is_nilpotent() is True

    d1_invalid = GF2Matrix.from_array([[1, 1, 0]])
    complex_invalid = F2CochainComplex(
        n0=3,
        n1=3,
        n2=1,
        d0=GF2Matrix.from_array(d0_data),
        d1=d1_invalid,
    )
    assert complex_invalid.is_nilpotent() is False

    status, meta = classify_residual(complex_invalid, np.array([1, 0, 0]))
    assert status == TrichotomyClass.REPRESENTATION_INVALID
    assert "d1 * d0 != 0" in meta["reason"]


def test_residual_trichotomy_classification():
    d0_data = [
        [1, 1, 0],
        [0, 1, 1],
        [1, 0, 1],
    ]
    d1_zero = GF2Matrix.from_array([[0, 0, 0]])
    triangle_no_face = F2CochainComplex(
        n0=3,
        n1=3,
        n2=1,
        d0=GF2Matrix.from_array(d0_data),
        d1=d1_zero,
    )
    assert triangle_no_face.betti_1() == 1

    coboundary = np.array([1, 0, 1])
    status, _ = classify_residual(triangle_no_face, coboundary)
    assert status == TrichotomyClass.EXACT

    cycle = np.array([1, 1, 1])
    status, _ = classify_residual(triangle_no_face, cycle)
    assert status == TrichotomyClass.CLOSED_RESIDUAL

    triangle_with_face = F2CochainComplex(
        n0=3,
        n1=3,
        n2=1,
        d0=GF2Matrix.from_array(d0_data),
        d1=GF2Matrix.from_array([[1, 1, 1]]),
    )
    single_edge = np.array([1, 0, 0])
    status, meta = classify_residual(triangle_with_face, single_edge)
    assert status == TrichotomyClass.OPEN_OBSTRUCTION
    assert meta["syndrome_weight"] == 1


def test_norm_equivalence_on_binary_vectors():
    assert verify_norm_equivalence([1, 0, 1, 1, 0, 0, 1]) is True
    assert verify_norm_equivalence([0, 0, 0]) is True
    assert verify_norm_equivalence([1, 1, 1, 1]) is True


def test_ising_fusion_and_exact_cyclotomic16_braid_relations():
    """Verifies MAJ-ISING-BRAID-CHECK / TFQ-1171 / MAJ-C7 over exact Q(zeta_16)."""
    assert isinstance(IsingFusionAlgebra.QUANTUM_DIMS["sigma"], Cyclotomic16)
    assert IsingFusionAlgebra.QUANTUM_DIMS["sigma"] * IsingFusionAlgebra.QUANTUM_DIMS["sigma"] == 2
    assert IsingFusionAlgebra.verify_quantum_dimensions() is True
    assert IsingFusionAlgebra.verify_fusion_associativity() is True
    assert IsingFusionAlgebra.verify_yang_baxter_braid() is True
    assert IsingFusionAlgebra.verify_hexagon_equations() is True
    assert IsingFusionAlgebra.verify_all_exact_identities() is True

    zeta = Cyclotomic16([0, 1, 0, 0, 0, 0, 0, 0])
    power = Cyclotomic16([1])
    for _ in range(8):
        power = power * zeta
    assert power == -1
    assert power * power == 1

    with pytest.raises(TypeError):
        Cyclotomic16([1.0, 0, 0, 0, 0, 0, 0, 0])
    with pytest.raises(TypeError):
        Cyclotomic16([True, 0, 0, 0, 0, 0, 0, 0])

    # Exact field division & multiplicative inverse over Q(zeta_16) [R4-GAP-2]
    assert (ONE / ZETA) * ZETA == ONE
    assert ZETA.inverse() * ZETA == ONE
    assert (1 / SQRT2) == ONE_OVER_SQRT2
    mixed = Cyclotomic16([1, 2, -1, 0, Fraction(1, 3), 0, 1, -2])
    assert (mixed / (ONE + ZETA)) * (ONE + ZETA) == mixed
    assert mixed * mixed.inverse() == ONE
    with pytest.raises(ZeroDivisionError):
        ZERO.inverse()
    with pytest.raises(ZeroDivisionError):
        _ = ONE / ZERO
    with pytest.raises(TypeError):
        _ = ONE / 2.0  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = ONE / True  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = 1.0 / ZETA  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = True / ZETA  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = "1" - ZETA  # type: ignore[operator]

    # Negative controls: mutating F or R breaks Yang-Baxter and hexagon equations
    R, F, B1, _ = IsingFusionAlgebra._braid_matrices_q16()
    bad_f = ExactCyclotomicMatrix([
        [F.data[0][0], -F.data[0][1]],
        [F.data[1][0], F.data[1][1]],
    ])
    bad_b2 = bad_f * R * bad_f
    assert (B1 * bad_b2 * B1) != (bad_b2 * B1 * bad_b2)

    bad_r = ExactCyclotomicMatrix([[R.data[0][0], ZERO], [ZERO, R.data[1][1] * ZETA]])
    bad_r_b2 = F * bad_r * F
    assert (bad_r * bad_r_b2 * bad_r) != (bad_r_b2 * bad_r * bad_r_b2)

    # Corrupting R^{psi,sigma}_sigma sign breaks the hexagon equations
    r_ss = [R.data[0][0], R.data[1][1]]
    bad_r_gs = [ONE, Cyclotomic16([0, 0, 0, 0, 1, 0, 0, 0])]  # +i instead of -i
    hex_mismatches = sum(
        1
        for d in (0, 1)
        for e in (0, 1)
        if r_ss[d] * F.data[d][e] * r_ss[e]
        != F.data[d][0] * bad_r_gs[0] * F.data[0][e] + F.data[d][1] * bad_r_gs[1] * F.data[1][e]
    )
    assert hex_mismatches > 0


def test_parity_observable_algebra_and_sector_splitting():
    """Verifies Claim MAJ-C8: Parity observable algebra P^2 = I, [P, H] = 0, and sector splitting."""
    model = ParityAlgebraModel(num_modes=2)
    assert model.verify_involutory_and_hermitian() is True

    H = np.zeros((4, 4), dtype=complex)
    H[0, 3] = 0.5
    H[3, 0] = 0.5
    H[1, 2] = -0.3
    H[2, 1] = -0.3

    assert model.verify_hamiltonian_commutation(H) is True
    H_even, H_odd = model.sector_splitting(H)
    assert H_even.shape == (2, 2)
    assert H_odd.shape == (2, 2)


def test_pfaffian_z2_topological_invariant():
    """Verifies Claim MAJ-C9, L=2 wrap-around accumulation, and |mu| vs 2|t| phase boundary."""
    assert pfaffian_z2_invariant(mu=0.5, t=1.0, delta=1.0, L=4) == -1
    assert pfaffian_z2_invariant(mu=2.5, t=1.0, delta=1.0, L=4) == 1

    # Regression for L=2 with t != delta (periodic/antiperiodic wrap-around collision)
    assert pfaffian_z2_invariant(0.5, 1.0, 1 / 3, L=2) == -1
    assert kitaev_ring_parity_product(2, 1, Fraction(1, 3), Fraction(1, 2)) == -1
    assert pfaffian_z2_invariant(3.0, 1.0, 1 / 3, L=2) == 1
    assert kitaev_ring_parity_product(2, 1, Fraction(1, 3), 3) == 1

    # Gate 2C regression: boundary sits at |mu| = 2|t|, NOT 2|delta|, across L=2..5
    for sites in (2, 3, 4, 5):
        # Trivial |mu| > 2t even though |mu| < 2*delta (t=1, delta=2, mu=-2.5 -> +1)
        assert pfaffian_z2_invariant(mu=-2.5, t=1.0, delta=2.0, L=sites) == 1
        assert kitaev_ring_parity_product(sites, 1, 2, Fraction(-5, 2)) == 1
        # Topological |mu| < 2t even though |mu| > 2*delta (t=2, delta=1, mu=2.5 -> -1)
        assert pfaffian_z2_invariant(mu=2.5, t=2.0, delta=1.0, L=sites) == -1
        assert kitaev_ring_parity_product(sites, 2, 1, Fraction(5, 2)) == -1

        for mu_q, t_q, d_q in [
            (Fraction(1, 2), Fraction(1), Fraction(1, 4)),
            (Fraction(3), Fraction(1), Fraction(1, 4)),
            (Fraction(-1, 2), Fraction(-2), Fraction(1)),
            (Fraction(5), Fraction(2), Fraction(-3)),
        ]:
            assert pfaffian_z2_invariant(
                mu=float(mu_q), t=float(t_q), delta=float(d_q), L=sites
            ) == kitaev_ring_parity_product(sites, t_q, d_q, mu_q)

    # Gap-closing critical point |mu| == 2|t| yields zero Pfaffian product (0, not -1)
    assert pfaffian_z2_invariant(mu=-2.0, t=1.0, delta=1.0, L=3) == 0
    assert kitaev_ring_parity_product(3, 1, 1, -2) is None

    # Strict bool/float refusal guards on exact Pfaffian and Kitaev BdG builders
    from majorana_mzm_ising import exact_rational_pfaffian, kitaev_ring_bdg_matrix_q

    with pytest.raises(TypeError):
        exact_rational_pfaffian([[0, True], [-1, 0]])  # type: ignore[list-item]
    with pytest.raises(TypeError):
        exact_rational_pfaffian([[0.0, 1.0], [-1.0, 0.0]])  # type: ignore[list-item]
    with pytest.raises(TypeError):
        kitaev_ring_bdg_matrix_q(True, 1, 1, 0, 1)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        kitaev_ring_bdg_matrix_q(3, 1, 1, 0, True)  # type: ignore[arg-type]


def test_lp_dual_exactness_and_fractional_gap_controls():
    """
    Verifies MAJ-OPEN-LP-DUAL-CERTIFIED-CEILING / TFQ-1181 on a small binary code:
    - Exact coboundary returns LP lower bound 0 (never overestimates F2 coset weight).
    - Non-exact parity-check code reports certified rational LP lower bound + dual witness.
    - Invalid dual witness (non-kernel cycle or ||z||_inf > 1) is rejected.
    """
    # Code with parity-check matrix H (rows in ker d0^T):
    # c1 = (1,1,0,1,0,0), c2 = (1,0,1,0,1,0), c3 = (0,1,1,0,0,1)
    # -> d0 columns span ker(H)
    d0 = GF2Matrix.from_array([
        [1, 0, 0],
        [0, 1, 0],
        [0, 0, 1],
        [1, 1, 0],
        [1, 0, 1],
        [0, 1, 1],
    ])
    d1 = GF2Matrix.from_array([
        [1, 1, 0, 1, 0, 0],
        [1, 0, 1, 0, 1, 0],
        [0, 1, 1, 0, 0, 1],
    ])
    cpx = F2CochainComplex(n0=3, n1=6, n2=3, d0=d0, d1=d1)
    assert cpx.is_nilpotent()

    # Exact coboundary (d0 * [1, 1, 0]): LP lower bound MUST be 0
    exact_vec = d0.matvec([1, 1, 0])
    rcpt_exact = certify_coset_weight_lp_dual(cpx, exact_vec)
    assert rcpt_exact.coset_upper_bound == 0
    assert rcpt_exact.lp_lower_bound == Fraction(0)
    assert rcpt_exact.lp_certifies_exact is True
    assert rcpt_exact.exact_gap == Fraction(0)
    assert rcpt_exact.dual_verified is True

    # Non-exact residual r = (0,0,0,1,1,1) has coset weight 2 and LP lower bound 2
    r = [0, 0, 0, 1, 1, 1]
    rcpt = certify_coset_weight_lp_dual(cpx, r)
    assert rcpt.dual_verified is True
    assert rcpt.duality_gap == Fraction(0)
    assert rcpt.lp_lower_bound <= rcpt.coset_upper_bound
    assert all(Fraction(0) <= z <= Fraction(1) for z in rcpt.dual_edge_weights)

    # Negative control: reject a dual witness that violates ||z||_inf <= 1
    ok, _, _ = verify_phi1_lp_dual_witness(
        d0,
        r,
        [[1, 1, 0, 1, 0, 0]],
        [Fraction(2)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    )
    assert ok is False

    # Negative control: reject a vector outside ker_{F2}(d0^T)
    ok_nonker, _, _ = verify_phi1_lp_dual_witness(
        d0,
        r,
        [[0, 0, 0, 1, 0, 0]],
        [Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
    )
    assert ok_nonker is False


def test_trichotomy_benchmark_6x6_torus():
    """Verifies Claims MAJ-C3 & MAJ-C16: polynomial classification on 6x6 torus."""
    from majorana_evaluator import build_tetron_carrier

    t66 = build_tetron_carrier("torus", rows=6, cols=6)
    assert t66.complex.n0 == 36
    assert t66.complex.n1 == 72
    assert t66.h1_dim == 2

    res = np.zeros(t66.complex.n1, dtype=int)
    res[0] = 1

    t0 = time.perf_counter()
    status, _ = classify_residual(t66.complex, res)
    elapsed = time.perf_counter() - t0

    assert status == TrichotomyClass.OPEN_OBSTRUCTION
    assert elapsed < 0.2
