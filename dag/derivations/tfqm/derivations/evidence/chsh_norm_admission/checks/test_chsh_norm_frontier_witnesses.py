"""Exact witness replays for derivation-DAG nodes near the inner-product question.

Each test recomputes, in exact rational arithmetic unless noted, the finite witness behind
the node named in its "Reference" comment (dag/derivation_dag.json). A witness check is
evidence for the instance it evaluates, not a proof of the node's general statement.
NT-23 uses floating point (arcsine values); NT-05 and NT-08 use floating point for a
p-norm and a complex sesquilinear form.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
from typing import Sequence


# ---------------------------------------------------------------------------
# Linear Algebra & Exact Arithmetic Helpers
# ---------------------------------------------------------------------------

def mat_mul_frac(
    a: Sequence[Sequence[Fraction]],
    b: Sequence[Sequence[Fraction]],
) -> list[list[Fraction]]:
    rows = len(a)
    cols = len(b[0])
    inner = len(b)
    return [
        [sum((a[i][k] * b[k][j] for k in range(inner)), Fraction(0)) for j in range(cols)]
        for i in range(rows)
    ]


def mat_transpose_frac(a: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def mat_eq_frac(
    a: Sequence[Sequence[Fraction]],
    b: Sequence[Sequence[Fraction]],
) -> bool:
    return len(a) == len(b) and all(
        len(ra) == len(rb) and all(x == y for x, y in zip(ra, rb))
        for ra, rb in zip(a, b)
    )


def det_3x3_frac(m: Sequence[Sequence[Fraction]]) -> Fraction:
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


# ---------------------------------------------------------------------------
# NT-01: Pre-Genesis Free Monoid Non-Isomorphism & Collapse Barrier
# Reference: PG-FREE-MONOID-NONISO
# ---------------------------------------------------------------------------

def test_nt01_pregenesis_free_monoid_nonisomorphism_barrier() -> None:
    """NT-01: Checks that on a 1-symbol alphabet Sigma_1 = {a}, the free monoid
    Sigma_1^* = {epsilon, a, aa, ...} has distinct word lengths whereas any collapse
    map identifying a*a = a collapses Sigma_1^* to a 2-element idempotent monoid,
    and checks non-commutativity ab != ba on Sigma_2 = {a, b}.
    """
    words_sigma1 = ["" * k if k == 0 else "a" * k for k in range(6)]
    lengths = [len(w) for w in words_sigma1]
    assert lengths == [0, 1, 2, 3, 4, 5]
    # Concatenation adds lengths in the free monoid
    for i in range(3):
        for j in range(3):
            assert len(words_sigma1[i] + words_sigma1[j]) == lengths[i] + lengths[j]

    # Idempotent quotient a*a = a collapses all non-empty words to "a"
    def collapse_idempotent(w: str) -> str:
        return "" if len(w) == 0 else "a"

    quotient_carrier = {collapse_idempotent(w) for w in words_sigma1}
    assert quotient_carrier == {"", "a"}
    assert len(quotient_carrier) == 2 < len(words_sigma1)

    # On 2-symbol alphabet Sigma_2 = {a, b}, concatenation is non-commutative
    w_ab = "a" + "b"
    w_ba = "b" + "a"
    assert w_ab != w_ba


# ---------------------------------------------------------------------------
# NT-03: 1-Cochain Quotient Norm Phi_1 vs. KKT Dual Flow Certificate
# Reference: L1-FRAMEWORK-KKT-CERT
# ---------------------------------------------------------------------------

def test_nt03_cochain_quotient_l1_kkt_duality_certificate() -> None:
    """NT-03: On the 3-cycle C_3 with edges (0,1), (1,2), (2,0), checks exact
    zero duality gap between primal quotient norm inf_f ||alpha - d_0 f||_1 and
    dual circulation max_{|w_e| <= 1, d_0^T w = 0} <w, alpha>.
    """
    # C_3 coboundary d_0(f0, f1, f2) = (f1 - f0, f2 - f1, f0 - f2)
    # Sum of coboundary edges is identically 0 on the cycle.
    alpha = (Fraction(5, 2), Fraction(-1, 2), Fraction(3, 2))
    cycle_holonomy = sum(alpha, Fraction(0))
    assert cycle_holonomy == Fraction(7, 2)

    # Dual witness w = (1, 1, 1) satisfies ||w||_inf = 1 and d_0^T w = (0, 0, 0)
    w_dual = (Fraction(1), Fraction(1), Fraction(1))
    dual_pairing = sum(w * a for w, a in zip(w_dual, alpha))
    assert dual_pairing == cycle_holonomy

    # Exact primal minimizer f0 = 0, f1 = 5/2, f2 = 2 gives d_0 f = (5/2, -1/2, -2)
    # Residual alpha - d_0 f = (0, 0, 7/2), whose l1 norm equals 7/2 = dual_pairing.
    f_opt = (Fraction(0), Fraction(5, 2), Fraction(2))
    d0_f = (f_opt[1] - f_opt[0], f_opt[2] - f_opt[1], f_opt[0] - f_opt[2])
    residual = tuple(a - df for a, df in zip(alpha, d0_f))
    primal_l1 = sum(abs(r) for r in residual)
    assert primal_l1 == dual_pairing == Fraction(7, 2)


# ---------------------------------------------------------------------------
# NT-04: L1 Additivity Defect Characterization (Same-Sign Cone)
# Reference: L1-QM020-THM2A-L1-ADDITIVITY-DEFECT
# ---------------------------------------------------------------------------

def test_nt04_l1_additivity_defect_same_sign_characterization() -> None:
    """NT-04: Checks that D_1(x, y) := |x| + |y| - |x + y| satisfies D_1(x, y) == 0 iff x*y >= 0,
    and D_1(x, y) == 2*min(|x|, |y|) when x*y < 0.
    """
    samples = [Fraction(-5, 2), Fraction(-1), Fraction(0), Fraction(3, 4), Fraction(4)]
    for x in samples:
        for y in samples:
            d1 = abs(x) + abs(y) - abs(x + y)
            assert d1 >= 0
            if x * y >= 0:
                assert d1 == 0
            else:
                assert d1 == 2 * min(abs(x), abs(y)) > 0


# ---------------------------------------------------------------------------
# NT-05: Strict L_p (p > 1) Subadditivity on Disjoint Supports
# Reference: L1-QM020-THM2B-MINKOWSKI
# ---------------------------------------------------------------------------

def test_nt05_strict_lp_subadditivity_on_disjoint_supports() -> None:
    """NT-05: On disjoint basis vectors e_1 = (a, 0) and e_2 = (0, b) with a, b > 0,
    checks that ||e_1 + e_2||_p == ||e_1||_p + ||e_2||_p holds at p = 1 and fails
    strictly (||e_1 + e_2||_p < ||e_1||_p + ||e_2||_p) for all tested p > 1.
    """
    a, b = 3.0, 4.0
    # At p = 1: (a + b) == a + b
    assert abs((a + b) - (a + b)) == 0.0
    # For p > 1: (a^p + b^p)^(1/p) < a + b
    for p in [1.25, 1.5, 2.0, 3.0, 4.0, 10.0]:
        norm_sum = (a**p + b**p) ** (1.0 / p)
        sum_norms = a + b
        assert norm_sum < sum_norms - 1e-6


# ---------------------------------------------------------------------------
# NT-06: Monomial (Row-Sparse) Rigidity of L1-Descent-Compatible Maps
# Reference: L1-QM020-THM3-ROW-SPARSITY
# ---------------------------------------------------------------------------

def test_nt06_l1_descent_monomial_row_sparsity_rigidity() -> None:
    """NT-06: Checks that a linear map M: R^n -> R^m satisfies ||M(e_i) + M(e_j)||_1
    == ||M(e_i)||_1 + ||M(e_j)||_1 for both signs (+e_j and -e_j) iff every row of M
    has at most one nonzero entry (disjoint column supports).
    """
    def is_signed_l1_additive(m: Sequence[Sequence[Fraction]]) -> bool:
        cols = len(m[0])
        rows = len(m)
        for i in range(cols):
            for j in range(i + 1, cols):
                norm_i = sum(abs(m[r][i]) for r in range(rows))
                norm_j = sum(abs(m[r][j]) for r in range(rows))
                norm_plus = sum(abs(m[r][i] + m[r][j]) for r in range(rows))
                norm_minus = sum(abs(m[r][i] - m[r][j]) for r in range(rows))
                if norm_plus != norm_i + norm_j or norm_minus != norm_i + norm_j:
                    return False
        return True

    def is_row_monomial(m: Sequence[Sequence[Fraction]]) -> bool:
        return all(sum(1 for x in row if x != 0) <= 1 for row in m)

    # Monomial matrix passes both
    m_monomial = [
        [Fraction(3), Fraction(0)],
        [Fraction(0), Fraction(-2)],
    ]
    assert is_signed_l1_additive(m_monomial) is True
    assert is_row_monomial(m_monomial) is True

    # Hadamard-like mixing row fails signed l1 additivity
    m_mixing = [
        [Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(-1)],
    ]
    assert is_signed_l1_additive(m_mixing) is False
    assert is_row_monomial(m_mixing) is False


# ---------------------------------------------------------------------------
# NT-07: Phase-Averaged Haar Shadow Replay (w = (2, 1, 1) -> 37/16)
# Reference: L1-QM020-THM5-PHASE-AVERAGED-SHADOW
# ---------------------------------------------------------------------------

def test_nt07_phase_averaged_haar_shadow_exact_replay() -> None:
    """NT-07: Replays the exact discrete Z_2^3 / U(1)^3 phase-average identity:
    E_theta |<u, psi(theta)>|^2 = sum_gamma |u_gamma|^2 * w_gamma, where cross terms
    vanish identically, and verifies the canonical DAG benchmark w = (2, 1, 1)
    with u = (1, 1/2, 1/4) -> 2*(1) + 1*(1/4) + 1*(1/16) = 37/16.
    """
    w = (Fraction(2), Fraction(1), Fraction(1))
    # Amplitude magnitudes r_gamma = sqrt(w_gamma) represented via squares
    # For u = (1, 1/2, 1/4), diagonal shadow is sum_g u_g^2 * w_g:
    u = (Fraction(1), Fraction(1, 2), Fraction(1, 4))
    diagonal_shadow = sum((u_g * u_g) * w_g for u_g, w_g in zip(u, w))
    assert diagonal_shadow == Fraction(37, 16)

    # Verify exact cancellation of off-diagonal cross terms over Z_2^3 signs s in {-1, +1}^3
    # E_s [ (sum_g s_g c_g)^2 ] = sum_g c_g^2
    c = (Fraction(3, 4), Fraction(1, 2), Fraction(1, 4))
    sign_tuples = list(itertools.product([-1, 1], repeat=3))
    avg_sq = sum(
        sum(Fraction(s_g) * c_g for s_g, c_g in zip(s, c)) ** 2 for s in sign_tuples
    ) / Fraction(len(sign_tuples))
    assert avg_sq == sum(c_g * c_g for c_g in c)


# ---------------------------------------------------------------------------
# NT-08: Skew-Symmetric Off-Diagonal Leakage in Non-Symmetric Bilinear Forms
# Reference: L1-IMP-ORTHOGONAL-ADDITIVITY
# ---------------------------------------------------------------------------

def test_nt08_skew_symmetric_bilinear_form_leakage() -> None:
    """NT-08: Checks that the non-symmetric bilinear form G = [[1, 1], [-1, 1]]
    induces the standard Euclidean diagonal quadratic norm Q(x) = x^T G x = x_1^2 + x_2^2
    over R^2 (losing the skew part), whereas over C^2 the sesquilinear pairing
    x^* G x has non-real imaginary off-diagonal leakage 2i * Im(x_1^* x_2).
    """
    g = [[Fraction(1), Fraction(1)], [Fraction(-1), Fraction(1)]]
    # Over R^2, x^T G x = x0^2 + x0*x1 - x1*x0 + x1^2 = x0^2 + x1^2
    for x0 in [Fraction(-2), Fraction(1), Fraction(3)]:
        for x1 in [Fraction(-1), Fraction(2), Fraction(5)]:
            q_real = (
                x0 * g[0][0] * x0
                + x0 * g[0][1] * x1
                + x1 * g[1][0] * x0
                + x1 * g[1][1] * x1
            )
            assert q_real == x0 * x0 + x1 * x1

    # Over C^2, for x = (1, i), x^* G x = 1 + i - (-i)(i) + 1 = 2 + 2i (non-real!)
    x_c = (1.0 + 0.0j, 0.0 + 1.0j)
    sesqui = (
        x_c[0].conjugate() * 1.0 * x_c[0]
        + x_c[0].conjugate() * 1.0 * x_c[1]
        + x_c[1].conjugate() * (-1.0) * x_c[0]
        + x_c[1].conjugate() * 1.0 * x_c[1]
    )
    assert abs(sesqui.real - 2.0) < 1e-12
    assert abs(sesqui.imag - 2.0) < 1e-12


# ---------------------------------------------------------------------------
# NT-09: Quartic Rival Pairing |c_i|^4 vs. Born Quadratic |c_i|^2
# Reference: L1-QM122-BORN-PAIRING-NONUNIQUE, GP-IMPORT-GLEASON
# ---------------------------------------------------------------------------

def test_nt09_quartic_rival_pairing_breaks_frame_additivity() -> None:
    """NT-09: Checks that the normalized quartic rule p_4(e_i | psi) = |c_i|^4 / sum |c_j|^4
    satisfies non-negativity, normalization sum_i p_4 = 1, and U(1) phase invariance,
    yet depends on the orthogonal basis choice in a 2D subspace (violating Gleason
    frame additivity), whereas p_2(e_i | psi) = |c_i|^2 is basis-independent.
    """
    # Embed a 2D subspace span(e_1, e_2) inside R^3 with state psi = (3/5, 4/5, 0)
    # Rotate (e_1, e_2) by 45 degrees in the (1,2)-plane: f_1 = (e_1+e_2)/sqrt(2), f_2 = (e_1-e_2)/sqrt(2)
    c1, c2, c3 = Fraction(3, 5), Fraction(4, 5), Fraction(0)
    # In basis {e_1, e_2, e_3}:
    q2_e = c1**2 + c2**2 + c3**2
    q4_e = c1**4 + c2**4 + c3**4
    assert q2_e == Fraction(1)
    assert q4_e == Fraction(81 + 256, 625) == Fraction(337, 625)

    # In rotated basis {f_1, f_2, e_3}, <f_1, psi>^2 = (c1+c2)^2 / 2, <f_2, psi>^2 = (c1-c2)^2 / 2
    f1_sq = (c1 + c2) ** 2 / Fraction(2)  # 49/50
    f2_sq = (c1 - c2) ** 2 / Fraction(2)  # 1/50
    q2_f = f1_sq + f2_sq + c3**2
    q4_f = f1_sq**2 + f2_sq**2 + c3**4
    # Quadratic sum is invariant under orthogonal basis rotation in the subspace
    assert q2_f == q2_e == Fraction(1)
    # Quartic sum changes from 337/625 (= 1348/2500) to (2401 + 1)/2500 = 2402/2500
    assert q4_f == Fraction(2402, 2500) != q4_e

    # Boundary from cm07: over Q(sqrt(2)), 2-sector Hadamard conservation alone does
    # NOT select the standard Born rule without fixing the real embedding, because the
    # Galois-conjugate quadratic rule g_sigma(c) = sigma(c)^2 also satisfies Hadamard
    # conservation and normalization while diverging on c = (-(3+8*sqrt(2))/17, (12-2*sqrt(2))/17).
    from pathlib import Path
    from cm07_galois_conjugate_qsqrt2_readout import build_galois_conjugate_witness
    cm07 = build_galois_conjugate_witness()
    born_sum = cm07.born_weights[0] + cm07.born_weights[1]
    conj_sum = cm07.conjugate_weights[0] + cm07.conjugate_weights[1]
    had_born_sum = cm07.hadamard_born_weights[0] + cm07.hadamard_born_weights[1]
    had_conj_sum = cm07.hadamard_conjugate_weights[0] + cm07.hadamard_conjugate_weights[1]
    assert born_sum.a == Fraction(1) and born_sum.b == Fraction(0)
    assert conj_sum.a == Fraction(1) and conj_sum.b == Fraction(0)
    assert had_born_sum == born_sum
    assert had_conj_sum == conj_sum
    assert cm07.born_weights != cm07.conjugate_weights

    lean_src = (
        Path(__file__).resolve().parents[3] / "lean4" / "CHSHNormAdmission.lean"
    ).read_text(encoding="utf-8")
    assert "theorem quartic_rival_breaks_hadamard_conservation" in lean_src
    assert "theorem qsqrt2_galois_conjugate_hadamard_conservation" in lean_src
    assert "theorem qsqrt2_galois_conjugate_state_divergence" in lean_src


# ---------------------------------------------------------------------------
# NT-10: Sign Carrier {+1, -1} vs. U(1) Circle Selector & Exponent-2 Exclusion
# Reference: L1-QM122-CIRCLE-SELECTOR-BOUNDARY, GP-IMPORT-CIRCLE-U1
# ---------------------------------------------------------------------------

def test_nt10_sign_carrier_vs_u1_circle_exponent_two_exclusion() -> None:
    """NT-10: Checks that the finite sign group {+1, -1} and Klein 4-group {+1, -1}^2
    satisfy g^2 = 1 for all elements (exponent <= 2), whereas any group containing
    a 4-cycle factor (order 4 element j with j^2 = -1) violates exponent <= 2.
    """
    klein_4 = list(itertools.product([-1, 1], repeat=2))
    for g in klein_4:
        g_sq = (g[0] * g[0], g[1] * g[1])
        assert g_sq == (1, 1)

    # Cyclic group Z_4 generated by i in C: i^2 = -1 != 1
    z4 = [1, 1j, -1, -1j]
    has_order_4 = any((g * g != 1) and (g**4 == 1) for g in z4)
    assert has_order_4 is True


# ---------------------------------------------------------------------------
# NT-11: Finite Field F_7[i] Circle Group Order p+1 = 8 vs. Q(i) Torsion mu_4
# Reference: L1-U1-SELECTOR-OTHER-SEGMENT
# ---------------------------------------------------------------------------

def test_nt11_finite_field_f7_circle_group_vs_gaussian_rational_circle() -> None:
    """NT-11: Checks two exact algebraic alternatives to the continuous U(1) circle:
    (a) Over F_7 (where -1 is a quadratic non-residue mod 7), the norm-1 circle
        {a + b*i in F_7[i] : a^2 + b^2 = 1 mod 7} is a cyclic group of order 7+1 = 8
        generated by g = (2, 2).
    (b) Over Q(i), the finite-order torsion subgroup of the unit circle is mu_4
        (order 4), while (3/5, 4/5) has norm 1 and infinite multiplicative order.
    """
    p = 7
    f7_circle = [
        (a, b)
        for a in range(p)
        for b in range(p)
        if (a * a + b * b) % p == 1
    ]
    assert len(f7_circle) == p + 1 == 8

    def mul_f7i(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        return ((x[0] * y[0] - x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)

    g = (2, 2)
    assert g in f7_circle
    powers = []
    cur = (1, 0)
    for _ in range(8):
        powers.append(cur)
        cur = mul_f7i(cur, g)
    assert cur == (1, 0)
    assert set(powers) == set(f7_circle)

    # Over Q(i), z = 3/5 + 4/5 i has z * conj(z) = 1, and z^k != 1 for k = 1..8
    def mul_qi(
        x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]
    ) -> tuple[Fraction, Fraction]:
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])

    z = (Fraction(3, 5), Fraction(4, 5))
    assert z[0] ** 2 + z[1] ** 2 == Fraction(1)
    zk = z
    for _ in range(1, 9):
        assert zk != (Fraction(1), Fraction(0))
        zk = mul_qi(zk, z)


# ---------------------------------------------------------------------------
# NT-12: Realification Functor R(P + iQ) and Complex Structure Commutator [M, J] = 0
# Reference: L1-WDP-REALIFICATION-J
# ---------------------------------------------------------------------------

def test_nt12_realification_functor_and_complex_structure_commutator() -> None:
    """NT-12: Checks that a 2n x 2n real block matrix M = [[A, B], [C, D]] commutes
    with the canonical skew-symmetric complex structure J = [[0, -I], [I, 0]]
    (satisfying J^2 = -I and J^T = -J) iff D == A and B == -C.
    """
    j_mat = [
        [Fraction(0), Fraction(-1)],
        [Fraction(1), Fraction(0)],
    ]
    j_sq = mat_mul_frac(j_mat, j_mat)
    neg_id = [
        [Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(-1)],
    ]
    assert mat_eq_frac(j_sq, neg_id)

    # Test all 2x2 matrices M = [[a, b], [c, d]] over {-1, 0, 1}
    vals = [Fraction(-1), Fraction(0), Fraction(1)]
    for a, b, c, d in itertools.product(vals, repeat=4):
        m = [[a, b], [c, d]]
        mj = mat_mul_frac(m, j_mat)
        jm = mat_mul_frac(j_mat, m)
        commutes = mat_eq_frac(mj, jm)
        is_complex_linear = (d == a) and (b == -c)
        assert commutes == is_complex_linear


# ---------------------------------------------------------------------------
# NT-13: Finite Wigner Similarity Scale-3 Countermodel (F^T F = 3 I)
# Reference: L1-IMP-LINEAR-ISOMETRIC-DYNAMICS
# ---------------------------------------------------------------------------

def test_nt13_finite_wigner_similarity_scale3_countermodel() -> None:
    """NT-13: Checks the canonical DAG countermodel where a ray-preserving linear
    map F on a 3D or 4D space satisfies F^T F = 3 I (preserving orthogonal rays),
    yet cannot be rescaled to a unit-det/unit-norm isometry over Q (or F_3 where 3 = 0)
    because 3 is not a sum of two rational squares x^2 + y^2 = 3 (by 3-adic valuation).
    """
    # Over R^4, the matrix F with rows from quaternion-like orthogonal design of norm^2 = 3:
    f_mat = [
        [Fraction(0), Fraction(1), Fraction(1), Fraction(1)],
        [Fraction(-1), Fraction(0), Fraction(-1), Fraction(1)],
        [Fraction(-1), Fraction(1), Fraction(0), Fraction(-1)],
        [Fraction(-1), Fraction(-1), Fraction(1), Fraction(0)],
    ]
    ft_f = mat_mul_frac(mat_transpose_frac(f_mat), f_mat)
    three_i4 = [
        [Fraction(3 if i == j else 0) for j in range(4)] for i in range(4)
    ]
    assert mat_eq_frac(ft_f, three_i4)

    # Over F_3 (mod 3), F^T F == 0 mod 3 (totally isotropic collapse!)
    ft_f_mod3 = [[int(x) % 3 for x in row] for row in ft_f]
    assert all(x == 0 for row in ft_f_mod3 for x in row)

    # Over Q(i), check that no rational a/c, b/c with c in {1..15} satisfies a^2 + b^2 = 3*c^2
    for c in range(1, 16):
        target = 3 * c * c
        for a in range(target + 1):
            b_sq = target - a * a
            if b_sq < 0:
                break
            b = math.isqrt(b_sq)
            assert b * b != b_sq


# ---------------------------------------------------------------------------
# NT-14: Subspace-Lattice Automorphism Distorting Born Transition Probabilities
# Reference: L1-IMP-TRANSITION-PROBABILITY-LAW
# ---------------------------------------------------------------------------

def test_nt14_subspace_lattice_automorphism_distorts_transition_probabilities() -> None:
    """NT-14: Replays the canonical DAG countermodel: non-isometric invertible
    diagonal maps A_3 = diag(1, 3) and A_2 = diag(1, 2) induce bijections on the
    projective lattice of 1D subspaces and preserve standard coordinate axes
    e_1 = (1, 0), e_2 = (0, 1), but distort the Born transition probability with e_1:
    - Under A_3 = diag(1, 3), u = (1, 1) has overlap with e_1 changed from 1/2 to 1/10,
      and v = (3, 1) has overlap with e_1 changed from 9/10 to 1/2.
    - Under A_2 = diag(1, 2), u = (1, 1) has overlap with e_1 changed from 1/2 to 1/5.
    """
    def born_overlap_sq(u: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]) -> Fraction:
        dot = u[0] * v[0] + u[1] * v[1]
        nu = u[0] ** 2 + u[1] ** 2
        nv = v[0] ** 2 + v[1] ** 2
        return (dot * dot) / (nu * nv)

    e1 = (Fraction(1), Fraction(0))
    u = (Fraction(1), Fraction(1))
    v = (Fraction(3), Fraction(1))
    # Under standard inner product:
    assert born_overlap_sq(e1, u) == Fraction(1, 2)
    assert born_overlap_sq(e1, v) == Fraction(9, 10)
    # Apply lattice automorphism A_3(x, y) = (x, 3y) and A_2(x, y) = (x, 2y):
    a3_e1 = (e1[0], Fraction(3) * e1[1])
    a3_u = (u[0], Fraction(3) * u[1])
    a3_v = (v[0], Fraction(3) * v[1])
    a2_u = (u[0], Fraction(2) * u[1])
    assert born_overlap_sq(a3_e1, a3_u) == Fraction(1, 10) != Fraction(1, 2)
    assert born_overlap_sq(a3_e1, a3_v) == Fraction(1, 2) != Fraction(9, 10)
    assert born_overlap_sq(e1, a2_u) == Fraction(1, 5) != Fraction(1, 2)


# ---------------------------------------------------------------------------
# NT-15: Hadamard Two-Sector Phase-Blind Fiber Interference
# Reference: L1-QM122-PHASE-BLIND-FIBER-INTERFERENCE
# ---------------------------------------------------------------------------

def test_nt15_hadamard_two_sector_phase_blind_fiber_interference() -> None:
    """NT-15: Checks that two states psi_+ = (1, 1)/sqrt(2) and psi_- = (1, -1)/sqrt(2)
    have identical single-sector moduli (|c_0|^2 = |c_1|^2 = 1/2), so any phase-blind
    map that factors only through (|c_0|, |c_1|) assigns identical readout to psi_+
    and psi_-, whereas a Hadamard readout H separates them to (1, 0) and (0, 1).
    """
    psi_plus = (Fraction(1), Fraction(1))
    psi_minus = (Fraction(1), Fraction(-1))
    # Magnitude profile (|c_0|^2, |c_1|^2) is identical
    mod_plus = (psi_plus[0] ** 2, psi_plus[1] ** 2)
    mod_minus = (psi_minus[0] ** 2, psi_minus[1] ** 2)
    assert mod_plus == mod_minus == (Fraction(1), Fraction(1))

    # Hadamard action H(c_0, c_1) = (c_0 + c_1, c_0 - c_1) separates them orthogonally
    h_plus = (psi_plus[0] + psi_plus[1], psi_plus[0] - psi_plus[1])
    h_minus = (psi_minus[0] + psi_minus[1], psi_minus[0] - psi_minus[1])
    assert h_plus == (Fraction(2), Fraction(0))
    assert h_minus == (Fraction(0), Fraction(2))


# ---------------------------------------------------------------------------
# NT-16: Diagonal Markov Factorization vs. Coherent Hadamard Composition Failure
# Reference: L1-QM003-C17-COMPOSABLE-FACTORIZATION
# ---------------------------------------------------------------------------

def test_nt16_diagonal_markov_factorization_vs_coherent_composition() -> None:
    """NT-16: Checks that the squared-modulus transition matrix P(U)_{ij} = |U_{ij}|^2
    of the Hadamard gate H = [[1, 1], [1, -1]]/sqrt(2) satisfies P(H) * P(H) = [[1/2, 1/2], [1/2, 1/2]],
    which disagrees with P(H * H) = P(I) = [[1, 0], [0, 1]], demonstrating that classical
    Markov transition composition fails to represent coherent unitary composition.
    """
    # P(H) has entries (1/sqrt(2))^2 = 1/2 everywhere
    p_h = [
        [Fraction(1, 2), Fraction(1, 2)],
        [Fraction(1, 2), Fraction(1, 2)],
    ]
    p_h_sq = mat_mul_frac(p_h, p_h)
    p_identity = [
        [Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(1)],
    ]
    assert mat_eq_frac(p_h_sq, p_h) is True
    assert mat_eq_frac(p_h_sq, p_identity) is False


# ---------------------------------------------------------------------------
# NT-17: Partial-Transpose (PPT / Bell Witness) Separation of BP and PSD Cones
# Reference: TENSOR-ASSUMPTION-COUNTERMODELS
# ---------------------------------------------------------------------------

def test_nt17_partial_transpose_separates_block_positive_from_psd_cone() -> None:
    """NT-17: Checks that the partial transpose W = |Phi^+><Phi^+|^{T_B} of the
    maximally entangled 2-qubit state |Phi^+> = (|00> + |11>)/sqrt(2) is block-positive
    (non-negative on all product vectors <a x b | W | a x b> >= 0), yet has negative
    eigenvalue -1/2 on the singlet |Psi^-> = (|01> - |10>)/sqrt(2), separating the
    maximal tensor cone from the joint PSD quantum state cone.
    """
    # In computational basis {|00>, |01>, |10>, |11>}, W = 1/2 * [[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]]
    # (the normalized SWAP operator /2).
    # On any real product state (a0, a1) x (b0, b1):
    # <a x b | W | a x b> = 1/2 * (a0^2 b0^2 + 2 a0 a1 b0 b1 + a1^2 b1^2) = 1/2 * (a0*b0 + a1*b1)^2 >= 0.
    samples = [Fraction(-2), Fraction(-1), Fraction(0), Fraction(1), Fraction(3)]
    for a0, a1, b0, b1 in itertools.product(samples, repeat=4):
        prod_exp = Fraction(1, 2) * (
            (a0 * b0) ** 2 + 2 * a0 * a1 * b0 * b1 + (a1 * b1) ** 2
        )
        assert prod_exp == Fraction(1, 2) * (a0 * b0 + a1 * b1) ** 2 >= 0

    # On the entangled singlet psi_minus = (0, 1, -1, 0) / sqrt(2):
    # <psi_- | W | psi_-> = 1/2 * (1/2) * (0 + (-1) + (-1) + 0) = -1/2 < 0.
    singlet_exp = Fraction(1, 4) * (Fraction(0) - Fraction(1) - Fraction(1) + Fraction(0))
    assert singlet_exp == Fraction(-1, 2) < 0


# ---------------------------------------------------------------------------
# NT-19: Exceptional Octonionic Jordan Algebra h_3(O) (Dim 27) Tensor Exclusion
# ---------------------------------------------------------------------------

def test_nt19_exceptional_albert_jordan_algebra_dimension_and_tensor_obstruction() -> None:
    """NT-19: Checks the Jordan-von Neumann-Wigner dimension formula dim h_N(F_d)
    = N + d * N*(N-1)/2 for composition division algebras d in {1 (R), 2 (C), 4 (H), 8 (O)},
    confirming dim h_3(O) = 27, and verifies that for N = 3, d = 8 the bipartite
    local-tomography equation dim(A x B) = dim(A) * dim(B) fails to match any
    higher-rank octonionic Hermitian Jordan algebra (since h_N(O) fails the Jordan
    identity for N >= 4 due to octonion non-associativity).
    """
    def jordan_dim(n: int, d: int) -> int:
        return n + d * (n * (n - 1)) // 2

    assert jordan_dim(3, 1) == 6    # Real symmetric 3x3
    assert jordan_dim(3, 2) == 9    # Complex Hermitian 3x3
    assert jordan_dim(3, 4) == 15   # Quaternionic Hermitian 3x3
    assert jordan_dim(3, 8) == 27   # Exceptional Albert algebra h_3(O)

    # Check bipartite composite of two 3-level systems (N_A = 3, N_B = 3, N_AB = 9):
    # Only d = 2 satisfies jordan_dim(9, d) == jordan_dim(3, d) * jordan_dim(3, d):
    for d in [1, 2, 4, 8]:
        lhs = jordan_dim(9, d)
        rhs = jordan_dim(3, d) ** 2
        if d == 2:
            assert lhs == rhs == 81
        else:
            assert lhs != rhs


# ---------------------------------------------------------------------------
# NT-21: James Orthogonality Symmetry (Birkhoff-James Orthogonality)
# Reference: James (1947) -- in a real normed space of dimension >= 3, Birkhoff-James
# orthogonality is symmetric only when the norm comes from an inner product. In dimension 2
# some non-Euclidean planes (Radon planes) also have it, so the l1 check below is an
# example, not a characterization.
# ---------------------------------------------------------------------------

def test_nt21_birkhoff_james_orthogonality_asymmetry_in_l1() -> None:
    """NT-21: Defines Birkhoff-James orthogonality x |_B y iff ||x + t*y|| >= ||x||
    for all real t. Checks that in 2D l2, x |_B y is symmetric (equivalent to <x,y>=0),
    whereas in 2D l1, x = (1, 0) and y = (1, -1) satisfy x |_B y while y is NOT
    Birkhoff-James orthogonal to x (since ||y - x||_1 = ||(0, -1)||_1 = 1 < ||y||_1 = 2).
    """
    # In 2D l1, x = (1, 0), y = (1, -1):
    # For any t in R, ||x + t*y||_1 = |1 + t| + |-t| = |1 + t| + |t| >= |1 + t - t| = 1 = ||x||_1.
    for t in [Fraction(-2), Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(2)]:
        norm_x_ty = abs(Fraction(1) + t) + abs(-t)
        assert norm_x_ty >= Fraction(1)

    # Reverse direction: ||y + s*x||_1 at s = -1 gives ||(1-1, -1)||_1 = 1 < ||y||_1 = 2!
    norm_y = abs(Fraction(1)) + abs(Fraction(-1))
    norm_y_minus_x = abs(Fraction(1) - Fraction(1)) + abs(Fraction(-1))
    assert norm_y == Fraction(2)
    assert norm_y_minus_x == Fraction(1) < norm_y


# ---------------------------------------------------------------------------
# NT-22: Schoenberg Negative-Type Quadratic Form Embedding Obstruction
# Reference: Schoenberg (1938) -- Metric (M, d) embeds isometrically in Hilbert space
# iff sum_{i,j} c_i c_j d(x_i, x_j)^2 <= 0 for all sum_i c_i = 0.
# ---------------------------------------------------------------------------

def test_nt22_schoenberg_negative_type_embedding_obstruction_for_l1() -> None:
    """NT-22: Checks Schoenberg's quadratic form Q(c) = sum_{i,j} c_i c_j d(x_i, x_j)^2
    on the 4 vertices of the unit square {(0,0), (1,0), (1,1), (0,1)} with zero-sum
    weights c = (1, -1, 1, -1). In l2, Q_l2(c) <= 0 (specifically Q_l2(c) = 0);
    in l1, Q_l1(c) = +8 > 0, obstructing isometric embedding into any Hilbert space.
    """
    pts = [(0, 0), (1, 0), (1, 1), (0, 1)]
    c = [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)]
    assert sum(c) == Fraction(0)

    def d_l2_sq(p: tuple[int, int], q: tuple[int, int]) -> Fraction:
        return Fraction((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2)

    def d_l1_sq(p: tuple[int, int], q: tuple[int, int]) -> Fraction:
        return Fraction((abs(p[0] - q[0]) + abs(p[1] - q[1])) ** 2)

    q_l2 = sum(c[i] * c[j] * d_l2_sq(pts[i], pts[j]) for i in range(4) for j in range(4))
    q_l1 = sum(c[i] * c[j] * d_l1_sq(pts[i], pts[j]) for i in range(4) for j in range(4))
    assert q_l2 <= Fraction(0)
    assert q_l2 == Fraction(0)
    assert q_l1 == Fraction(8) > Fraction(0)


# ---------------------------------------------------------------------------
# NT-23: Navascues-Pironio-Acin (NPA) Level-1 / Tsirelson Arcsin Bound
# Reference: Landau (1988) / Masanes (2003) / NPA (2007) -- Inner product Gram
# positivity implies sum_{x,y} (-1)^{xy} arcsin(E_{xy}) <= pi -> |S_CHSH| <= 2*sqrt(2)
# ---------------------------------------------------------------------------

def test_nt23_npa_gram_arcsin_inequality_vs_pr_box() -> None:
    """NT-23: Checks the Landau-Tsirelson-NPA Gram matrix correlation bound:
    for unit vectors a_0, a_1, b_0, b_1 in a Hilbert space with E_{xy} = <a_x, b_y>,
    the angle inequality theta(a_0, b_0) <= theta(a_0, b_1) + theta(b_1, a_1) + theta(a_1, b_0)
    gives |arcsin(E_00) + arcsin(E_01) + arcsin(E_10) - arcsin(E_11)| <= pi.
    At symmetric correlator E = 1/sqrt(2), 4 * arcsin(1/sqrt(2)) = 4*(pi/4) = pi (tight!).
    For the l1 PR-box correlator E = 1, 4 * arcsin(1) = 4*(pi/2) = 2*pi > pi (violated!).
    """
    e_tsirelson = 1.0 / math.sqrt(2.0)
    lhs_tsirelson = 4.0 * math.asin(e_tsirelson)
    assert abs(lhs_tsirelson - math.pi) < 1e-12

    e_pr_box = 1.0
    lhs_pr_box = 4.0 * math.asin(e_pr_box)
    assert abs(lhs_pr_box - 2.0 * math.pi) < 1e-12
    assert lhs_pr_box > math.pi + 3.0


# ---------------------------------------------------------------------------
# NT-25: Discrete Hodge Star Circularity on 2-Cochain Complexes
# The Dirichlet energy <d_0 f, * d_0 f> needs a supplied positive-definite edge metric.
# ---------------------------------------------------------------------------

def test_nt25_discrete_hodge_star_circularity_requires_supplied_metric() -> None:
    """NT-25: Checks that on a 1-cochain space C^1(G, R), the coboundary operator
    d_0: C^0 -> C^1 is purely combinatorial (incidence matrix with entries in {-1, 0, +1}),
    whereas the discrete Hodge Laplacian L_0 = d_0^T * M_star * d_0 and Dirichlet
    quadratic form E(f) = (d_0 f)^T M_star (d_0 f) depend linearly on the supplied
    edge-metric matrix M_star: changing M_star from I_3 to diag(1, 2, 3) changes the
    minimizer of E(f) subject to f_0 = 0, f_2 = 1 on the 3-path 0 -> 1 -> 2.
    """
    # On 2-edge path 0 -> 1 -> 2 with boundary values f_0 = 0, f_2 = 1 and free interior f_1 = t:
    # Coboundary d_0 f = (t - 0, 1 - t) = (t, 1 - t).
    # Unweighted l1 norm ||d_0 f||_1 = |t| + |1 - t| == 1 for ALL t in [0, 1] (flat plateau, no unique interior point!).
    for t in [Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)]:
        l1_energy = abs(t) + abs(Fraction(1) - t)
        assert l1_energy == Fraction(1)

    # Under quadratic Hodge metric M_star = diag(w_1, w_2), E_w(t) = w_1 * t^2 + w_2 * (1 - t)^2
    # has unique minimizer t^* = w_2 / (w_1 + w_2), which depends directly on the supplied metric weights!
    def hodge_minimizer(w1: Fraction, w2: Fraction) -> Fraction:
        return w2 / (w1 + w2)

    def energy(w1: Fraction, w2: Fraction, t: Fraction) -> Fraction:
        return w1 * t**2 + w2 * (Fraction(1) - t) ** 2

    grid = [Fraction(k, 20) for k in range(-10, 31)]
    for w1, w2 in [(Fraction(1), Fraction(1)), (Fraction(1), Fraction(3))]:
        t_star = hodge_minimizer(w1, w2)
        # E_w(t) - E_w(t*) = (w1 + w2) (t - t*)^2, so t* is the unique minimizer.
        for t in grid:
            assert energy(w1, w2, t) - energy(w1, w2, t_star) == (w1 + w2) * (t - t_star) ** 2

    t_isotropic = hodge_minimizer(Fraction(1), Fraction(1))
    t_anisotropic = hodge_minimizer(Fraction(1), Fraction(3))
    assert t_isotropic == Fraction(1, 2)
    assert t_anisotropic == Fraction(3, 4) != t_isotropic
