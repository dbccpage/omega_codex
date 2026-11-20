"""Exact checks of inner-product characterizations beside lean4/CHSHNormAdmission.lean.

Each test evaluates one classical statement on explicit rational (or, where noted,
floating-point) witnesses, and, where a Lean theorem exists, checks that the theorem is
still present in the module. A witness check is evidence for the instance it evaluates,
not a proof of the general statement; the general statements are the Lean theorems.

- NT-26 Hölder exponent arithmetic: the conjugate of p equals p only at p = 2.
- NT-27 Spin factor: commutativity, Jordan identity, non-associativity, trace parallelogram law.
- NT-28 Hermitian Jordan dimension count: the bipartite defect factors and vanishes at d = 2.
- NT-29 CHSH Cauchy-Schwarz remainder and the Information Causality quadratic condition.
- NT-30 Birkhoff-James orthogonality in the Euclidean plane.
- NT-31 Apollonius median identity versus l1.
- NT-32 Schoenberg four-point form: Euclidean versus l1.
- NT-33 Fréchet three-vector identity.
- NT-34 Clarkson-type two-sided parallelogram inequalities on one witness pair.
- NT-35 Hanner's inequality: collapse at p = 2 and a strict l1 instance.
- NT-36 Jordan-von Neumann polarization of a quadratic form versus l1.
- NT-37 Ficken rhombus symmetry: Euclidean versus l1.
- NT-38 Isosceles versus Pythagorean orthogonality.
- NT-39 Kakutani: the zero-sum plane in R^3 has a norm-one projection in l2, none in l1.
- NT-41 Real Grothendieck ratio of the CHSH sign matrix in dimension 2.
- NT-42 Cayley-Menger determinant of the unit square, Euclidean versus l1.
- NT-43 Schur product of Gram matrices versus the l1 polarization matrix.
- NT-44 A positive state gives a positive GNS form; the SWAP witness does not.
- NT-45 Bargmann three-ray invariant: non-real for three qubit states.
- NT-46 Composition identities in dimensions 2, 4, 8 and a sedenion zero divisor.
- NT-47 Landau's identity S^2 = 4I - [A0, A1] x [B0, B1].
- NT-48 Two purifications with one marginal; classical pure states have pure marginals.
- NT-49 Hopf maps over R, C and H.
- NT-50 Schur complement of the symmetric CHSH Gram matrix.
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
from pathlib import Path
from typing import Sequence


ROOT_DIR = Path(__file__).resolve().parents[3]
LEAN_FILE = ROOT_DIR / "lean4" / "CHSHNormAdmission.lean"

Vec2 = tuple[Fraction, Fraction]


def v_add(u: Vec2, v: Vec2) -> Vec2:
    return (u[0] + v[0], u[1] + v[1])


def v_sub(u: Vec2, v: Vec2) -> Vec2:
    return (u[0] - v[0], u[1] - v[1])


def norm_l2_sq(u: Vec2) -> Fraction:
    return u[0] ** 2 + u[1] ** 2


def norm_l1_sq(u: Vec2) -> Fraction:
    return (abs(u[0]) + abs(u[1])) ** 2


# ---------------------------------------------------------------------------
# NT-26: Holder Conjugate Self-Duality (p = q = 2)
# Lean 4 Anchor: holder_self_dual_iff_p_eq_two
# ---------------------------------------------------------------------------

def test_nt26_ipd01_holder_conjugate_self_duality_selects_p2() -> None:
    """NT-26: Checks that within the symmetric l_p family, the Holder
    conjugate exponent q = p/(p-1) satisfies 1/p + 1/q == 1 for all p > 1, and that
    the self-duality defect delta(p) = p - q = p*(p - 2)/(p - 1) vanishes at p = 2,
    while qualifying that the simplicial positive orthant R_{>=0}^n (classical l1
    probability simplex) is also self-dual under the standard pairing.
    Also checks presence of Lean 4 theorems holder_self_dual_iff_p_eq_two and
    positive_orthant_self_dual.
    """
    exponents = [
        Fraction(6, 5),
        Fraction(3, 2),
        Fraction(2, 1),
        Fraction(5, 2),
        Fraction(3, 1),
        Fraction(4, 1),
    ]
    for p in exponents:
        q = p / (p - Fraction(1))
        assert Fraction(1) / p + Fraction(1) / q == Fraction(1)
        defect = p - q
        assert defect == p * (p - Fraction(2)) / (p - Fraction(1))
        if p == Fraction(2):
            assert defect == Fraction(0)
        else:
            assert defect != Fraction(0)

    # Verify positive orthant R_{>=0}^2 self-duality on test rays:
    # y in (R_{>=0}^2)^* <=> y . e_0 >= 0 and y . e_1 >= 0 <=> y_0 >= 0 and y_1 >= 0.
    basis_rays = [(Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))]
    for y0 in [Fraction(-1), Fraction(0), Fraction(2)]:
        for y1 in [Fraction(-2), Fraction(0), Fraction(3)]:
            in_dual = all(y0 * x0 + y1 * x1 >= Fraction(0) for x0, x1 in basis_rays)
            in_orthant = (y0 >= Fraction(0)) and (y1 >= Fraction(0))
            assert in_dual == in_orthant

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem holder_self_dual_iff_p_eq_two" in lean_src
    assert "theorem positive_orthant_self_dual" in lean_src


# ---------------------------------------------------------------------------
# NT-27: Spin-Factor Formally Real Jordan Algebra J_3
# Lean 4 Anchors: spinFactor_comm, spinFactor_jordan_identity, spinFactor_trace_parallelogram
# ---------------------------------------------------------------------------

def test_nt27_ipd02_spin_factor_jordan_algebra_and_trace_parallelogram() -> None:
    """NT-27: On the 3D spin-factor Jordan algebra J_3 = Q x Q^2 with
    product (a0, a1, a2) o (b0, b1, b2) = (a0*b0 + a1*b1 + a2*b2, a0*b1 + b0*a1, a0*b2 + b0*a2),
    checks commutativity, power-associative Jordan identity (a^2 o b) o a == a^2 o (b o a),
    explicit failure of full associativity (a o b) o c != a o (b o c), and exact
    Parallelogram Law satisfaction for the canonical trace norm squared tau(a o a).
    """
    Vec3 = tuple[Fraction, Fraction, Fraction]

    def jprod(a: Vec3, b: Vec3) -> Vec3:
        return (
            a[0] * b[0] + a[1] * b[1] + a[2] * b[2],
            a[0] * b[1] + b[0] * a[1],
            a[0] * b[2] + b[0] * a[2],
        )

    def trace_norm_sq(a: Vec3) -> Fraction:
        return Fraction(2) * jprod(a, a)[0]

    a = (Fraction(3, 2), Fraction(-2, 3), Fraction(5, 4))
    b = (Fraction(-1, 2), Fraction(4, 3), Fraction(1, 2))
    a_sq = jprod(a, a)
    assert jprod(a, b) == jprod(b, a)
    assert jprod(a_sq, jprod(b, a)) == jprod(jprod(a_sq, b), a)

    # Full associativity fails on basis vectors e1 = (0, 1, 0), e2 = (0, 0, 1):
    # (e1 o e1) o e2 = (1, 0, 0) o (0, 0, 1) = (0, 0, 1), whereas e1 o (e1 o e2) = e1 o 0 = 0.
    e1 = (Fraction(0), Fraction(1), Fraction(0))
    e2 = (Fraction(0), Fraction(0), Fraction(1))
    assert jprod(jprod(e1, e1), e2) == e2 != jprod(e1, jprod(e1, e2))

    # Trace norm squared satisfies the Parallelogram Law identically
    apb = (a[0] + b[0], a[1] + b[1], a[2] + b[2])
    amb = (a[0] - b[0], a[1] - b[1], a[2] - b[2])
    assert trace_norm_sq(apb) + trace_norm_sq(amb) == Fraction(2) * (
        trace_norm_sq(a) + trace_norm_sq(b)
    )

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem spinFactor_jordan_identity" in lean_src
    assert "theorem spinFactor_trace_parallelogram" in lean_src


# ---------------------------------------------------------------------------
# NT-28: Bipartite Local Tomography Polynomial Factorization
# Lean 4 Anchors: jordanHermitianDim_bipartite_defect, localTomography_iff_d_eq_two
# ---------------------------------------------------------------------------

def test_nt28_ipd03_bipartite_local_tomography_polynomial_factorization() -> None:
    """NT-28: Checks the exact polynomial factorization for the bipartite
    tomographic defect of rank-N Hermitian Jordan algebras h_N(F_d):
    dim(NA*NB, d) - dim(NA, d)*dim(NB, d) == (1/4)*NA*NB*(NA - 1)*(NB - 1)*d*(2 - d),
    confirming that for NA > 1, NB > 1, d > 0, the defect vanishes uniquely at d = 2.
    """
    def jdim(n: Fraction, d: Fraction) -> Fraction:
        return n + d * n * (n - Fraction(1)) / Fraction(2)

    for na_int in [2, 3, 4, 5]:
        for nb_int in [2, 3, 4, 5]:
            na, nb = Fraction(na_int), Fraction(nb_int)
            for d_int in [1, 2, 4, 8]:
                d = Fraction(d_int)
                defect = jdim(na * nb, d) - jdim(na, d) * jdim(nb, d)
                factored = (
                    Fraction(1, 4)
                    * na
                    * nb
                    * (na - Fraction(1))
                    * (nb - Fraction(1))
                    * d
                    * (Fraction(2) - d)
                )
                assert defect == factored
                if d_int == 2:
                    assert defect == Fraction(0)
                elif d_int == 1:
                    assert defect > Fraction(0)  # Holistic excess in real QM
                else:
                    assert defect < Fraction(0)  # Tomographic deficiency in H and O

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem jordanHermitianDim_bipartite_defect" in lean_src
    assert "theorem localTomography_iff_d_eq_two" in lean_src


# ---------------------------------------------------------------------------
# NT-29: CHSH Cauchy-Schwarz Remainder & Information Causality Quadratic Condition
# Lean 4 Anchors: chsh_sq_le_four_mul_sum_sq, chsh_sq_le_eight_of_informationCausality,
#                 chsh_le_two_sqrt_two_of_informationCausality,
#                 rac_quadratic_bound_of_parallelogram, informationCausality_of_parallelogram
# ---------------------------------------------------------------------------

def test_nt29_ipd04_information_causality_sos_and_rac_parallelogram_bound() -> None:
    """NT-29: Checks the six-square remainder
    4*(e00^2 + e01^2 + e10^2 + e11^2) - (e00 + e01 + e10 - e11)^2
      = (e00-e01)^2 + (e00-e10)^2 + (e00+e11)^2 + (e01-e10)^2 + (e01+e11)^2 + (e10+e11)^2,
    and the Information Causality quadratic condition E_I^2 + E_II^2 <= 1 with
    E_I = (e00 + e10)/2 and E_II = (e01 - e11)/2 (Pawlowski et al. 2009):
    the local box (1, 1, 1, 1) meets it with equality although its sum of squares is 4,
    the Tsirelson box meets it with equality, the PR box violates it, and an l2 norm/dual
    witness meets it while the l1 PR witness gives 2 > 1.
    """
    samples = [
        (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2)),
        (Fraction(3, 5), Fraction(4, 5), Fraction(0), Fraction(-3, 5)),
        (Fraction(7, 10), Fraction(7, 10), Fraction(7, 10), Fraction(-7, 10)),
    ]
    for e00, e01, e10, e11 in samples:
        lhs = Fraction(4) * (e00**2 + e01**2 + e10**2 + e11**2) - (
            e00 + e01 + e10 - e11
        ) ** 2
        rhs = (
            (e00 - e01) ** 2
            + (e00 - e10) ** 2
            + (e00 + e11) ** 2
            + (e01 - e10) ** 2
            + (e01 + e11) ** 2
            + (e10 + e11) ** 2
        )
        assert lhs == rhs >= Fraction(0)

    def ic_quadratic(e00: Fraction, e01: Fraction, e10: Fraction, e11: Fraction) -> Fraction:
        return ((e00 + e10) / 2) ** 2 + ((e01 - e11) / 2) ** 2

    one = Fraction(1)
    # The local deterministic box satisfies Information Causality; its sum of squares is 4 > 2,
    # so a sum-of-squares bound <= 2 cannot be a consequence of Information Causality.
    assert ic_quadratic(one, one, one, one) == one
    assert one + one + one + one == Fraction(4) > Fraction(2)
    # PR box: E_I = E_II = 1.
    assert ic_quadratic(one, one, one, -one) == Fraction(2) > one
    # Tsirelson box E = (1, 1, 1, -1)/sqrt(2): E_I = E_II = 1/sqrt(2), so E_I^2 + E_II^2 = 1/2 + 1/2.
    e_i_sq = e_ii_sq = Fraction(1, 2)
    assert e_i_sq + e_ii_sq == one
    # Whenever the condition holds, CHSH^2 = 8(E_I^2 + E_II^2) - 4(E_I - E_II)^2 <= 8.
    for e00, e01, e10, e11 in samples + [(one, one, one, one), (one, one, one, -one)]:
        e_i, e_ii = (e00 + e10) / 2, (e01 - e11) / 2
        chsh_sq = (e00 + e01 + e10 - e11) ** 2
        assert chsh_sq == 8 * (e_i**2 + e_ii**2) - 4 * (e_i - e_ii) ** 2
        if ic_quadratic(e00, e01, e10, e11) <= one:
            assert chsh_sq <= Fraction(8)

    # 2-bit RAC guessing bias bound on u=(1,0), v=(0,1):
    # In l2, contractive effects f=(3/5, 4/5), g=(4/5, -3/5) give ((f(u)+f(v))/2)^2 + ((g(u)-g(v))/2)^2 = 49/50 <= 1.
    u, v = (Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))
    f_l2, g_l2 = (Fraction(3, 5), Fraction(4, 5)), (Fraction(4, 5), Fraction(-3, 5))
    rac_l2 = (
        ((f_l2[0] * (u[0] + v[0]) + f_l2[1] * (u[1] + v[1])) / Fraction(2)) ** 2
        + ((g_l2[0] * (u[0] - v[0]) + g_l2[1] * (u[1] - v[1])) / Fraction(2)) ** 2
    )
    assert rac_l2 == Fraction(49, 50) <= Fraction(1)

    # In l1, contractive effects f=(1, 1), g=(1, -1) violate the quadratic RAC bound (2 > 1):
    f_l1, g_l1 = (Fraction(1), Fraction(1)), (Fraction(1), Fraction(-1))
    rac_l1 = (
        ((f_l1[0] * (u[0] + v[0]) + f_l1[1] * (u[1] + v[1])) / Fraction(2)) ** 2
        + ((g_l1[0] * (u[0] - v[0]) + g_l1[1] * (u[1] - v[1])) / Fraction(2)) ** 2
    )
    assert rac_l1 == Fraction(2) > Fraction(1)

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem chsh_sq_le_four_mul_sum_sq" in lean_src
    assert "theorem chsh_sq_le_eight_of_informationCausality" in lean_src
    assert "theorem chsh_le_two_sqrt_two_of_informationCausality" in lean_src
    assert "theorem rac_quadratic_bound_of_parallelogram" in lean_src
    assert "theorem informationCausality_of_parallelogram" in lean_src
    assert "theorem local_box_informationCausality" in lean_src
    assert "theorem pr_box_violates_informationCausality" in lean_src
    assert "def InformationCausalityQuadratic" in lean_src


# ---------------------------------------------------------------------------
# NT-30: Birkhoff-James Orthogonality Symmetry
# Lean 4 Anchors: birkhoff_james_iff_inner_eq_zero_of_parallelogram,
#                 birkhoff_james_symm_of_parallelogram,
#                 l2_birkhoff_james_iff_inner_eq_zero, l2_birkhoff_james_symmetry
# ---------------------------------------------------------------------------

def test_nt30_ipd05_l2_birkhoff_james_equivalence_and_symmetry() -> None:
    """NT-30: Checks that in Plane 2 (and any space obeying the Parallelogram Law),
    for non-zero v, min_t ||u + t*v||_2^2 is attained at t^* = -<u, v> / ||v||_2^2 with
    minimum value ||u||_2^2 - <u, v>^2 / ||v||_2^2, so ||u + t*v||_2 >= ||u||_2 for all t
    iff <u, v> == 0 (which is symmetric in u, v).
    """
    pairs = [
        ((Fraction(3), Fraction(4)), (Fraction(-4), Fraction(3))),   # Orthogonal
        ((Fraction(1), Fraction(2)), (Fraction(3), Fraction(1))),    # Non-orthogonal
        ((Fraction(5), Fraction(-2)), (Fraction(2), Fraction(5))),   # Orthogonal
    ]
    for u, v in pairs:
        dot_uv = u[0] * v[0] + u[1] * v[1]
        norm_u_sq = u[0] ** 2 + u[1] ** 2
        norm_v_sq = v[0] ** 2 + v[1] ** 2
        t_star = -dot_uv / norm_v_sq
        min_norm_sq = (u[0] + t_star * v[0]) ** 2 + (u[1] + t_star * v[1]) ** 2
        assert min_norm_sq == norm_u_sq - (dot_uv**2) / norm_v_sq
        if dot_uv == Fraction(0):
            assert min_norm_sq == norm_u_sq
        else:
            assert min_norm_sq < norm_u_sq

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem birkhoff_james_iff_inner_eq_zero_of_parallelogram" in lean_src
    assert "theorem birkhoff_james_symm_of_parallelogram" in lean_src
    assert "theorem l2_birkhoff_james_iff_inner_eq_zero" in lean_src
    assert "theorem l2_birkhoff_james_symmetry" in lean_src


# ---------------------------------------------------------------------------
# NT-31: Apollonius Median Identity Equivalence to Parallelogram Law
# Lean 4 Anchors: apollonius_iff_parallelogram, l1_fails_apollonius
# ---------------------------------------------------------------------------

def test_nt31_ipd06_apollonius_median_identity_vs_l1_obstruction() -> None:
    """NT-31: Checks the Apollonius median identity:
    2*(||x - z||^2 + ||y - z||^2) == ||x - y||^2 + ||(x - z) + (y - z)||^2
    in l2 and verifies its failure in l1 at x = (1, 0), y = (0, 1), z = (0, 0).
    """
    x, y, z = (Fraction(3), Fraction(-1)), (Fraction(1), Fraction(5)), (Fraction(-2), Fraction(2))

    def l2_sq(p: tuple[Fraction, Fraction], q: tuple[Fraction, Fraction]) -> Fraction:
        return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2

    def l1_sq(p: tuple[Fraction, Fraction], q: tuple[Fraction, Fraction]) -> Fraction:
        return (abs(p[0] - q[0]) + abs(p[1] - q[1])) ** 2

    mid_sum = (x[0] + y[0] - 2 * z[0], x[1] + y[1] - 2 * z[1])
    lhs_l2 = Fraction(2) * (l2_sq(x, z) + l2_sq(y, z))
    rhs_l2 = l2_sq(x, y) + l2_sq(mid_sum, (Fraction(0), Fraction(0)))
    assert lhs_l2 == rhs_l2

    # In l1 at x1 = (1, 0), y1 = (0, 1), z1 = (0, 0):
    x1, y1, z1 = (Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)), (Fraction(0), Fraction(0))
    mid_sum_1 = (x1[0] + y1[0] - 2 * z1[0], x1[1] + y1[1] - 2 * z1[1])
    lhs_l1 = Fraction(2) * (l1_sq(x1, z1) + l1_sq(y1, z1))
    rhs_l1 = l1_sq(x1, y1) + l1_sq(mid_sum_1, (Fraction(0), Fraction(0)))
    assert lhs_l1 == Fraction(4) != rhs_l1 == Fraction(8)

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem apollonius_iff_parallelogram" in lean_src
    assert "theorem l1_fails_apollonius" in lean_src


# ---------------------------------------------------------------------------
# NT-32: Schoenberg 4-Point Negative-Type Form in Lean 4
# Lean 4 Anchors: l2_schoenberg_four_point_negative_type, l1_fails_schoenberg_four_point_negative_type
# ---------------------------------------------------------------------------

def test_nt32_ipd07_schoenberg_four_point_negative_type_lean_verification() -> None:
    """NT-32: Checks the exact algebraic factorization of Schoenberg's
    4-point quadratic form for zero-sum weights c0 + c1 + c2 + c3 = 0:
    sum_{i,j=0}^3 c_i c_j ||x_i - x_j||_2^2 == -2 * ||sum_{i=0}^2 c_i (x_i - x_3)||_2^2 <= 0,
    verifies its positive violation (+8 > 0) on the l1 unit square, and checks Lean 4 anchors.
    """
    pts = [
        (Fraction(1), Fraction(2)),
        (Fraction(-3), Fraction(1)),
        (Fraction(2), Fraction(-2)),
        (Fraction(0), Fraction(4)),
    ]
    c = [Fraction(2), Fraction(-5), Fraction(1), Fraction(2)]
    assert sum(c) == Fraction(0)

    def d2_sq(p: tuple[Fraction, Fraction], q: tuple[Fraction, Fraction]) -> Fraction:
        return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2

    def d1_sq(p: tuple[Fraction, Fraction], q: tuple[Fraction, Fraction]) -> Fraction:
        return (abs(p[0] - q[0]) + abs(p[1] - q[1])) ** 2

    q_form = sum(c[i] * c[j] * d2_sq(pts[i], pts[j]) for i in range(4) for j in range(4))
    vec_x = sum(c[i] * (pts[i][0] - pts[3][0]) for i in range(3))
    vec_y = sum(c[i] * (pts[i][1] - pts[3][1]) for i in range(3))
    assert q_form == -Fraction(2) * (vec_x**2 + vec_y**2) <= Fraction(0)

    # On the l1 unit square {(0,0), (1,0), (1,1), (0,1)} with c = (1, -1, 1, -1):
    sq_pts = [
        (Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0)),
        (Fraction(1), Fraction(1)),
        (Fraction(0), Fraction(1)),
    ]
    c_sq = [Fraction(1), Fraction(-1), Fraction(1), Fraction(-1)]
    q_form_l1 = sum(
        c_sq[i] * c_sq[j] * d1_sq(sq_pts[i], sq_pts[j]) for i in range(4) for j in range(4)
    )
    assert q_form_l1 == Fraction(8) > Fraction(0)

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem l2_schoenberg_four_point_negative_type" in lean_src
    assert "theorem l1_fails_schoenberg_four_point_negative_type" in lean_src


# ---------------------------------------------------------------------------
# NT-33: Frechet (1935) 3-Vector Quadratic Identity
# Lean 4 Anchors: frechet_iff_parallelogram, l1_fails_frechet
# ---------------------------------------------------------------------------

def test_nt33_ipd08_frechet_three_vector_identity_equivalence() -> None:
    """NT-33: Checks Frechet's 1935 3-vector characterization:
    ||u + v + w||^2 + ||u||^2 + ||v||^2 + ||w||^2 == ||u + v||^2 + ||v + w||^2 + ||w + u||^2
    in l2 and verifies its violation in l1 on u = (1, 0), v = (0, 1), w = (0, -1).
    """
    u = (Fraction(2), Fraction(-1))
    v = (Fraction(-3), Fraction(4))
    w = (Fraction(1), Fraction(2))

    def n2_sq(x: tuple[Fraction, Fraction]) -> Fraction:
        return x[0] ** 2 + x[1] ** 2

    def n1_sq(x: tuple[Fraction, Fraction]) -> Fraction:
        return (abs(x[0]) + abs(x[1])) ** 2

    def add2(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (x[0] + y[0], x[1] + y[1])

    lhs2 = n2_sq(add2(add2(u, v), w)) + n2_sq(u) + n2_sq(v) + n2_sq(w)
    rhs2 = n2_sq(add2(u, v)) + n2_sq(add2(v, w)) + n2_sq(add2(w, u))
    assert lhs2 == rhs2

    # In l1 on u1 = (1, 0), v1 = (0, 1), w1 = (0, -1):
    u1 = (Fraction(1), Fraction(0))
    v1 = (Fraction(0), Fraction(1))
    w1 = (Fraction(0), Fraction(-1))
    lhs1 = n1_sq(add2(add2(u1, v1), w1)) + n1_sq(u1) + n1_sq(v1) + n1_sq(w1)
    rhs1 = n1_sq(add2(u1, v1)) + n1_sq(add2(v1, w1)) + n1_sq(add2(w1, u1))
    assert lhs1 == Fraction(4) != rhs1 == Fraction(8)

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem frechet_iff_parallelogram" in lean_src
    assert "theorem l1_fails_frechet" in lean_src


# ---------------------------------------------------------------------------
# NT-34: Clarkson (1936) Dual Uniform Convexity / Smoothness Inequalities
# ---------------------------------------------------------------------------

def test_nt34_ipd09_clarkson_inequalities_sandwich_selects_p2() -> None:
    """NT-34: Checks Clarkson's inequalities on basis vectors u = (1, 0),
    v = (0, 1) in l_p^2:
    For the quadratic exponent r = 2, ||u + v||_p^2 + ||u - v||_p^2 = 2 * 2^(2/p) = 2^(1 + 2/p),
    which satisfies <= 4 (2-smoothness) iff p >= 2 and >= 4 (2-convexity) iff p <= 2,
    so simultaneous 2-convexity and 2-smoothness with constant 1 forces p = 2.
    """
    u, v = (1.0, 0.0), (0.0, 1.0)
    for p in [1.2, 1.5, 2.0, 2.5, 4.0]:
        norm_upv_sq = ((abs(u[0] + v[0]) ** p + abs(u[1] + v[1]) ** p) ** (1.0 / p)) ** 2
        norm_umv_sq = ((abs(u[0] - v[0]) ** p + abs(u[1] - v[1]) ** p) ** (1.0 / p)) ** 2
        rhs_quad = 2.0 * (
            ((abs(u[0]) ** p + abs(u[1]) ** p) ** (2.0 / p))
            + ((abs(v[0]) ** p + abs(v[1]) ** p) ** (2.0 / p))
        )
        sum_sq = norm_upv_sq + norm_umv_sq
        assert abs(sum_sq - 2.0 ** (1.0 + 2.0 / p)) < 1e-12
        is_2_convex = sum_sq >= rhs_quad - 1e-12
        is_2_smooth = sum_sq <= rhs_quad + 1e-12
        if p < 2.0:
            assert is_2_convex is True and is_2_smooth is False
        elif p > 2.0:
            assert is_2_convex is False and is_2_smooth is True
        else:
            assert is_2_convex is True and is_2_smooth is True


# ---------------------------------------------------------------------------
# NT-35: Hanner (1956) Exact Lp Modulus of Convexity Inequality
# ---------------------------------------------------------------------------

def test_nt35_ipd10_hanner_inequality_collapses_to_parallelogram_at_p2() -> None:
    """NT-35: Hanner's inequality for 1 <= p <= 2 reads
    ||u + v||_p^p + ||u - v||_p^p >= (||u||_p + ||v||_p)^p + | ||u||_p - ||v||_p |^p
    (reversed for p >= 2). At p = 2 its right side (r + s)^2 + (r - s)^2 equals 2(r^2 + s^2),
    so both directions together give the parallelogram law. At p = 1 on u = (1, 0), v = (0, 1)
    the inequality is strict (4 > 2), so l1 is not at the equality case.
    """
    for r, s in [(Fraction(3, 2), Fraction(1, 2)), (Fraction(1), Fraction(1)), (Fraction(5, 3), Fraction(2, 3))]:
        hanner_rhs_p2 = (r + s) ** 2 + (r - s) ** 2
        parallelogram_rhs = Fraction(2) * (r**2 + s**2)
        assert hanner_rhs_p2 == parallelogram_rhs

    u, v = (Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))

    def n1(vec: tuple[Fraction, Fraction]) -> Fraction:
        return abs(vec[0]) + abs(vec[1])

    lhs_p1 = n1(v_add(u, v)) + n1(v_sub(u, v))
    rhs_p1 = (n1(u) + n1(v)) + abs(n1(u) - n1(v))
    assert lhs_p1 == Fraction(4) > rhs_p1 == Fraction(2)


# ---------------------------------------------------------------------------
# NT-36: Drygas / Jordan-von Neumann Quadratic Functional Equation
# ---------------------------------------------------------------------------

def test_nt36_ipd11_quadratic_functional_equation_and_rational_polarization() -> None:
    """NT-36: Checks that for any symmetric bilinear form G on Q^2, the induced
    quadratic functional Q(x) = x^T G x satisfies the Drygas/Jordan-von Neumann equation
    Q(x + y) + Q(x - y) == 2*Q(x) + 2*Q(y), and its polarized pairing
    B(x, y) = (Q(x + y) - Q(x - y))/4 is strictly bi-additive and Q-homogeneous:
    B(x + y, z) == B(x, z) + B(y, z) and B(q*x, z) == q*B(x, z).
    Conversely, for Q_1(x) = (|x_0| + |x_1|)^2, bi-additivity of B_1(x, y) fails.
    """
    g = [[Fraction(3), Fraction(1)], [Fraction(1), Fraction(2)]]

    def q_quad(x: tuple[Fraction, Fraction]) -> Fraction:
        return (
            x[0] * g[0][0] * x[0]
            + x[0] * g[0][1] * x[1]
            + x[1] * g[1][0] * x[0]
            + x[1] * g[1][1] * x[1]
        )

    def b_pol(x: tuple[Fraction, Fraction], y: tuple[Fraction, Fraction]) -> Fraction:
        xpy = (x[0] + y[0], x[1] + y[1])
        xmy = (x[0] - y[0], x[1] - y[1])
        return (q_quad(xpy) - q_quad(xmy)) / Fraction(4)

    x = (Fraction(2), Fraction(-1))
    y = (Fraction(-3), Fraction(2))
    z = (Fraction(1), Fraction(4))
    xpy = (x[0] + y[0], x[1] + y[1])
    xmy = (x[0] - y[0], x[1] - y[1])
    assert q_quad(xpy) + q_quad(xmy) == Fraction(2) * (q_quad(x) + q_quad(y))
    assert b_pol(xpy, z) == b_pol(x, z) + b_pol(y, z)
    for q_rat in [Fraction(-3, 2), Fraction(5, 4)]:
        qx = (q_rat * x[0], q_rat * x[1])
        assert b_pol(qx, z) == q_rat * b_pol(x, z)

    # For Q_1(x) = (|x_0| + |x_1|)^2 on u=(2,0), v=(0,1), w=(1,1):
    def q_l1(vec: tuple[Fraction, Fraction]) -> Fraction:
        return (abs(vec[0]) + abs(vec[1])) ** 2

    def b_l1(u: tuple[Fraction, Fraction], v: tuple[Fraction, Fraction]) -> Fraction:
        upv = (u[0] + v[0], u[1] + v[1])
        umv = (u[0] - v[0], u[1] - v[1])
        return (q_l1(upv) - q_l1(umv)) / Fraction(4)

    u1, v1, w1 = (Fraction(2), Fraction(0)), (Fraction(0), Fraction(1)), (Fraction(1), Fraction(1))
    u1_plus_v1 = (Fraction(2), Fraction(1))
    assert b_l1(u1_plus_v1, w1) == Fraction(6)
    assert b_l1(u1, w1) == Fraction(3)
    assert b_l1(v1, w1) == Fraction(2)
    assert b_l1(u1_plus_v1, w1) != b_l1(u1, w1) + b_l1(v1, w1)


# ---------------------------------------------------------------------------
# NT-37: Ficken (1944) / Day (1947) Rhombus Scalar Exchange Symmetry
# Lean 4 Anchors: ficken_symm_of_parallelogram, l1_fails_ficken_symm
# ---------------------------------------------------------------------------

def test_nt37_ipd12_ficken_rhombus_scalar_exchange_symmetry() -> None:
    """NT-37: By Ficken's theorem (1944), a normed space is an inner product
    space iff ||s*u + t*v|| == ||t*u + s*v|| for all unit vectors ||u|| = ||v|| = 1
    and all real scalars s, t. Checks satisfaction in l2, explicit violation in l1
    for unit vectors u = (1, 0), v = (1/2, 1/2) at (s, t) = (2, -1), and Lean 4 anchors.
    """
    u2 = (Fraction(1), Fraction(0))
    v2 = (Fraction(3, 5), Fraction(4, 5))
    assert u2[0] ** 2 + u2[1] ** 2 == Fraction(1)
    assert v2[0] ** 2 + v2[1] ** 2 == Fraction(1)
    for s, t in [(Fraction(2), Fraction(-1)), (Fraction(3, 2), Fraction(5, 3))]:
        su_tv_sq = (s * u2[0] + t * v2[0]) ** 2 + (s * u2[1] + t * v2[1]) ** 2
        tu_sv_sq = (t * u2[0] + s * v2[0]) ** 2 + (t * u2[1] + s * v2[1]) ** 2
        assert su_tv_sq == tu_sv_sq

    u1 = (Fraction(1), Fraction(0))
    v1 = (Fraction(1, 2), Fraction(1, 2))
    assert abs(u1[0]) + abs(u1[1]) == Fraction(1)
    assert abs(v1[0]) + abs(v1[1]) == Fraction(1)
    s, t = Fraction(2), Fraction(-1)
    norm_su_tv = abs(s * u1[0] + t * v1[0]) + abs(s * u1[1] + t * v1[1])
    norm_tu_sv = abs(t * u1[0] + s * v1[0]) + abs(t * u1[1] + s * v1[1])
    assert norm_su_tv == Fraction(2) != norm_tu_sv == Fraction(1)

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem ficken_symm_of_parallelogram" in lean_src
    assert "theorem l1_fails_ficken_symm" in lean_src


# ---------------------------------------------------------------------------
# NT-38: Carlsson (1962) / Roberts (1934) Isosceles vs. Pythagorean Orthogonality
# Lean 4 Anchors: isosceles_iff_pythagorean_of_parallelogram, l1_isosceles_without_pythagorean
# ---------------------------------------------------------------------------

def test_nt38_ipd13_isosceles_vs_pythagorean_orthogonality_separation() -> None:
    """NT-38: Checks that in l2, isosceles orthogonality (||u + v|| == ||u - v||)
    and Pythagorean orthogonality (||u + v||^2 == ||u||^2 + ||v||^2) are equivalent to
    <u, v> == 0, whereas in l1:
    - u = (1, 0), v = (0, 1) are isosceles-orthogonal (||u+v||_1 = ||u-v||_1 = 2)
      but fail Pythagorean orthogonality (4 != 1 + 1 = 2).
    """
    def n2_sq(vec: tuple[Fraction, Fraction]) -> Fraction:
        return vec[0] ** 2 + vec[1] ** 2

    def n1_sq(vec: tuple[Fraction, Fraction]) -> Fraction:
        return (abs(vec[0]) + abs(vec[1])) ** 2

    # In l2, test both orthogonal and non-orthogonal pairs:
    for u, v in [
        ((Fraction(3), Fraction(4)), (Fraction(-4), Fraction(3))),
        ((Fraction(2), Fraction(1)), (Fraction(1), Fraction(3))),
    ]:
        upv = (u[0] + v[0], u[1] + v[1])
        umv = (u[0] - v[0], u[1] - v[1])
        dot = u[0] * v[0] + u[1] * v[1]
        is_iso_l2 = n2_sq(upv) == n2_sq(umv)
        is_pyth_l2 = n2_sq(upv) == n2_sq(u) + n2_sq(v)
        assert is_iso_l2 == is_pyth_l2 == (dot == Fraction(0))

    # In l1, e1 = (1, 0), e2 = (0, 1):
    e1, e2 = (Fraction(1), Fraction(0)), (Fraction(0), Fraction(1))
    e1_plus_e2 = (e1[0] + e2[0], e1[1] + e2[1])
    e1_minus_e2 = (e1[0] - e2[0], e1[1] - e2[1])
    assert n1_sq(e1_plus_e2) == n1_sq(e1_minus_e2) == Fraction(4)
    assert n1_sq(e1) + n1_sq(e2) == Fraction(2) != n1_sq(e1_plus_e2)

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem isosceles_iff_pythagorean_of_parallelogram" in lean_src
    assert "theorem l1_isosceles_without_pythagorean" in lean_src


# ---------------------------------------------------------------------------
# NT-39: Kakutani (1939) / Bohnenblust (1942) Norm-1 Projection Complementability
# ---------------------------------------------------------------------------

def test_nt39_ipd14_kakutani_projection_complementability_in_dim_3() -> None:
    """NT-39: By Kakutani's theorem (1939), a normed space of dim >= 3 is an
    inner product space iff every 2D subspace is the range of a norm-1 linear projection.
    On R^3, consider the 2D zero-sum hyperplane Y = {x : x1 + x2 + x3 = 0}.
    Any linear projection P: R^3 -> Y has the form P(x) = x - (x1 + x2 + x3) * c
    where c = (c1, c2, c3) satisfies c1 + c2 + c3 = 1.
    - In l2, choosing c = (1/3, 1/3, 1/3) gives the orthogonal projection with ||P||_{2->2} = 1.
    - In l1, the operator norm is ||P||_{1->1} = max_j sum_i |delta_{ij} - c_i| >= 4/3 > 1.
    """
    c_opt = (Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    assert sum(c_opt) == Fraction(1)

    def apply_proj(
        c: tuple[Fraction, Fraction, Fraction],
        x: tuple[Fraction, Fraction, Fraction],
    ) -> tuple[Fraction, Fraction, Fraction]:
        s = x[0] + x[1] + x[2]
        return (x[0] - s * c[0], x[1] - s * c[1], x[2] - s * c[2])

    # Verify idempotence P(P(x)) == P(x), range in Y, and l2 contractivity ||P_opt(x)||_2^2 <= ||x||_2^2:
    sample_x = (Fraction(3), Fraction(-1), Fraction(4))
    px = apply_proj(c_opt, sample_x)
    assert sum(px) == Fraction(0)
    assert apply_proj(c_opt, px) == px
    assert sum(v**2 for v in px) <= sum(v**2 for v in sample_x)

    def l1_proj_op_norm(c: tuple[Fraction, Fraction, Fraction]) -> Fraction:
        col_norms = []
        for j in range(3):
            col_sum = sum(
                abs((Fraction(1) if i == j else Fraction(0)) - c[i]) for i in range(3)
            )
            col_norms.append(col_sum)
        return max(col_norms)

    assert l1_proj_op_norm(c_opt) == Fraction(4, 3) > Fraction(1)

    candidates = [
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(1, 2), Fraction(1, 2), Fraction(0)),
        (Fraction(1, 2), Fraction(1, 4), Fraction(1, 4)),
        (Fraction(2, 5), Fraction(2, 5), Fraction(1, 5)),
        (Fraction(5, 4), Fraction(-1, 8), Fraction(-1, 8)),
    ]
    for c in candidates:
        assert sum(c) == Fraction(1)
        assert apply_proj(c, apply_proj(c, sample_x)) == apply_proj(c, sample_x)
        assert l1_proj_op_norm(c) >= Fraction(4, 3)


# ---------------------------------------------------------------------------
# NT-41: Grothendieck Constant k_G(2) = sqrt(2) on the 2x2 CHSH Matrix
# ---------------------------------------------------------------------------

def test_nt41_ipd16_grothendieck_constant_kg2_on_chsh_matrix() -> None:
    """NT-41: For the 2x2 CHSH sign matrix M = [[1, 1], [1, -1]], evaluates:
    - Classical l_infty^2 -> l_1^2 norm: max_{s_i, t_j in {-1, +1}} sum M_{ij} s_i t_j = 2.
    - Hilbert-space Grothendieck norm: max_{||u_i||_2 = ||v_j||_2 = 1} sum M_{ij} <u_i, v_j> = 2*sqrt(2).
    - Exact 2D real Grothendieck ratio (Krivine 1979): k_G^R(2) = (2*sqrt(2)) / 2 = sqrt(2).
    - General Banach dual pairing ratio (l_1^2 x l_infty^2): 4 / 2 = 2 > sqrt(2).
    """
    m_chsh = ((1, 1), (1, -1))
    classical_vals = [
        sum(m_chsh[i][j] * s[i] * t[j] for i in range(2) for j in range(2))
        for s in itertools.product([-1, 1], repeat=2)
        for t in itertools.product([-1, 1], repeat=2)
    ]
    classical_max = max(classical_vals)
    assert classical_max == 2

    # Evaluate Hilbert-space bilinear form explicitly on optimal unit vectors in R^2:
    # u_0 = (1, 0), u_1 = (0, 1)
    # v_0 = (1/sqrt(2), 1/sqrt(2)), v_1 = (1/sqrt(2), -1/sqrt(2))
    inv_sqrt2 = 1.0 / math.sqrt(2.0)
    u_hilb = ((1.0, 0.0), (0.0, 1.0))
    v_hilb = ((inv_sqrt2, inv_sqrt2), (inv_sqrt2, -inv_sqrt2))
    for vec in u_hilb + v_hilb:
        assert abs(vec[0] ** 2 + vec[1] ** 2 - 1.0) < 1e-12
    hilbert_val = sum(
        m_chsh[i][j] * (u_hilb[i][0] * v_hilb[j][0] + u_hilb[i][1] * v_hilb[j][1])
        for i in range(2)
        for j in range(2)
    )
    assert abs(hilbert_val - 2.0 * math.sqrt(2.0)) < 1e-12

    # Evaluate Banach dual pairing explicitly on l1 unit vectors u_0=(1,0), u_1=(0,1)
    # and l_infty unit functionals f_0=(1,1), f_1=(1,-1):
    u_l1 = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))
    f_linf = ((Fraction(1), Fraction(1)), (Fraction(1), Fraction(-1)))
    for u in u_l1:
        assert abs(u[0]) + abs(u[1]) == Fraction(1)
    for f in f_linf:
        assert max(abs(f[0]), abs(f[1])) == Fraction(1)
    banach_val = sum(
        Fraction(m_chsh[i][j]) * (u_l1[i][0] * f_linf[j][0] + u_l1[i][1] * f_linf[j][1])
        for i in range(2)
        for j in range(2)
    )
    assert banach_val == Fraction(4)

    kg_2 = hilbert_val / classical_max
    banach_ratio = float(banach_val) / classical_max
    assert abs(kg_2 - math.sqrt(2.0)) < 1e-12
    assert abs(banach_ratio - 2.0) < 1e-12
    assert banach_ratio > kg_2


# ---------------------------------------------------------------------------
# NT-42: Cayley-Menger 4-Point Determinant Euclidean Embeddability
# ---------------------------------------------------------------------------

def test_nt42_ipd17_cayley_menger_determinant_separates_l2_from_l1_square() -> None:
    """NT-42: By Menger (1928) and Blumenthal (1953), 4 points embed
    isometrically in the Euclidean plane R^2 iff their 5x5 Cayley-Menger matrix
    CM = [[0, 1, 1, 1, 1], [1, 0, d_01^2, ...], ...] has determinant 0 (volume^2 of
    3-simplex = 0) and non-negative 3-point triangle areas.
    On the unit square {(0,0), (1,0), (1,1), (0,1)}:
    - In l2: d_adj^2 = 1, d_diag^2 = 2 -> det(CM_l2) == 0.
    - In l1: d_adj^2 = 1, d_diag^2 = 4 -> det(CM_l1) == -128 != 0 (non-Euclidean!).
    """
    def det_5x5_frac(m: Sequence[Sequence[Fraction]]) -> Fraction:
        total = Fraction(0)
        for perm in itertools.permutations(range(5)):
            inversions = sum(
                1 for i in range(5) for j in range(i + 1, 5) if perm[i] > perm[j]
            )
            sign = Fraction(-1 if inversions % 2 == 1 else 1)
            prod = Fraction(1)
            for row, col in enumerate(perm):
                prod *= m[row][col]
            total += sign * prod
        return total

    pts = [
        (Fraction(0), Fraction(0)),
        (Fraction(1), Fraction(0)),
        (Fraction(1), Fraction(1)),
        (Fraction(0), Fraction(1)),
    ]

    def build_cm_from_pts(norm_sq_fn) -> list[list[Fraction]]:
        cm = [[Fraction(0)] + [Fraction(1)] * 4]
        for i in range(4):
            row = [Fraction(1)] + [norm_sq_fn(v_sub(pts[i], pts[j])) for j in range(4)]
            cm.append(row)
        return cm

    det_l2 = det_5x5_frac(build_cm_from_pts(norm_l2_sq))
    det_l1 = det_5x5_frac(build_cm_from_pts(norm_l1_sq))
    assert det_l2 == Fraction(0)
    assert det_l1 == Fraction(-128) != Fraction(0)

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem l2_cayley_menger_four_point_zero" in lean_src
    assert "theorem l1_fails_cayley_menger_four_point" in lean_src


# ---------------------------------------------------------------------------
# NT-43: Schur Product Theorem & Gram Matrix Positivity
# Lean 4 Anchors: schur_hadamard_product_psd, l1_cosine_gram_fails_psd
# ---------------------------------------------------------------------------

def test_nt43_ipd18_schur_hadamard_product_preserves_hilbert_gram_positivity() -> None:
    """NT-43: Checks that for any Hilbert-space Gram matrix G_{ij} = <u_i, u_j>,
    both G and its entrywise square (G o G)_{ij} = <u_i x u_i, u_j x u_j> are positive
    semidefinite (det >= 0), whereas the l1 unit-ball dual overlap matrix on 3 vectors
    can violate Gram positivity.
    """
    # Three unit vectors in R^2: u0=(1,0), u1=(3/5, 4/5), u2=(-4/5, 3/5)
    vecs = [
        (Fraction(1), Fraction(0)),
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(-4, 5), Fraction(3, 5)),
    ]
    for v in vecs:
        assert norm_l2_sq(v) == Fraction(1)

    g_l2 = [
        [vecs[i][0] * vecs[j][0] + vecs[i][1] * vecs[j][1] for j in range(3)]
        for i in range(3)
    ]
    g_hadamard = [[g_l2[i][j] ** 2 for j in range(3)] for i in range(3)]

    def det_3x3(m: Sequence[Sequence[Fraction]]) -> Fraction:
        return (
            m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
        )

    assert det_3x3(g_l2) == Fraction(0)       # Rank 2 in R^2
    assert det_3x3(g_hadamard) > Fraction(0)  # Rank 3 in Sym^2(R^2)

    # Compute the l1 polarization matrix B_1(u_i, u_j) = (||u_i+u_j||_1^2 - ||u_i-u_j||_1^2)/4
    # directly from the three l1 unit vectors u0 = (1, 0), u1 = (0, 1), u2 = (1/2, 1/2):
    u_l1 = [
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(1)),
        (Fraction(1, 2), Fraction(1, 2)),
    ]
    for u in u_l1:
        assert norm_l1_sq(u) == Fraction(1)

    m_l1_pol = [
        [
            (norm_l1_sq(v_add(u_l1[i], u_l1[j])) - norm_l1_sq(v_sub(u_l1[i], u_l1[j]))) / Fraction(4)
            for j in range(3)
        ]
        for i in range(3)
    ]
    assert det_3x3(m_l1_pol) == Fraction(-1, 8) < Fraction(0)

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem schur_hadamard_product_psd" in lean_src
    assert "theorem l1_cosine_gram_fails_psd" in lean_src


# ---------------------------------------------------------------------------
# NT-44: GNS Construction Positivity vs. Indefinite Entanglement Witness
# ---------------------------------------------------------------------------

def test_nt44_ipd19_gns_sesquilinear_positivity_vs_swap_witness_indefiniteness() -> None:
    """NT-44: Checks the GNS inner-product construction <A, B>_omega = Tr(rho A^* B)
    on M_4(Q): when rho is a true PSD density matrix, Tr(rho A^T A) >= 0 for all A in M_4(Q).
    When rho is replaced by the block-positive (non-PSD) partial-transpose witness
    W = (1/2)*SWAP on R^2 x R^2, checks that Tr(W A^T A) == -1/2 < 0 on the rank-1
    singlet operator A = |00><Psi^-|, obstructing the GNS Hilbert space quotient.
    """
    # Construct 4x4 operator A explicitly with row 0 = (0, 1, -1, 0) and rows 1..3 = 0,
    # scaled by 1/sqrt(2) so A^T A = P_singlet = |Psi^-><Psi^-|:
    a_unnorm = [
        [Fraction(0), Fraction(1), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
    ]
    p_singlet = [
        [
            Fraction(1, 2) * sum(a_unnorm[k][i] * a_unnorm[k][j] for k in range(4))
            for j in range(4)
        ]
        for i in range(4)
    ]
    w_swap_half = [
        [Fraction(1, 2), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1, 2), Fraction(0)],
        [Fraction(0), Fraction(1, 2), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1, 2)],
    ]
    # Verify W is block-positive (non-negative on all product vectors (a0, a1) x (b0, b1)):
    for a0, a1, b0, b1 in itertools.product([-1, 0, 1], repeat=4):
        prod_vec = [Fraction(a0 * b0), Fraction(a0 * b1), Fraction(a1 * b0), Fraction(a1 * b1)]
        quad_form = sum(
            prod_vec[i] * w_swap_half[i][j] * prod_vec[j] for i in range(4) for j in range(4)
        )
        assert quad_form == Fraction(1, 2) * Fraction((a0 * b0 + a1 * b1) ** 2) >= Fraction(0)

    gns_norm_sq_w = sum(
        w_swap_half[i][j] * p_singlet[j][i] for i in range(4) for j in range(4)
    )
    assert gns_norm_sq_w == Fraction(-1, 2) < Fraction(0)

    # Under true maximally entangled state rho_phi_plus = |Phi^+><Phi^+|, Tr(rho P_singlet) = 0 >= 0
    rho_phi_plus = [
        [Fraction(1, 2), Fraction(0), Fraction(0), Fraction(1, 2)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1, 2), Fraction(0), Fraction(0), Fraction(1, 2)],
    ]
    gns_norm_sq_rho = sum(
        rho_phi_plus[i][j] * p_singlet[j][i] for i in range(4) for j in range(4)
    )
    assert gns_norm_sq_rho == Fraction(0) >= Fraction(0)


# ---------------------------------------------------------------------------
# NT-45: Wigner (1931) / Bargmann (1964) 3-Ray Phase Invariant
# ---------------------------------------------------------------------------

def test_nt45_ipd20_bargmann_three_ray_invariant_separates_complex_from_real() -> None:
    """NT-45: For three mutually unbiased qubit states on orthogonal Bloch axes:
    |psi_1> = (1, 0), |psi_2> = (1, 1)/sqrt(2), |psi_3> = (1, i)/sqrt(2),
    all pairwise transition probabilities equal |<psi_j, psi_k>|^2 = 1/2 (j != k),
    and the gauge-invariant Bargmann 3-cycle product
    Delta(psi_1, psi_2, psi_3) = <psi_1, psi_2><psi_2, psi_3><psi_3, psi_1> = (1 + i)/4
    has non-zero imaginary part Im(Delta) = +1/4 != 0.
    In any real inner product space R^N, Im(Delta) == 0 identically, and in R^2
    no three unit vectors can have pairwise squared inner products all equal to 1/2.
    """
    # Represent complex numbers as (re, im) pairs over Q.
    # Unnormalized states: psi_1 = ((1,0), (0,0)) [norm^2 = 1],
    # psi_2_unnorm = ((1,0), (1,0)) [norm^2 = 2], psi_3_unnorm = ((1,0), (0,1)) [norm^2 = 2].
    def c_conj(z: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (z[0], -z[1])

    def c_mul(z: tuple[Fraction, Fraction], w: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])

    def c_add(z: tuple[Fraction, Fraction], w: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
        return (z[0] + w[0], z[1] + w[1])

    def c_inner(
        u: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]],
        v: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]],
    ) -> tuple[Fraction, Fraction]:
        return c_add(c_mul(c_conj(u[0]), v[0]), c_mul(c_conj(u[1]), v[1]))

    psi1 = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(0)))
    psi2_u = ((Fraction(1), Fraction(0)), (Fraction(1), Fraction(0)))
    psi3_u = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))

    # Normalization product ||psi1||^2 * ||psi2_u||^2 * ||psi3_u||^2 = 1 * 2 * 2 = 4:
    norm_prod = Fraction(4)
    ip12 = c_inner(psi1, psi2_u)
    ip23 = c_inner(psi2_u, psi3_u)
    ip31 = c_inner(psi3_u, psi1)
    # Check pairwise transition probabilities |<psi_j, psi_k>|^2 == 1/2:
    assert (ip12[0] ** 2 + ip12[1] ** 2) / Fraction(1 * 2) == Fraction(1, 2)
    assert (ip23[0] ** 2 + ip23[1] ** 2) / Fraction(2 * 2) == Fraction(1, 2)
    assert (ip31[0] ** 2 + ip31[1] ** 2) / Fraction(2 * 1) == Fraction(1, 2)

    delta_unnorm = c_mul(c_mul(ip12, ip23), ip31)
    delta_re = delta_unnorm[0] / norm_prod
    delta_im = delta_unnorm[1] / norm_prod
    assert (delta_re, delta_im) == (Fraction(1, 4), Fraction(1, 4))
    assert delta_re**2 + delta_im**2 == Fraction(1, 8) == Fraction(1, 2) ** 3
    assert delta_im != Fraction(0)

    # In R^2, if three unit vectors u1, u2, u3 had <u_j, u_k>^2 = 1/2 for all j != k,
    # their angles would all be 45 deg or 135 deg, which cannot sum to 0 mod 180 deg!
    angles_deg = [45, 135]
    for a12, a23, a31 in itertools.product(angles_deg, repeat=3):
        for s1, s2, s3 in itertools.product([-1, 1], repeat=3):
            assert (s1 * a12 + s2 * a23 + s3 * a31) % 180 != 0


# ---------------------------------------------------------------------------
# NT-46: Hurwitz Sum-of-Squares Composition Algebras & Sedenion Obstruction
# Lean 4 Anchor: euler_four_square_identity
# ---------------------------------------------------------------------------

def test_nt46_ipd21_hurwitz_composition_identities_vs_sedenion_zero_divisors() -> None:
    """NT-46: Checks the Brahmagupta-Fibonacci (dim 2) and Euler 4-square (dim 4)
    multiplicative Euclidean norm identities ||x * y||_2^2 == ||x||_2^2 * ||y||_2^2,
    and constructs the 16D Cayley-Dickson sedenion algebra S via recursive doubling
    (a, b) * (c, d) = (a*c - conj(d)*b, d*a + b*conj(c)), exhibiting an explicit pair of
    non-zero sedenions x = e_3 + e_10 and y = e_6 - e_15 with x * y == 0
    (||x||_2^2 = 2, ||y||_2^2 = 2, ||x * y||_2^2 = 0 != 4).
    """
    def cd_conj(x: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
        if len(x) == 1:
            return x
        return (x[0],) + tuple(-c for c in x[1:])

    def cd_add(x: tuple[Fraction, ...], y: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
        return tuple(a + b for a, b in zip(x, y))

    def cd_sub(x: tuple[Fraction, ...], y: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
        return tuple(a - b for a, b in zip(x, y))

    def cd_mul(x: tuple[Fraction, ...], y: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
        n = len(x)
        if n == 1:
            return (x[0] * y[0],)
        half = n // 2
        a, b = x[:half], x[half:]
        c, d = y[:half], y[half:]
        # Cayley-Dickson doubling: (a, b)(c, d) = (a*c - conj(d)*b, d*a + b*conj(c))
        left = cd_sub(cd_mul(a, c), cd_mul(cd_conj(d), b))
        right = cd_add(cd_mul(d, a), cd_mul(b, cd_conj(c)))
        return left + right

    def cd_norm_sq(x: tuple[Fraction, ...]) -> Fraction:
        return sum((c**2 for c in x), Fraction(0))

    # 1. Verify norm multiplicativity in C (dim 2), H (dim 4), and O (dim 8):
    x2, y2 = (Fraction(3), Fraction(4)), (Fraction(1), Fraction(-2))
    assert cd_norm_sq(cd_mul(x2, y2)) == cd_norm_sq(x2) * cd_norm_sq(y2)

    x4 = (Fraction(1), Fraction(2), Fraction(-1), Fraction(3))
    y4 = (Fraction(2), Fraction(-1), Fraction(4), Fraction(1))
    assert cd_norm_sq(cd_mul(x4, y4)) == cd_norm_sq(x4) * cd_norm_sq(y4)

    x8 = (Fraction(1), Fraction(0), Fraction(2), Fraction(-1), Fraction(3), Fraction(1), Fraction(-2), Fraction(1))
    y8 = (Fraction(2), Fraction(1), Fraction(-1), Fraction(2), Fraction(0), Fraction(-3), Fraction(1), Fraction(2))
    assert cd_norm_sq(cd_mul(x8, y8)) == cd_norm_sq(x8) * cd_norm_sq(y8)

    # 2. Construct explicit 16D sedenion zero divisors x = e_3 + e_10, y = e_6 - e_15:
    def sed_basis(idx: int, sign: int = 1) -> tuple[Fraction, ...]:
        return tuple(Fraction(sign if k == idx else 0) for k in range(16))

    x16 = cd_add(sed_basis(3, 1), sed_basis(10, 1))
    y16 = cd_add(sed_basis(6, 1), sed_basis(15, -1))
    prod16 = cd_mul(x16, y16)
    assert cd_norm_sq(x16) == Fraction(2)
    assert cd_norm_sq(y16) == Fraction(2)
    assert prod16 == tuple(Fraction(0) for _ in range(16))
    assert cd_norm_sq(prod16) == Fraction(0) != cd_norm_sq(x16) * cd_norm_sq(y16)

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem euler_four_square_identity" in lean_src


# ---------------------------------------------------------------------------
# NT-47: Landau (1987) Commutator Identity for the CHSH Operator
# ---------------------------------------------------------------------------

def test_nt47_ipd22_landau_commutator_identity() -> None:
    """NT-47: Checks Landau's (1987) algebraic identity for the squared CHSH
    operator S_op = A0 x (B0 + B1) + A1 x (B0 - B1) when A_i^2 = I, B_j^2 = I, and [A_i, B_j] = 0:
    S_op^2 == 4 * (I_A x I_B) - [A0, A1] x [B0, B1].
    Constructs the 4x4 Kronecker product matrices explicitly over Q (scaling B_0, B_1 by sqrt(2))
    and checks entry-by-entry that S_op^2 == 4*I_4 - [A0, A1] x [B0, B1], with max eigenvalue 8
    in the non-commutative Pauli case and 4 in the commuting case.
    """
    z_mat = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(-1)]]
    x_mat = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(0)]]
    i2_mat = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]

    def add_mat(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
        n = len(a)
        return [[a[i][j] + b[i][j] for j in range(n)] for i in range(n)]

    def sub_mat(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
        n = len(a)
        return [[a[i][j] - b[i][j] for j in range(n)] for i in range(n)]

    def scale_mat(c: Fraction, a: list[list[Fraction]]) -> list[list[Fraction]]:
        n = len(a)
        return [[c * a[i][j] for j in range(n)] for i in range(n)]

    def mul_mat(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
        n = len(a)
        return [
            [sum((a[i][k] * b[k][j] for k in range(n)), Fraction(0)) for j in range(n)]
            for i in range(n)
        ]

    def kron2(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
        out = [[Fraction(0) for _ in range(4)] for _ in range(4)]
        for i in range(2):
            for j in range(2):
                for k in range(2):
                    for l in range(2):
                        out[2 * i + k][2 * j + l] = a[i][j] * b[k][l]
        return out

    # Use rational orthogonal reflection matrices B0 = (3*Z + 4*X)/5, B1 = (4*Z - 3*X)/5
    # so that B0^2 = I_2 and B1^2 = I_2 over exact Q, and also test the scaled Tsirelson
    # pair B0_tilde = Z + X, B1_tilde = Z - X (where B_j_tilde^2 = 2*I_2, so dividing by 2
    # gives the exact normalized CHSH operator S_op^2):
    b0_rat = add_mat(scale_mat(Fraction(3, 5), z_mat), scale_mat(Fraction(4, 5), x_mat))
    b1_rat = sub_mat(scale_mat(Fraction(4, 5), z_mat), scale_mat(Fraction(3, 5), x_mat))
    assert mul_mat(b0_rat, b0_rat) == i2_mat
    assert mul_mat(b1_rat, b1_rat) == i2_mat

    i4_mat = kron2(i2_mat, i2_mat)
    s_op_rat = add_mat(
        kron2(z_mat, add_mat(b0_rat, b1_rat)),
        kron2(x_mat, sub_mat(b0_rat, b1_rat)),
    )
    comm_a = sub_mat(mul_mat(z_mat, x_mat), mul_mat(x_mat, z_mat))
    comm_b_rat = sub_mat(mul_mat(b0_rat, b1_rat), mul_mat(b1_rat, b0_rat))
    landau_rhs_rat = sub_mat(scale_mat(Fraction(4), i4_mat), kron2(comm_a, comm_b_rat))
    assert mul_mat(s_op_rat, s_op_rat) == landau_rhs_rat

    # Now evaluate at the exact Tsirelson settings B0 = (Z+X)/sqrt(2), B1 = (Z-X)/sqrt(2):
    # Setting B0_s = Z+X and B1_s = Z-X scales S_op by sqrt(2), so S_op^2 = (1/2) * S_op_s^2:
    b0_s = add_mat(z_mat, x_mat)
    b1_s = sub_mat(z_mat, x_mat)
    s_op_s = add_mat(
        kron2(z_mat, add_mat(b0_s, b1_s)),
        kron2(x_mat, sub_mat(b0_s, b1_s)),
    )
    s_op_sq_tsirelson = scale_mat(Fraction(1, 2), mul_mat(s_op_s, s_op_s))
    comm_b_tsirelson = scale_mat(
        Fraction(1, 2), sub_mat(mul_mat(b0_s, b1_s), mul_mat(b1_s, b0_s))
    )
    landau_rhs_tsirelson = sub_mat(
        scale_mat(Fraction(4), i4_mat), kron2(comm_a, comm_b_tsirelson)
    )
    assert s_op_sq_tsirelson == landau_rhs_tsirelson
    # Check that S_op^2 on the Bell/singlet eigenvectors attains eigenvalue 8:
    # Since s_op_sq_tsirelson = [[4, 0, 0, 4], [0, 4, -4, 0], [0, -4, 4, 0], [4, 0, 0, 4]],
    # applying it to v = (1, 0, 0, 1) gives (8, 0, 0, 8) = 8 * v!
    bell_vec = [Fraction(1), Fraction(0), Fraction(0), Fraction(1)]
    s_sq_bell = [
        sum(s_op_sq_tsirelson[i][j] * bell_vec[j] for j in range(4)) for i in range(4)
    ]
    assert s_sq_bell == [Fraction(8) * c for c in bell_vec]

    # Commuting case: A0 = Z, A1 = Z => [A0, A1] = 0 => S_op^2 == 4 * I_4:
    s_op_abelian = add_mat(
        kron2(z_mat, add_mat(b0_rat, b1_rat)),
        kron2(z_mat, sub_mat(b0_rat, b1_rat)),
    )
    assert mul_mat(s_op_abelian, s_op_abelian) == scale_mat(Fraction(4), i4_mat)

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem landau_chsh_sq_commutator_identity" in lean_src
    assert "theorem landau_chsh_operator_norm_sq_le_eight" in lean_src


# ---------------------------------------------------------------------------
# NT-48: Purification Example (cf. Chiribella-D'Ariano-Perinotti 2011)
# ---------------------------------------------------------------------------

def test_nt48_ipd23_cdp_purification_uniqueness_via_schmidt_decomposition() -> None:
    """NT-48: One instance of the purification property, not the postulate itself.
    In 2-qubit QM, the pure states |Psi_1> = (|00> + |11>)/sqrt(2) (coefficient matrix I_2)
    and |Psi_2> = (|0+> + |1->)/sqrt(2) (coefficient matrix H_2) have the same reduced
    density matrix rho_A = (1/2) I_2; they differ by the local orthogonal map H_2 on B.
    In classical l1 probability on {0, 1}^2, extreme pure states are point masses delta_{ij}
    with pure marginals delta_i, so no pure state purifies the mixed state (1/2, 1/2).
    """
    # Represent unnormalized coefficient matrices M_1 = [[1, 0], [0, 1]] and
    # M_2 = (1/sqrt(2)) * [[1, 1], [1, -1]] via rational Gram reductions M * M^T:
    # Marginal rho_A(M_1) = (1/2) * I_2; rho_A(M_2) = (1/4) * [[2, 0], [0, 2]] = (1/2) * I_2.
    rho_a_1 = [[Fraction(1, 2), Fraction(0)], [Fraction(0), Fraction(1, 2)]]
    rho_a_2 = [
        [
            Fraction(1, 4) * (Fraction(1) * Fraction(1) + Fraction(1) * Fraction(1)),
            Fraction(1, 4) * (Fraction(1) * Fraction(1) + Fraction(1) * Fraction(-1)),
        ],
        [
            Fraction(1, 4) * (Fraction(1) * Fraction(1) + Fraction(-1) * Fraction(1)),
            Fraction(1, 4) * (Fraction(1) * Fraction(1) + Fraction(-1) * Fraction(-1)),
        ],
    ]
    assert rho_a_1 == rho_a_2

    # In classical l1 probability, extreme joint distributions P_{ab} in {0, 1} with sum P_{ab} = 1
    # always have marginal P_A(0) in {0, 1} != 1/2:
    for idx in range(4):
        joint = [Fraction(1 if k == idx else 0) for k in range(4)]
        marg_a0 = joint[0] + joint[1]
        assert marg_a0 in (Fraction(0), Fraction(1))
        assert marg_a0 != Fraction(1, 2)


# ---------------------------------------------------------------------------
# NT-49: Hopf Maps over R, C and H
# Lean 4 Anchor: hopf_fibration_bloch_norm_identity
# ---------------------------------------------------------------------------

def test_nt49_ipd24_hopf_fibration_bloch_sphere_norm_identity() -> None:
    """NT-49: Checks the Hopf map identity for a 2-level
    state (z_0, z_1) over a division algebra F_d of real dimension d in {1, 2, 4}:
    For x = 2 * conj(z_0) * z_1 in F_d (real dim d) and z = |z_0|^2 - |z_1|^2 in R:
    ||x||_2^2 + z^2 == 4 * |z_0|^2 * |z_1|^2 + (|z_0|^2 - |z_1|^2)^2 == (|z_0|^2 + |z_1|^2)^2,
    which maps the unit sphere S^{2d-1} in F_d^2 onto the Bloch sphere S^d in R^{d+1}.
    """
    # 1. Test over R (d = 1, S^1 -> S^1):
    for a0, a1 in [(Fraction(3, 5), Fraction(4, 5)), (Fraction(1, 2), Fraction(-3, 4))]:
        bloch_x = Fraction(2) * a0 * a1
        bloch_z = a0**2 - a1**2
        assert bloch_x**2 + bloch_z**2 == (a0**2 + a1**2) ** 2

    # 2. Test over C (d = 2, S^3 -> S^2 in R^3) with z0 = a0 + i*b0, z1 = a1 + i*b1:
    samples = [
        (Fraction(3, 5), Fraction(0), Fraction(0), Fraction(4, 5)),
        (Fraction(1, 2), Fraction(1, 2), Fraction(1, 2), Fraction(-1, 2)),
        (Fraction(2, 3), Fraction(-1, 3), Fraction(1, 2), Fraction(3, 4)),
    ]
    for a0, b0, a1, b1 in samples:
        norm0_sq = a0**2 + b0**2
        norm1_sq = a1**2 + b1**2
        bloch_x = Fraction(2) * (a0 * a1 + b0 * b1)
        bloch_y = Fraction(2) * (a0 * b1 - b0 * a1)
        bloch_z = norm0_sq - norm1_sq
        bloch_radius_sq = bloch_x**2 + bloch_y**2 + bloch_z**2
        assert bloch_radius_sq == (norm0_sq + norm1_sq) ** 2

    # 3. Test over H (d = 4, S^7 -> S^4 in R^5):
    q0 = (Fraction(1, 2), Fraction(-1, 2), Fraction(1, 3), Fraction(2, 3))
    q1 = (Fraction(2, 5), Fraction(1, 5), Fraction(-3, 5), Fraction(1, 5))
    q0_norm_sq = sum(c**2 for c in q0)
    q1_norm_sq = sum(c**2 for c in q1)
    # Quaternion product conj(q0) * q1 where conj(q0) = (q0[0], -q0[1], -q0[2], -q0[3]):
    c0, c1, c2, c3 = q0[0], -q0[1], -q0[2], -q0[3]
    d0, d1, d2, d3 = q1
    hx0 = Fraction(2) * (c0 * d0 - c1 * d1 - c2 * d2 - c3 * d3)
    hx1 = Fraction(2) * (c0 * d1 + c1 * d0 + c2 * d3 - c3 * d2)
    hx2 = Fraction(2) * (c0 * d2 - c1 * d3 + c2 * d0 + c3 * d1)
    hx3 = Fraction(2) * (c0 * d3 + c1 * d2 - c2 * d1 + c3 * d0)
    hz = q0_norm_sq - q1_norm_sq
    assert hx0**2 + hx1**2 + hx2**2 + hx3**2 + hz**2 == (q0_norm_sq + q1_norm_sq) ** 2

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem hopf_fibration_bloch_norm_identity" in lean_src


# ---------------------------------------------------------------------------
# NT-50: Schur Complement of the Symmetric 4x4 CHSH Gram Matrix
# Lean 4 Anchor: schur_complement_gram_psd_iff_tsirelson
# ---------------------------------------------------------------------------

def test_nt50_ipd25_tsirelson_elliptope_schur_complement_positivity() -> None:
    """NT-50: For the 4x4 correlation Gram matrix G = [[I_2, B], [B^T, I_2]]
    where B = [[c, c], [c, -c]] represents symmetric CHSH correlators E_00=E_01=E_10=-E_11=c,
    checks that the Schur complement is I_2 - B * B^T = (1 - 2*c^2) * I_2, so G >= 0
    iff 1 - 2*c^2 >= 0 iff |4*c| <= 2*sqrt(2). The free entries <A0, A1> and <B0, B1> are
    set to 0 here; that this choice is optimal is not checked.
    """
    for c in [Fraction(0), Fraction(1, 2), Fraction(7, 10), Fraction(3, 4), Fraction(1)]:
        # Construct B * B^T explicitly for B = [[c, c], [c, -c]]:
        b_mat = [[c, c], [c, -c]]
        bb_t = [
            [b_mat[i][0] * b_mat[j][0] + b_mat[i][1] * b_mat[j][1] for j in range(2)]
            for i in range(2)
        ]
        assert bb_t == [[Fraction(2) * c**2, Fraction(0)], [Fraction(0), Fraction(2) * c**2]]
        schur_diag = Fraction(1) - bb_t[0][0]
        chsh_sq = (Fraction(4) * c) ** 2
        assert (schur_diag >= Fraction(0)) == (chsh_sq <= Fraction(8))

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem schur_complement_gram_psd_iff_tsirelson" in lean_src


# ---------------------------------------------------------------------------
# NT-51: Ficken Exchange Symmetry Implies Birkhoff-James Symmetry and Homogeneous Isosceles
# Lean 4 Anchors: ficken_symm_implies_birkhoff_james_symm,
#                 ficken_symm_implies_homogeneous_isosceles
# ---------------------------------------------------------------------------

def test_nt51_ficken_exchange_implies_birkhoff_james_and_homogeneous_isosceles() -> None:
    """NT-51: Checks the algebraic decomposition used in
    ficken_symm_implies_homogeneous_isosceles: for any u, v and scalar t,
    ((1+t)/2)*(u+v) + ((1-t)/2)*(u-v) == u + t*v and
    ((1-t)/2)*(u+v) + ((1+t)/2)*(u-v) == u - t*v,
    so equal-norm exchange on (u+v, u-v) forces ||u + t*v|| == ||u - t*v||.
    """
    u = (Fraction(3, 5), Fraction(4, 5))
    v = (Fraction(-4, 5), Fraction(3, 5))
    upv = v_add(u, v)
    umv = v_sub(u, v)
    assert norm_l2_sq(upv) == norm_l2_sq(umv) == Fraction(2)
    for t in [Fraction(-3), Fraction(-1, 2), Fraction(0), Fraction(2, 3), Fraction(5, 2)]:
        alpha = (Fraction(1) + t) / Fraction(2)
        beta = (Fraction(1) - t) / Fraction(2)
        lhs_vec = (alpha * upv[0] + beta * umv[0], alpha * upv[1] + beta * umv[1])
        rhs_vec = (beta * upv[0] + alpha * umv[0], beta * upv[1] + alpha * umv[1])
        assert lhs_vec == (u[0] + t * v[0], u[1] + t * v[1])
        assert rhs_vec == (u[0] - t * v[0], u[1] - t * v[1])
        assert norm_l2_sq(lhs_vec) == norm_l2_sq(rhs_vec)

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem ficken_symm_implies_birkhoff_james_symm" in lean_src
    assert "theorem ficken_symm_implies_homogeneous_isosceles" in lean_src


# ---------------------------------------------------------------------------
# NT-52: Two-Sector Radon Hexagon Countermodel Reaching CHSH = 3
# Lean 4 Anchor: hexagon_radon_reciprocity_without_ficken_reaches_three
# ---------------------------------------------------------------------------

def test_nt52_hexagon_radon_reciprocity_without_ficken_reaches_three() -> None:
    """NT-52: On the 2-sector affine regular-hexagon Radon gauge
    ||(x, y)||_H = max(|x|, |y|, |x - y|), checks that u = (1, 0) and v = (1/2, 1)
    satisfy mutual Birkhoff-James orthogonality, fail Ficken equal-norm exchange at
    (2, 1) (5/2 != 2), fail homogeneous isosceles orthogonality on (1, 1) and (3, -1)
    (4 = 4 but 5/2 != 2), and admit contractive probes f(x, y) = x, g(x, y) = x - y
    reaching CHSH = 3 (S^2 = 9 > 8, E_I^2 + E_II^2 = 9/8 > 1).
    """
    def norm_h(vec: Vec2) -> Fraction:
        return max(abs(vec[0]), abs(vec[1]), abs(vec[0] - vec[1]))

    u = (Fraction(1), Fraction(0))
    v = (Fraction(1, 2), Fraction(1))
    assert norm_h(u) == Fraction(1)
    assert norm_h(v) == Fraction(1)
    for t in [Fraction(-3), Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(2)]:
        assert norm_h((u[0] + t * v[0], u[1] + t * v[1])) >= Fraction(1)
        assert norm_h((v[0] + t * u[0], v[1] + t * u[1])) >= Fraction(1)

    assert norm_h((2 * u[0] + v[0], 2 * u[1] + v[1])) == Fraction(5, 2)
    assert norm_h((u[0] + 2 * v[0], u[1] + 2 * v[1])) == Fraction(2)

    u2 = (Fraction(1), Fraction(1))
    v2 = (Fraction(3), Fraction(-1))
    assert norm_h(v_add(u2, v2)) == norm_h(v_sub(u2, v2)) == Fraction(4)
    assert norm_h((u2[0] + Fraction(1, 2) * v2[0], u2[1] + Fraction(1, 2) * v2[1])) == Fraction(5, 2)
    assert norm_h((u2[0] - Fraction(1, 2) * v2[0], u2[1] - Fraction(1, 2) * v2[1])) == Fraction(2)

    e00, e01, e10, e11 = u[0], u[0] - u[1], v[0], v[0] - v[1]
    assert (e00, e01, e10, e11) == (Fraction(1), Fraction(1), Fraction(1, 2), Fraction(-1, 2))
    assert e00 + e01 + e10 - e11 == Fraction(3)
    e_i = (e00 + e10) / Fraction(2)
    e_ii = (e01 - e11) / Fraction(2)
    assert e_i**2 + e_ii**2 == Fraction(9, 8) > Fraction(1)

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem hexagon_radon_reciprocity_without_ficken_reaches_three" in lean_src
    assert "theorem hexagon_norm_laws" in lean_src
    assert "theorem hexagon_birkhoff_james_symmetry" in lean_src


# ---------------------------------------------------------------------------
# NT-53: Two-Sector Hadamard-Conserving Readout Family and Pell Monotonicity Squeeze
# Lean 4 Anchor: qsqrt2_hadamard_quadratic_family_and_monotonicity_squeeze
# ---------------------------------------------------------------------------

def test_nt53_qsqrt2_hadamard_family_and_pell_monotonicity_squeeze() -> None:
    """NT-53: Checks the 2-parameter family g_{alpha, beta'}(a + b*sqrt(2)) =
    alpha*(a^2 + 2*b^2) + 2*beta'*a*b under 2-sector Hadamard conservation,
    multiplicativity on 1 + sqrt(2) iff beta'^2 == 2 (for alpha = 1), and the
    Pell monotonicity squeeze 140/99 <= beta' <= 409/288.
    """
    def g_fam(alpha: Fraction, beta_p: Fraction, c: Vec2) -> Fraction:
        return alpha * (c[0] ** 2 + 2 * c[1] ** 2) + 2 * beta_p * c[0] * c[1]

    def had_plus(a: Vec2, b: Vec2) -> Vec2:
        return (a[1] + b[1], (a[0] + b[0]) / Fraction(2))

    def had_minus(a: Vec2, b: Vec2) -> Vec2:
        return (a[1] - b[1], (a[0] - b[0]) / Fraction(2))

    a = (Fraction(3, 5), Fraction(-2, 5))
    b = (Fraction(1, 3), Fraction(4, 3))
    for alpha, beta_p in [(Fraction(1), Fraction(7, 5)), (Fraction(2), Fraction(-3, 2))]:
        lhs = g_fam(alpha, beta_p, had_plus(a, b)) + g_fam(alpha, beta_p, had_minus(a, b))
        rhs = g_fam(alpha, beta_p, a) + g_fam(alpha, beta_p, b)
        assert lhs == rhs

    # Multiplicativity defect on 1 + sqrt(2) (where (1 + sqrt(2))^2 = 3 + 2*sqrt(2)):
    # g_{1, beta'}(3, 2) - g_{1, beta'}(1, 1)^2 == (17 + 12*beta') - (3 + 2*beta')^2 == 4*(2 - beta'^2).
    for beta_p in [
        Fraction(-2),
        Fraction(0),
        Fraction(7, 5),
        Fraction(140, 99),
        Fraction(409, 288),
        Fraction(3, 2),
    ]:
        mult_defect = (
            g_fam(Fraction(1), beta_p, (Fraction(3), Fraction(2)))
            - g_fam(Fraction(1), beta_p, (Fraction(1), Fraction(1))) ** 2
        )
        assert mult_defect == Fraction(4) * (Fraction(2) - beta_p**2)

    # At (99, -70), 99^2 + 2*70^2 = 19601 and 2*99*(-70) = -13860;
    # g_{1, beta'}(99, -70) <= 1 <=> 19601 - 13860*beta' <= 1 <=> beta' >= 140/99.
    # Fixture beta' = 140/99 satisfies both finite order comparisons, yields a positive-definite
    # quadratic form (2 - beta'^2 = 2/9801 > 0), and has positive multiplicativity defect 8/9801.
    beta_low = Fraction(140, 99)
    assert g_fam(Fraction(1), beta_low, (Fraction(99), Fraction(-70))) == Fraction(1)
    assert g_fam(Fraction(1), beta_low, (Fraction(99), Fraction(-70))) <= g_fam(
        Fraction(1), beta_low, (Fraction(1), Fraction(0))
    )
    assert g_fam(Fraction(1), beta_low, (Fraction(1), Fraction(1))) == Fraction(577, 99)
    assert g_fam(Fraction(1), beta_low, (Fraction(29, 12), Fraction(0))) == Fraction(841, 144)
    assert g_fam(Fraction(1), beta_low, (Fraction(1), Fraction(1))) <= g_fam(
        Fraction(1), beta_low, (Fraction(29, 12), Fraction(0))
    )
    assert Fraction(2) - beta_low**2 == Fraction(2, 9801) > Fraction(0)
    assert (
        g_fam(Fraction(1), beta_low, (Fraction(3), Fraction(2)))
        - g_fam(Fraction(1), beta_low, (Fraction(1), Fraction(1))) ** 2
        == Fraction(8, 9801)
        > Fraction(0)
    )

    # Expected-negative multiplicativity defect case at the upper order endpoint beta' = 409/288 > sqrt(2):
    beta_high = Fraction(409, 288)
    assert g_fam(Fraction(1), beta_high, (Fraction(99), Fraction(-70))) <= g_fam(
        Fraction(1), beta_high, (Fraction(1), Fraction(0))
    )
    assert g_fam(Fraction(1), beta_high, (Fraction(1), Fraction(1))) == Fraction(841, 144)
    assert g_fam(Fraction(1), beta_high, (Fraction(1), Fraction(1))) == g_fam(
        Fraction(1), beta_high, (Fraction(29, 12), Fraction(0))
    )
    assert Fraction(2) - beta_high**2 == Fraction(-1393, 82944) < Fraction(0)
    assert (
        g_fam(Fraction(1), beta_high, (Fraction(3), Fraction(2)))
        - g_fam(Fraction(1), beta_high, (Fraction(1), Fraction(1))) ** 2
        == Fraction(-1393, 20736)
        < Fraction(0)
    )

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem qsqrt2_hadamard_quadratic_family_and_monotonicity_squeeze" in lean_src
    assert "theorem qsqrt2_hadamard_family_positive_squeeze_selects_sqrt2" in lean_src


# ---------------------------------------------------------------------------
# NT-54: Three-Sector Norm Conservation Forces Quadratic Additivity g(x) = A(x^2)
# Lean 4 Anchor: three_sector_norm_conservation_implies_quadratic_additivity,
#                three_sector_norm_conservation_nonneg_normalized_implies_born
# ---------------------------------------------------------------------------

def test_nt54_three_sector_norm_conservation_forces_quadratic_additivity() -> None:
    """NT-54: Checks the 3-sector sum-of-squares identities
    ((x^2 + 1)/2)^2 + 0^2 + 0^2 == x^2 + ((x^2 - 1)/2)^2 + 0^2 and
    ((a+1)/2)^2 + ((b+1)/2)^2 + ((a+b-1)/2)^2 == ((a-1)/2)^2 + ((b-1)/2)^2 + ((a+b+1)/2)^2,
    which force any 3-sector norm-conserving readout g with g(0) = 0 to satisfy
    g(x) = A(x^2) with A(a + b) = A(a) + A(b).
    """
    for x in [Fraction(-3, 2), Fraction(0), Fraction(2, 3), Fraction(5, 4)]:
        assert ((x**2 + 1) / 2) ** 2 == x**2 + ((x**2 - 1) / 2) ** 2

    for a in [Fraction(-2), Fraction(1, 3), Fraction(5, 2)]:
        for b in [Fraction(-3, 4), Fraction(2, 5), Fraction(3)]:
            lhs = ((a + 1) / 2) ** 2 + ((b + 1) / 2) ** 2 + ((a + b - 1) / 2) ** 2
            rhs = ((a - 1) / 2) ** 2 + ((b - 1) / 2) ** 2 + ((a + b + 1) / 2) ** 2
            assert lhs == rhs == (2 * a**2 + 2 * b**2 + 2 * a * b + 3) / Fraction(4)

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem three_sector_norm_conservation_implies_quadratic_additivity" in lean_src
    assert "theorem three_sector_norm_conservation_nonneg_normalized_implies_born" in lean_src


# ---------------------------------------------------------------------------
# NT-55: Converse Two-Sector Hadamard Conservation Forces sqrt(2)-Scaling and Parallelogram
# Lean 4 Anchor: hadamard_conservation_implies_sqrt2_scaling_and_parallelogram
# ---------------------------------------------------------------------------

def test_nt55_hadamard_conservation_implies_sqrt2_scaling_and_parallelogram() -> None:
    """NT-55: Checks that any 2-sector Hadamard-conserving readout g with g(0) = 0
    satisfies g(sqrt(2)*x) == 2*g(x) (by setting a = b = x) and the parallelogram law
    g(a + b) + g(a - b) == 2*g(a) + 2*g(b) (by substituting (sqrt(2)*a, sqrt(2)*b)),
    whereas the quartic rival g_4(x) = x^4 fails both (giving g_4(sqrt(2)*x) = 4*g_4(x)).
    """
    def g_fam(alpha: Fraction, beta_p: Fraction, c: Vec2) -> Fraction:
        return alpha * (c[0] ** 2 + 2 * c[1] ** 2) + 2 * beta_p * c[0] * c[1]

    def mul_sqrt2(c: Vec2) -> Vec2:
        # (a + b*sqrt(2)) * sqrt(2) = 2*b + a*sqrt(2)
        return (2 * c[1], c[0])

    a = (Fraction(3, 5), Fraction(-2, 5))
    b = (Fraction(1, 3), Fraction(4, 3))
    for alpha, beta_p in [(Fraction(1), Fraction(7, 5)), (Fraction(3, 2), Fraction(-4, 3))]:
        assert g_fam(alpha, beta_p, mul_sqrt2(a)) == 2 * g_fam(alpha, beta_p, a)
        assert g_fam(alpha, beta_p, mul_sqrt2(b)) == 2 * g_fam(alpha, beta_p, b)
        lhs = g_fam(alpha, beta_p, v_add(a, b)) + g_fam(alpha, beta_p, v_sub(a, b))
        rhs = 2 * g_fam(alpha, beta_p, a) + 2 * g_fam(alpha, beta_p, b)
        assert lhs == rhs

    # Negative control: quartic readout g_4(a, 0) = a^4 scales by 4 under sqrt(2), not 2,
    # and violates the quadratic parallelogram identity at a = 1, b = 1 (16 + 0 = 16 != 4):
    def g_quartic(c: Vec2) -> Fraction:
        return (c[0] ** 2 + 2 * c[1] ** 2) ** 2

    unit = (Fraction(1), Fraction(0))
    assert g_quartic(mul_sqrt2(unit)) == Fraction(4) != 2 * g_quartic(unit)
    assert (
        g_quartic(v_add(unit, unit)) + g_quartic(v_sub(unit, unit))
        == Fraction(16)
        != 2 * g_quartic(unit) + 2 * g_quartic(unit)
    )

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem hadamard_conservation_implies_sqrt2_scaling_and_parallelogram" in lean_src


# ---------------------------------------------------------------------------
# NT-56: Pell Conjugate Amplification and Exact sqrt(2)-Homogeneity
# Lean 4 Anchor: pell_conjugate_amplification_and_sqrt2_homogeneity
# ---------------------------------------------------------------------------

def test_nt56_pell_conjugate_amplification_and_sqrt2_homogeneity() -> None:
    """NT-56: Checks the Pell unit powers t_n = (sqrt(2) - 1)^n = (-1)^n * (p_n - q_n*sqrt(2))
    in Z[sqrt(2)] for n = 1..6, verifying p_6 = 99, q_6 = 70, 99^2 - 2*70^2 == 1,
    0 < 99 - 70*sqrt(2) < 1/64, and the exact defect amplification identity
    B(a + b*sqrt(2)) - (a + b*sqrt(2))*B(1) == b * (B(sqrt(2)) - sqrt(2)*B(1)).
    """
    # Multiply in Z[sqrt(2)]: (a1 + b1*sqrt(2)) * (a2 + b2*sqrt(2)) = (a1*a2 + 2*b1*b2, a1*b2 + b1*a2)
    def zsqrt2_mul(u: tuple[int, int], v: tuple[int, int]) -> tuple[int, int]:
        return (u[0] * v[0] + 2 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    t = (1, 0)
    gen = (-1, 1)  # sqrt(2) - 1
    pell_units: list[tuple[int, int]] = []
    for n in range(1, 7):
        t = zsqrt2_mul(t, gen)
        pell_units.append(t)
        assert t[0] ** 2 - 2 * t[1] ** 2 == (-1) ** n

    t6 = pell_units[5]
    assert t6 == (99, -70)
    # 0 < 99 - 70*sqrt(2) < 1/64 <=> 2*70^2 < 99^2 and (99 - 1/64)^2 < 2*70^2:
    assert 99**2 - 2 * 70**2 == 1 > 0
    assert (Fraction(99) - Fraction(1, 64)) ** 2 == Fraction(40132225, 4096) < Fraction(9800)

    # For any Q-linear map B(a, b) = a*b1 + b*b_sqrt2, the defect coefficient is b:
    b1 = Fraction(3, 2)
    b_sqrt2 = Fraction(11, 5)
    for a_coeff, b_coeff in pell_units:
        a_f, b_f = Fraction(a_coeff), Fraction(b_coeff)
        b_val = a_f * b1 + b_f * b_sqrt2
        # Compare B(a + b*sqrt(2)) - (a + b*sqrt(2))*B(1) in Q(sqrt(2)) coordinates (c0, c1):
        defect_qsqrt2 = (b_val - a_f * b1, -b_f * b1)
        expected_qsqrt2 = (b_f * b_sqrt2, -b_f * b1)
        assert defect_qsqrt2 == expected_qsqrt2
    assert Fraction(t6[1]) == Fraction(-70)

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem pell_conjugate_amplification_and_sqrt2_homogeneity" in lean_src


# ---------------------------------------------------------------------------
# NT-57: Rational Householder (3/5, 4/5) Exchange Reflection
# Lean 4 Anchor: householder_three_fifths_four_fifths_exchange
# ---------------------------------------------------------------------------

def test_nt57_householder_three_fifths_four_fifths_exchange() -> None:
    """NT-57: Checks that the rational reflection R(x, y) = ((3x + 4y)/5, (4x - 3y)/5)
    is an involution (R(R(p)) == p), preserves Euclidean squared norm, exchanges (1, 0)
    with (3/5, 4/5), and fails to preserve l1 and l_infinity norms.
    """
    def reflect_345(p: Vec2) -> Vec2:
        return (
            Fraction(3, 5) * p[0] + Fraction(4, 5) * p[1],
            Fraction(4, 5) * p[0] - Fraction(3, 5) * p[1],
        )

    samples = [
        (Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(1)),
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(-2, 3), Fraction(5, 7)),
    ]
    for p in samples:
        rp = reflect_345(p)
        assert reflect_345(rp) == p
        assert norm_l2_sq(rp) == norm_l2_sq(p)

    e1 = (Fraction(1), Fraction(0))
    pyth = (Fraction(3, 5), Fraction(4, 5))
    assert reflect_345(e1) == pyth
    assert reflect_345(pyth) == e1
    # Negative controls: l1 norm changes from 1 to 7/5, l_infinity norm changes from 1 to 4/5:
    assert abs(e1[0]) + abs(e1[1]) == Fraction(1)
    assert abs(pyth[0]) + abs(pyth[1]) == Fraction(7, 5) != Fraction(1)
    assert max(abs(e1[0]), abs(e1[1])) == Fraction(1)
    assert max(abs(pyth[0]), abs(pyth[1])) == Fraction(4, 5) != Fraction(1)

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem householder_three_fifths_four_fifths_exchange" in lean_src


# ---------------------------------------------------------------------------
# NT-58: Two-Sector Circle Conservation Pythagorean Multipliers
# Lean 4 Anchor: two_sector_circle_conservation_pythagorean_multipliers
# ---------------------------------------------------------------------------

def test_nt58_two_sector_circle_conservation_pythagorean_multipliers() -> None:
    """NT-58: Checks the 2-sector sum-of-squares identities driving the multiplier chain
    g(k*x) = k^2 * g(x) for k in {sqrt(2), 2, 3, 4, 5, 7} under 2-sector circle conservation,
    and checks the negative control that g_4(x) = x^4 violates 2-sector circle conservation
    on (5x)^2 + 0^2 = (3x)^2 + (4x)^2 (625 != 337).
    """
    for x in [Fraction(1), Fraction(2, 3), Fraction(-5, 4)]:
        x2 = x**2
        # 1. (sqrt(2)*x)^2 + 0^2 == x^2 + x^2 == 2*x^2
        assert 2 * x2 + Fraction(0) == x2 + x2
        # 2. (3*x)^2 + 0^2 == x^2 + (2*sqrt(2)*x)^2 == 9*x^2
        assert (3 * x) ** 2 + Fraction(0) == x2 + 8 * x2
        # 3. (5*x)^2 + 0^2 == (3*x)^2 + (4*x)^2 == 25*x^2
        assert (5 * x) ** 2 + Fraction(0) == (3 * x) ** 2 + (4 * x) ** 2
        # 4. (7*x)^2 + (sqrt(2)*x)^2 == x^2 + (5*sqrt(2)*x)^2 == 51*x^2
        assert (7 * x) ** 2 + 2 * x2 == x2 + 50 * x2

    # Negative control: g_4(x) = x^4 fails 2-sector circle conservation on (5, 0) vs (3, 4):
    assert Fraction(5) ** 4 + Fraction(0) ** 4 == Fraction(625)
    assert Fraction(3) ** 4 + Fraction(4) ** 4 == Fraction(337) != Fraction(625)

    lean_src = LEAN_FILE.read_text(encoding="utf-8")
    assert "theorem two_sector_circle_conservation_pythagorean_multipliers" in lean_src

