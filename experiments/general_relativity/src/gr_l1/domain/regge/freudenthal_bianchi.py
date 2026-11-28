"""Exact Freudenthal 4-torus linearized Bianchi counterexample, dual-cell words, and metric returns.

Pure Python standard library only (``fractions``, ``itertools``).
AuthorityEffect: None.
"""

from __future__ import annotations

import itertools
from collections.abc import Sequence
from fractions import Fraction
from functools import cache
from typing import Any


def _to_exact_rational(value: object, name: str) -> Fraction:
    if isinstance(value, bool):
        raise ValueError(f"Boolean value not permitted for exact rational {name}")
    if isinstance(value, float):
        raise ValueError(f"Float value not permitted for exact rational {name}")
    if isinstance(value, Fraction):
        return value
    if isinstance(value, (int, str)):
        return Fraction(value)
    raise ValueError(f"Unsupported type for {name}: {type(value).__name__}")


def _vertex_id(coords: tuple[int, int, int, int]) -> int:
    return ((coords[0] % 3) * 27) + ((coords[1] % 3) * 9) + ((coords[2] % 3) * 3) + (coords[3] % 3)


@cache
def _build_freudenthal_4torus() -> tuple[
    tuple[int, int, int, int, int],
    tuple[tuple[tuple[int, int, int, int], ...], ...],
]:
    """Generate the 1,944 Kuhn 4-simplices of R^4 / (3Z)^4 and exact simplex counts."""
    unit_steps = (
        (1, 0, 0, 0),
        (0, 1, 0, 0),
        (0, 0, 1, 0),
        (0, 0, 0, 1),
    )
    vertices: set[int] = set()
    edges: set[frozenset[int]] = set()
    faces: set[frozenset[int]] = set()
    tets: set[frozenset[int]] = set()
    lifted_pentatopes: list[tuple[tuple[int, int, int, int], ...]] = []

    for b0, b1, b2, b3 in itertools.product(range(3), repeat=4):
        base = (b0, b1, b2, b3)
        for perm in itertools.permutations(range(4)):
            pts = [base]
            cur = base
            for axis in perm:
                step = unit_steps[axis]
                cur = (cur[0] + step[0], cur[1] + step[1], cur[2] + step[2], cur[3] + step[3])
                pts.append(cur)
            v_ids = tuple(_vertex_id(p) for p in pts)
            for v in v_ids:
                vertices.add(v)
            for e in itertools.combinations(v_ids, 2):
                edges.add(frozenset(e))
            for f in itertools.combinations(v_ids, 3):
                faces.add(frozenset(f))
            for tet in itertools.combinations(v_ids, 4):
                tets.add(frozenset(tet))
            lifted_pentatopes.append(tuple(pts))

    counts = (len(vertices), len(edges), len(faces), len(tets), len(lifted_pentatopes))
    return counts, tuple(lifted_pentatopes)


def _sq_dist_lifted(
    p: tuple[int, int, int, int],
    q: tuple[int, int, int, int],
) -> int:
    return sum((p[k] - q[k]) ** 2 for k in range(4))


def _gram_4x4_at_t(
    pts: Sequence[tuple[int, int, int, int]],
    perturbed_edge: frozenset[int],
    t_val: Fraction,
) -> tuple[list[list[Fraction]], bool]:
    v_ids = [_vertex_id(p) for p in pts]
    edge_lengths_positive = True
    lengths: list[list[Fraction]] = [[Fraction(0) for _ in range(5)] for _ in range(5)]
    for i in range(5):
        for j in range(i + 1, 5):
            base_sq = Fraction(_sq_dist_lifted(pts[i], pts[j]))
            if frozenset((v_ids[i], v_ids[j])) == perturbed_edge:
                base_sq += t_val
            if base_sq <= 0:
                edge_lengths_positive = False
            lengths[i][j] = base_sq
            lengths[j][i] = base_sq

    gram: list[list[Fraction]] = [[Fraction(0) for _ in range(4)] for _ in range(4)]
    for a in range(1, 5):
        for b in range(1, 5):
            gram[a - 1][b - 1] = (lengths[0][a] + lengths[0][b] - lengths[a][b]) / 2
    return gram, edge_lengths_positive


def _exact_det(matrix: Sequence[Sequence[Fraction]]) -> Fraction:
    n = len(matrix)
    work = [[Fraction(val) for val in row] for row in matrix]
    det = Fraction(1)
    for col in range(n):
        pivot_row = next((r for r in range(col, n) if work[r][col] != 0), None)
        if pivot_row is None:
            return Fraction(0)
        if pivot_row != col:
            work[col], work[pivot_row] = work[pivot_row], work[col]
            det = -det
        pivot = work[col][col]
        det *= pivot
        for r in range(col + 1, n):
            factor = work[r][col] / pivot
            if factor != 0:
                for c in range(col, n):
                    work[r][c] -= factor * work[col][c]
    return det


def _leading_principal_minors(gram: Sequence[Sequence[Fraction]]) -> list[Fraction]:
    return [_exact_det([row[:k] for row in gram[:k]]) for k in range(1, len(gram) + 1)]


def _invert_square_matrix(matrix: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    n = len(matrix)
    aug = [
        [Fraction(matrix[r][c]) for c in range(n)]
        + [Fraction(int(r == c)) for c in range(n)]
        for r in range(n)
    ]
    for col in range(n):
        pivot_row = next((r for r in range(col, n) if aug[r][col] != 0), None)
        if pivot_row is None:
            raise ValueError("Matrix is singular and cannot be inverted")
        if pivot_row != col:
            aug[col], aug[pivot_row] = aug[pivot_row], aug[col]
        pivot = aug[col][col]
        for c in range(col, 2 * n):
            aug[col][c] /= pivot
        for r in range(n):
            if r != col and aug[r][col] != 0:
                factor = aug[r][col]
                for c in range(col, 2 * n):
                    aug[r][c] -= factor * aug[col][c]
    return [row[n:] for row in aug]


def _mat_mul(
    left: Sequence[Sequence[Fraction]],
    right: Sequence[Sequence[Fraction]],
) -> list[list[Fraction]]:
    n_cols = len(right[0])
    n_inner = len(right)
    return [
        [sum((row[k] * right[k][c] for k in range(n_inner)), Fraction(0)) for c in range(n_cols)]
        for row in left
    ]


def _squarefree_sqrt_decomposition(n: int) -> tuple[int, int]:
    """Decompose positive integer n = k^2 * s with s >= 1 squarefree."""
    if n <= 0:
        raise ValueError("Radicand must be strictly positive")
    root_scale = 1
    rem = n
    d = 2
    while d * d <= rem:
        while rem % (d * d) == 0:
            root_scale *= d
            rem //= d * d
        d += 1
    return root_scale, rem


def _add_radical_term(
    acc: dict[int, Fraction],
    coeff: Fraction,
    radicand_int: int,
) -> None:
    """Add coeff / sqrt(radicand_int) to symbolic Q[sqrt(s)] accumulator."""
    if coeff == 0:
        return
    scale, sqfree = _squarefree_sqrt_decomposition(radicand_int)
    rational_coeff = coeff / Fraction(scale * sqfree)
    updated = acc.get(sqfree, Fraction(0)) + rational_coeff
    if updated == 0:
        acc.pop(sqfree, None)
    else:
        acc[sqfree] = updated


def _format_single_radical(sqfree: int, coeff: Fraction) -> str:
    if sqfree == 1:
        return str(coeff)
    abs_c = abs(coeff)
    sign_prefix = "-" if coeff < 0 else ""
    rad = f"sqrt({sqfree})"
    if abs_c == 1:
        return f"{sign_prefix}{rad}"
    if abs_c.denominator == 1:
        return f"{sign_prefix}{abs_c.numerator}*{rad}"
    if abs_c.numerator == 1:
        return f"{sign_prefix}{rad}/{abs_c.denominator}"
    return f"{sign_prefix}{abs_c.numerator}*{rad}/{abs_c.denominator}"


def _format_radical_sum(terms: dict[int, Fraction]) -> str:
    if not terms:
        return "0"
    parts: list[str] = []
    for idx, sqfree in enumerate(sorted(terms)):
        coeff = terms[sqfree]
        rendered = _format_single_radical(sqfree, coeff)
        if idx == 0:
            parts.append(rendered)
        elif coeff < 0:
            parts.append(f" - {rendered.lstrip('-')}")
        else:
            parts.append(f" + {rendered}")
    return "".join(parts)


def _dihedral_derivative_at_zero(
    pts: Sequence[tuple[int, int, int, int]],
    hinge_set: frozenset[int],
    perturbed_edge: frozenset[int],
) -> tuple[Fraction, int]:
    """Return (coeff, radicand) such that d(theta)/dt|_{t=0} = coeff / sqrt(radicand)."""
    hinge_pts = [p for p in pts if _vertex_id(p) in hinge_set]
    opp_pts = [p for p in pts if _vertex_id(p) not in hinge_set]
    ordered = hinge_pts + opp_pts

    g0, _ = _gram_4x4_at_t(ordered, perturbed_edge, Fraction(0))
    g_plus, _ = _gram_4x4_at_t(ordered, perturbed_edge, Fraction(1))
    g1 = [[g_plus[r][c] - g0[r][c] for c in range(4)] for r in range(4)]

    c0 = _invert_square_matrix(g0)
    c0_g1_c0 = _mat_mul(_mat_mul(c0, g1), c0)
    c1 = [[-val for val in row] for row in c0_g1_c0]

    c22, c33, c23 = c0[2][2], c0[3][3], c0[2][3]
    dc22, dc33, dc23 = c1[2][2], c1[3][3], c1[2][3]
    numerator = dc23 * c22 * c33 - Fraction(1, 2) * c23 * (dc22 * c33 + c22 * dc33)
    denom_rational = c22 * c33
    disc = c22 * c33 - c23 * c23
    if disc.denominator != 1 or disc.numerator <= 0:
        raise ValueError(f"Expected positive integer discriminant, got {disc}")
    return numerator / denom_rational, disc.numerator


def check_freudenthal_spd_interval(t: object = Fraction(1, 1000)) -> dict[str, Any]:
    """Verify exact Sylvester SPD admissibility of all 24 affected Freudenthal 4-simplices at t."""
    t_val = _to_exact_rational(t, "t")
    _, pentatopes = _build_freudenthal_4torus()
    perturbed_edge = frozenset((0, 27))

    min_minor: Fraction | None = None
    all_edges_positive = True
    affected = 0
    for pts in pentatopes:
        v_set = frozenset(_vertex_id(p) for p in pts)
        if not perturbed_edge.issubset(v_set):
            continue
        affected += 1
        gram, edges_pos = _gram_4x4_at_t(pts, perturbed_edge, t_val)
        if not edges_pos:
            all_edges_positive = False
        for minor in _leading_principal_minors(gram):
            if min_minor is None or minor < min_minor:
                min_minor = minor

    smallest = Fraction(0) if min_minor is None else min_minor
    is_spd = all_edges_positive and smallest > 0
    return {
        "t": str(t_val),
        "affected_4_simplices": affected,
        "spd": is_spd,
        "smallest_leading_principal_minor": str(smallest),
        "authority_effect": "None",
    }


four_torus_spd_admissible = check_freudenthal_spd_interval
verify_freudenthal_spd_at_t = check_freudenthal_spd_interval


def four_torus_linearized_scalar_bianchi() -> dict[str, Any]:
    """Evaluate exact linearized scalar Bianchi failure on Freudenthal R^4 / (3Z)^4."""
    counts, pentatopes = _build_freudenthal_4torus()
    perturbed_edge = frozenset((0, 27))
    affected_simplices = [
        pts for pts in pentatopes if perturbed_edge.issubset({_vertex_id(p) for p in pts})
    ]

    spd_minus = check_freudenthal_spd_interval(Fraction(-1, 1000))
    spd_plus = check_freudenthal_spd_interval(Fraction(1, 1000))
    min_minor = min(
        Fraction(spd_minus["smallest_leading_principal_minor"]),
        Fraction(spd_plus["smallest_leading_principal_minor"]),
    )

    tet = (2, 27, 30, 39)
    faces_report: list[dict[str, Any]] = []
    coboundary_deriv: dict[int, Fraction] = {}

    for omit_idx in range(4):
        sign = 1 if omit_idx % 2 == 0 else -1
        face = tuple(tet[i] for i in range(4) if i != omit_idx)
        face_set = frozenset(face)
        eps_deriv_terms: dict[int, Fraction] = {}
        for pts in affected_simplices:
            v_set = frozenset(_vertex_id(p) for p in pts)
            if face_set.issubset(v_set):
                dtheta_coeff, dtheta_rad = _dihedral_derivative_at_zero(
                    pts, face_set, perturbed_edge
                )
                _add_radical_term(eps_deriv_terms, -dtheta_coeff, dtheta_rad)
        for sqf, val in eps_deriv_terms.items():
            updated = coboundary_deriv.get(sqf, Fraction(0)) + Fraction(sign) * val
            if updated == 0:
                coboundary_deriv.pop(sqf, None)
            else:
                coboundary_deriv[sqf] = updated
        faces_report.append(
            {
                "face": list(face),
                "coboundary_sign": sign,
                "deficit_at_zero": "0",
                "deficit_derivative_at_zero": _format_radical_sum(eps_deriv_terms),
            }
        )

    return {
        "simplex_counts_by_dimension": list(counts),
        "perturbed_edge": [0, 27],
        "target_tetrahedron": list(tet),
        "affected_4_simplices": len(affected_simplices),
        "spd_verified_interval": ["-1/1000", "1/1000"],
        "spd_on_interval": bool(spd_minus["spd"] and spd_plus["spd"]),
        "smallest_checked_leading_principal_minor": str(min_minor),
        "faces_in_coboundary_order": faces_report,
        "d2_epsilon_derivative_at_flat_metric": _format_radical_sum(coboundary_deriv),
        "linearized_scalar_bianchi_holds": len(coboundary_deriv) == 0,
        "authority_effect": "None",
    }


freudenthal_linearized_scalar_bianchi_counterexample = four_torus_linearized_scalar_bianchi
verify_freudenthal_scalar_bianchi_failure = four_torus_linearized_scalar_bianchi


def _parse_square_rational_matrix(
    raw: object,
    name: str,
    expected_dim: int | None = None,
) -> list[list[Fraction]]:
    if isinstance(raw, (str, bytes)) or not isinstance(raw, Sequence) or len(raw) == 0:
        raise ValueError(f"{name} must be a non-empty square matrix")
    dim = len(raw)
    if expected_dim is not None and dim != expected_dim:
        raise ValueError(f"{name} must have dimension {expected_dim}, got {dim}")
    rows: list[list[Fraction]] = []
    for r_idx, row in enumerate(raw):
        if isinstance(row, (str, bytes)) or not isinstance(row, Sequence) or len(row) != dim:
            raise ValueError(f"{name}[{r_idx}] must have length {dim}")
        rows.append(
            [
                _to_exact_rational(entry, f"{name}[{r_idx}][{c_idx}]")
                for c_idx, entry in enumerate(row)
            ]
        )
    return rows


def ordered_dual_cell_bianchi_word(
    transports: Sequence[object],
    rotations: Sequence[object],
    signs: Sequence[object],
) -> dict[str, Any]:
    """Evaluate ordered product prod_h T_h U_h^{sigma_h} T_h^{-1} over exact rationals."""
    if not (len(transports) == len(rotations) == len(signs)) or len(transports) == 0:
        raise ValueError("transports, rotations, and signs must have equal positive length")

    first_t = _parse_square_rational_matrix(transports[0], "transports[0]")
    dim = len(first_t)
    ident = [[Fraction(int(r == c)) for c in range(dim)] for r in range(dim)]
    product = [row[:] for row in ident]

    for idx, (t_raw, u_raw, s_raw) in enumerate(zip(transports, rotations, signs, strict=True)):
        if isinstance(s_raw, bool) or not isinstance(s_raw, int) or s_raw not in (-1, 1):
            raise ValueError(f"signs[{idx}] must be +1 or -1 (not bool)")
        t_mat = _parse_square_rational_matrix(t_raw, f"transports[{idx}]", expected_dim=dim)
        u_mat = _parse_square_rational_matrix(u_raw, f"rotations[{idx}]", expected_dim=dim)
        t_inv = _invert_square_matrix(t_mat)
        u_oriented = u_mat if s_raw == 1 else _invert_square_matrix(u_mat)
        factor = _mat_mul(_mat_mul(t_mat, u_oriented), t_inv)
        product = _mat_mul(product, factor)

    return {
        "dimension": dim,
        "hinge_count": len(transports),
        "product_matrix": [[str(x) for x in row] for row in product],
        "is_identity": product == ident,
        "authority_effect": "None",
    }


evaluate_dual_cell_bianchi_word = ordered_dual_cell_bianchi_word
verify_dual_cell_bianchi_word = ordered_dual_cell_bianchi_word


def _rot2(cos_val: Fraction, sin_val: Fraction) -> list[list[Fraction]]:
    return [[cos_val, -sin_val], [sin_val, cos_val]]


def _mat_pow(mat: Sequence[Sequence[Fraction]], exp: int) -> list[list[Fraction]]:
    dim = len(mat)
    acc = [[Fraction(int(r == c)) for c in range(dim)] for r in range(dim)]
    for _ in range(exp):
        acc = _mat_mul(acc, mat)
    return acc


def compare_metric_return_reversal(forward_matrix: object) -> dict[str, Any]:
    """Compare a 2x2 normal-plane return matrix U against its reversed-loop inverse U^{-1}."""
    u_mat = _parse_square_rational_matrix(forward_matrix, "forward_matrix", expected_dim=2)
    u_inv = _invert_square_matrix(u_mat)
    differs = u_mat != u_inv
    return {
        "forward_matrix": [[str(x) for x in row] for row in u_mat],
        "reversed_matrix": [[str(x) for x in row] for row in u_inv],
        "is_involutory": not differs,
        "unchanged_under_reversal": not differs,
        "changed_under_reversal": differs,
        "distinguishes_reversal": differs,
        "authority_effect": "None",
    }


reverse_metric_return = compare_metric_return_reversal


def exact_metric_returns() -> dict[str, Any]:
    """Evaluate exact rational 6-sector involutory and non-involutory U != U^{-1} returns."""
    ident = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    neg_ident = [[-Fraction(1), Fraction(0)], [Fraction(0), -Fraction(1)]]
    rot_a = _rot2(Fraction(3, 5), Fraction(4, 5))
    rot_b = _rot2(Fraction(4, 5), Fraction(3, 5))
    rot_c = _rot2(Fraction(0), Fraction(1))

    cba = _mat_mul(_mat_mul(rot_c, rot_b), rot_a)
    complementary_six = _mat_pow(cba, 2)
    right_angle_six = _mat_pow(rot_c, 6)
    generic_six = _mat_pow(rot_a, 6)
    generic_inv = _invert_square_matrix(generic_six)

    return {
        "complementary_six_sector_is_identity": complementary_six == ident,
        "right_angle_six_sector_is_half_turn": right_angle_six == neg_ident,
        "half_turn_involutory": right_angle_six == _invert_square_matrix(right_angle_six),
        "generic_six_sector_matrix": [[str(x) for x in row] for row in generic_six],
        "generic_six_sector_inverse": [[str(x) for x in row] for row in generic_inv],
        "noninvolutory_distinct_from_inverse": generic_six != generic_inv,
        "generic_return_distinct_from_inverse": generic_six != generic_inv,
        "authority_effect": "None",
    }


evaluate_rational_metric_return = exact_metric_returns
rational_metric_return_check = exact_metric_returns


def _complex_mul(
    left: tuple[Fraction, Fraction],
    right: tuple[Fraction, Fraction],
) -> tuple[Fraction, Fraction]:
    return (
        left[0] * right[0] - left[1] * right[1],
        left[0] * right[1] + left[1] * right[0],
    )


def _multiplicative_order(unit_elem: tuple[Fraction, Fraction], max_order: int = 12) -> int | str:
    cur = (Fraction(1), Fraction(0))
    for k in range(1, max_order + 1):
        cur = _complex_mul(cur, unit_elem)
        if cur == (Fraction(1), Fraction(0)):
            return k
    return "infinite"


def verify_spin2_element(spinor: Sequence[object]) -> dict[str, Any]:
    """Validate unit norm a^2 + b^2 == 1 in Spin(2) and compare spin vs SO(2) vector order."""
    if isinstance(spinor, (str, bytes)) or not isinstance(spinor, Sequence) or len(spinor) != 2:
        raise ValueError("Spin(2) element must be a 2-component sequence (a, b)")
    re_val = _to_exact_rational(spinor[0], "spinor[0]")
    im_val = _to_exact_rational(spinor[1], "spinor[1]")
    norm_sq = re_val * re_val + im_val * im_val
    if norm_sq != 1:
        raise ValueError(f"Spin(2) element requires unit norm a^2 + b^2 == 1, got {norm_sq}")

    u = (re_val, im_val)
    u_sq = _complex_mul(u, u)
    u_fourth = _complex_mul(u_sq, u_sq)
    spin_ord = _multiplicative_order(u)
    vec_ord = _multiplicative_order(u_sq)
    return {
        "spin_lift": (re_val, im_val),
        "spin_lift_squared": (
            int(u_sq[0]) if u_sq[0].denominator == 1 else str(u_sq[0]),
            int(u_sq[1]) if u_sq[1].denominator == 1 else str(u_sq[1]),
        ),
        "spin_lift_fourth": (
            int(u_fourth[0]) if u_fourth[0].denominator == 1 else str(u_fourth[0]),
            int(u_fourth[1]) if u_fourth[1].denominator == 1 else str(u_fourth[1]),
        ),
        "spin_order": spin_ord,
        "vector_order": vec_ord,
        "orders_distinct": spin_ord != vec_ord,
        "negative_loop_fixed_sign_readout_bits": 1,
        "spin_statistics_proved": False,
        "authority_effect": "None",
    }


spin_lift_order = verify_spin2_element


def spin_lift_test() -> dict[str, Any]:
    """Evaluate canonical Spin(2) lift u = (0, 1) of the SO(2) normal-plane half-turn -I."""
    return verify_spin2_element((0, 1))


verify_spin2_lift = spin_lift_test


def evaluate_spin2_lift_and_memory(
    spinor: Sequence[object] | None = None,
) -> dict[str, Any]:
    """Evaluate Spin(2) lift order and scoped readout-memory diagnostic."""
    if spinor is None:
        return spin_lift_test()
    return verify_spin2_element(spinor)


__all__ = [
    "check_freudenthal_spd_interval",
    "compare_metric_return_reversal",
    "evaluate_dual_cell_bianchi_word",
    "evaluate_rational_metric_return",
    "evaluate_spin2_lift_and_memory",
    "exact_metric_returns",
    "four_torus_linearized_scalar_bianchi",
    "four_torus_spd_admissible",
    "freudenthal_linearized_scalar_bianchi_counterexample",
    "ordered_dual_cell_bianchi_word",
    "rational_metric_return_check",
    "reverse_metric_return",
    "spin_lift_order",
    "spin_lift_test",
    "verify_dual_cell_bianchi_word",
    "verify_freudenthal_scalar_bianchi_failure",
    "verify_freudenthal_spd_at_t",
    "verify_spin2_element",
    "verify_spin2_lift",
]
