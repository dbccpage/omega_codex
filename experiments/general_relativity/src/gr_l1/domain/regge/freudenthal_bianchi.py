"""Exact Freudenthal 4-torus linearized scalar Bianchi counterexample and dual-cell word.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Sequence
from fractions import Fraction
from itertools import combinations, permutations, product

import sympy as sp

from gr_l1.domain.result import DomainError, Err, Ok, Result

_PERTURBED_ORIGIN = (0, 0, 0, 0)
_PERTURBED_NEXT = (1, 0, 0, 0)
_TARGET_TETRAHEDRON: tuple[int, int, int, int] = (2, 27, 30, 39)
_FREUDENTHAL_PROJ = sp.Matrix([[-1] * 4] + sp.eye(4).tolist())


def _parse_exact_rational(value: object, label: str) -> Result[Fraction, DomainError]:
    if isinstance(value, bool):
        return Err(
            DomainError("BOOL_NOT_ALLOWED", f"{label} must be an exact rational, not bool"),
            refusal=True,
        )
    if isinstance(value, float):
        return Err(
            DomainError("FLOAT_NOT_ALLOWED", f"{label} must be exact rational, not float"),
            refusal=True,
        )
    if isinstance(value, (int, Fraction)):
        return Ok(Fraction(value))
    if isinstance(value, str):
        try:
            return Ok(Fraction(value))
        except ValueError:
            return Err(
                DomainError("INVALID_RATIONAL", f"Cannot parse {label} as Fraction: {value!r}"),
                refusal=True,
            )
    return Err(
        DomainError("INVALID_RATIONAL", f"{label} has unsupported type {type(value).__name__}"),
        refusal=True,
    )


def _build_freudenthal_4torus(
    n: int = 3,
) -> tuple[
    list[tuple[int, int, int, int]],
    dict[tuple[int, int, int, int], int],
    list[tuple[int, int, int, int, int]],
    Counter[tuple[int, int, int, int]],
    tuple[int, int],
    list[int],
]:
    vertices: list[tuple[int, int, int, int]] = [
        (a, b, c, d) for a, b, c, d in product(range(n), repeat=4)
    ]
    ids: dict[tuple[int, int, int, int], int] = {v: i for i, v in enumerate(vertices)}
    cell_set: set[tuple[int, int, int, int, int]] = set()
    for x in vertices:
        for perm in permutations(range(4)):
            q = list(x)
            cell = [ids[x]]
            for j in perm:
                q = q.copy()
                q[j] = (q[j] + 1) % n
                cell.append(ids[(q[0], q[1], q[2], q[3])])
            s = sorted(cell)
            cell_set.add((s[0], s[1], s[2], s[3], s[4]))
    cells = sorted(cell_set)
    incidence: Counter[tuple[int, int, int, int]] = Counter(
        (t[0], t[1], t[2], t[3]) for c in cells for t in combinations(c, 4)
    )
    edges = {e for c in cells for e in combinations(c, 2)}
    triangles = {tri for c in cells for tri in combinations(c, 3)}
    counts = [len(vertices), len(edges), len(triangles), len(incidence), len(cells)]
    u0, u1 = ids[_PERTURBED_ORIGIN], ids[_PERTURBED_NEXT]
    perturbed_edge = (min(u0, u1), max(u0, u1))
    return vertices, ids, cells, incidence, perturbed_edge, counts


def _torus_sq_dist(
    a: int, b: int, vertices: Sequence[tuple[int, int, int, int]], n: int = 3
) -> int:
    return sum(
        min(abs(x - y), n - abs(x - y)) ** 2
        for x, y in zip(vertices[a], vertices[b], strict=True)
    )


def _freudenthal_gram_pair(
    cell: tuple[int, int, int, int, int],
    vertices: Sequence[tuple[int, int, int, int]],
    perturbed_edge: tuple[int, int],
) -> tuple[sp.Matrix, sp.Matrix]:
    def ds(u: int, v: int) -> int:
        return int((min(u, v), max(u, v)) == perturbed_edge)

    gram = sp.Matrix(
        4,
        4,
        lambda i, j: sp.Rational(
            _torus_sq_dist(cell[0], cell[i + 1], vertices)
            + _torus_sq_dist(cell[0], cell[j + 1], vertices)
            - _torus_sq_dist(cell[i + 1], cell[j + 1], vertices),
            2,
        ),
    )
    d_gram = sp.Matrix(
        4,
        4,
        lambda i, j: sp.Rational(
            ds(cell[0], cell[i + 1]) + ds(cell[0], cell[j + 1]) - ds(cell[i + 1], cell[j + 1]),
            2,
        ),
    )
    return gram, d_gram


def check_freudenthal_spd_interval(t: object) -> Result[dict[str, object], DomainError]:
    """Verify leading principal minors of perturbed Freudenthal 4-simplices stay SPD at ``t``."""
    t_res = _parse_exact_rational(t, "t")
    if isinstance(t_res, Err):
        return t_res
    t_sym = sp.Rational(t_res.value.numerator, t_res.value.denominator)
    vertices, _, cells, _, perturbed_edge, _ = _build_freudenthal_4torus()
    affected = [c for c in cells if set(perturbed_edge) <= set(c)]
    minors: list[sp.Rational] = []
    for cell in affected:
        gram, d_gram = _freudenthal_gram_pair(cell, vertices, perturbed_edge)
        gram_t = gram + t_sym * d_gram
        for k in range(1, 5):
            minor = gram_t[:k, :k].det()
            if minor <= 0:
                return Err(
                    DomainError(
                        "FREUDENTHAL_NON_SPD",
                        f"Non-positive principal minor k={k} ({minor}) at t={t_res.value}",
                    ),
                    refusal=True,
                )
            minors.append(minor)
    smallest = min(minors)
    return Ok(
        {
            "spd": True,
            "t": str(t_res.value),
            "affected_4_simplices": len(affected),
            "smallest_leading_principal_minor": str(smallest),
            "authority_effect": "None",
        }
    )


def _dihedral_angle_and_derivative(
    cell: tuple[int, int, int, int, int],
    tri: tuple[int, ...],
    vertices: Sequence[tuple[int, int, int, int]],
    perturbed_edge: tuple[int, int],
) -> tuple[sp.Expr, sp.Expr]:
    gram, d_gram = _freudenthal_gram_pair(cell, vertices, perturbed_edge)
    gram_inv = gram.inv()
    h_mat = _FREUDENTHAL_PROJ * gram_inv * _FREUDENTHAL_PROJ.T
    dh_mat = -_FREUDENTHAL_PROJ * gram_inv * d_gram * gram_inv * _FREUDENTHAL_PROJ.T
    i, j = [idx for idx, v in enumerate(cell) if v not in tri]
    a_val, b_val, h_val = h_mat[i, i], h_mat[j, j], h_mat[i, j]
    cosine = -h_val / sp.sqrt(a_val * b_val)
    d_cosine = -dh_mat[i, j] / sp.sqrt(a_val * b_val) + h_val * (
        dh_mat[i, i] * b_val + a_val * dh_mat[j, j]
    ) / (2 * (a_val * b_val) ** sp.Rational(3, 2))
    return sp.acos(cosine), sp.simplify(-d_cosine / sp.sqrt(1 - cosine**2))


def four_torus_linearized_scalar_bianchi() -> dict[str, object]:
    """Compute exact linearized scalar Bianchi failure 1 + sqrt(3)/2 on R^4/(3Z)^4."""
    vertices, _, cells, incidence, perturbed_edge, counts = _build_freudenthal_4torus()
    if set(incidence.values()) != {2}:
        raise RuntimeError("Freudenthal 4-torus tetrahedron incidence must equal 2 everywhere")
    if _TARGET_TETRAHEDRON not in incidence:
        raise RuntimeError("Target tetrahedron missing from Freudenthal 4-torus")

    end_minors: list[Fraction] = []
    for t_end in (Fraction(-1, 1000), Fraction(1, 1000)):
        spd_res = check_freudenthal_spd_interval(t_end)
        if isinstance(spd_res, Err):
            raise RuntimeError(spd_res.error.message)
        end_minors.append(Fraction(str(spd_res.value["smallest_leading_principal_minor"])))

    face_receipts: list[dict[str, object]] = []
    derivatives: list[sp.Expr] = []
    for j in range(4):
        tri = _TARGET_TETRAHEDRON[:j] + _TARGET_TETRAHEDRON[j + 1 :]
        star = [c for c in cells if set(tri) <= set(c)]
        angles, dangles = zip(
            *(_dihedral_angle_and_derivative(c, tri, vertices, perturbed_edge) for c in star),
            strict=True,
        )
        base = sp.simplify(2 * sp.pi - sum(angles))
        deriv = sp.simplify(-sum(dangles))
        if base != 0:
            raise RuntimeError(f"Expected flat deficit 0 on {tri}, got {base}")
        derivatives.append(deriv)
        face_receipts.append(
            {
                "triangle_ids": tri,
                "incident_simplices": len(star),
                "deficit_at_zero": str(base),
                "deficit_derivative": str(deriv),
            }
        )

    total_deriv = sp.simplify(sum((-1) ** j * x for j, x in enumerate(derivatives)))
    if total_deriv != 1 + sp.sqrt(3) / 2:
        raise RuntimeError(f"Expected 1 + sqrt(3)/2, got {total_deriv}")
    affected_count = sum(1 for c in cells if set(perturbed_edge) <= set(c))
    return {
        "status": "CHECKED_EXACT_SYMBOLIC",
        "triangulation": "Freudenthal R^4/(3 Z)^4",
        "simplex_counts_by_dimension": counts,
        "perturbed_squared_edge": [vertices[v] for v in perturbed_edge],
        "target_tetrahedron_ids": _TARGET_TETRAHEDRON,
        "target_coordinates": [vertices[v] for v in _TARGET_TETRAHEDRON],
        "faces_in_coboundary_order": face_receipts,
        "d2_epsilon_derivative_at_flat_metric": str(total_deriv),
        "affected_4_simplices": affected_count,
        "SPD_interval": "-1/1000 <= t <= 1/1000",
        "smallest_checked_leading_principal_minor": str(min(end_minors)),
        "meaning": (
            "Scalar d2 epsilon fails already to first order; this does not violate "
            "the correctly typed bivector-valued Bianchi identity."
        ),
        "authority_effect": "None",
    }


def _parse_square_matrix(
    raw: Sequence[Sequence[object]], expected_dim: int | None, label: str
) -> Result[list[list[Fraction]], DomainError]:
    n = len(raw)
    if n == 0 or (expected_dim is not None and n != expected_dim):
        return Err(
            DomainError("INVALID_MATRIX_SHAPE", f"{label} has invalid dimension {n}"),
            refusal=True,
        )
    out: list[list[Fraction]] = []
    for r_idx, row in enumerate(raw):
        if len(row) != n:
            return Err(
                DomainError("NON_SQUARE_MATRIX", f"{label} row {r_idx} is not square"),
                refusal=True,
            )
        parsed_row: list[Fraction] = []
        for c_idx, val in enumerate(row):
            item_res = _parse_exact_rational(val, f"{label}[{r_idx}][{c_idx}]")
            if isinstance(item_res, Err):
                return item_res
            parsed_row.append(item_res.value)
        out.append(parsed_row)
    return Ok(out)


def _mat_mul_q(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return [
        [
            sum((x * y for x, y in zip(row, col, strict=True)), Fraction(0))
            for col in zip(*b, strict=True)
        ]
        for row in a
    ]


def _mat_transpose_q(a: list[list[Fraction]]) -> list[list[Fraction]]:
    return [list(col) for col in zip(*a, strict=True)]


def _is_orthogonal_q(a: list[list[Fraction]]) -> bool:
    n = len(a)
    ident = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    return _mat_mul_q(_mat_transpose_q(a), a) == ident


def ordered_dual_cell_bianchi_word(
    transports: Sequence[Sequence[Sequence[object]]],
    rotations: Sequence[Sequence[Sequence[object]]],
    signs: Sequence[object],
) -> Result[dict[str, object], DomainError]:
    """Evaluate exact ordered dual-cell Bianchi product prod_h T_h U_h^{sigma_h} T_h^{-1}."""
    if len(transports) == 0 or not (len(transports) == len(rotations) == len(signs)):
        return Err(
            DomainError(
                "MISMATCHED_HINGE_WORD_LENGTHS",
                "transports, rotations, and signs must be non-empty and equal length",
            ),
            refusal=True,
        )
    dim: int | None = None
    acc: list[list[Fraction]] | None = None
    for idx, (t_raw, u_raw, sign_raw) in enumerate(
        zip(transports, rotations, signs, strict=True)
    ):
        if isinstance(sign_raw, bool) or sign_raw not in (-1, 1):
            return Err(
                DomainError("INVALID_SIGN", f"signs[{idx}] must be +1 or -1"),
                refusal=True,
            )
        t_res = _parse_square_matrix(t_raw, dim, f"transports[{idx}]")
        if isinstance(t_res, Err):
            return t_res
        dim = len(t_res.value)
        u_res = _parse_square_matrix(u_raw, dim, f"rotations[{idx}]")
        if isinstance(u_res, Err):
            return u_res
        t_mat, u_mat = t_res.value, u_res.value
        if not _is_orthogonal_q(t_mat) or not _is_orthogonal_q(u_mat):
            return Err(
                DomainError(
                    "NON_ORTHOGONAL_FACTOR",
                    f"Hinge factor {idx} transport or rotation is not orthogonal",
                ),
                refusal=True,
            )
        u_pow = u_mat if sign_raw == 1 else _mat_transpose_q(u_mat)
        term = _mat_mul_q(_mat_mul_q(t_mat, u_pow), _mat_transpose_q(t_mat))
        acc = term if acc is None else _mat_mul_q(acc, term)

    if dim is None or acc is None:
        return Err(
            DomainError("EMPTY_HINGE_WORD", "No hinge factors evaluated"),
            refusal=True,
        )
    ident = [[Fraction(int(i == j)) for j in range(dim)] for i in range(dim)]
    return Ok(
        {
            "is_identity": acc == ident,
            "product": [[str(x) for x in row] for row in acc],
            "dimension": dim,
            "hinge_count": len(signs),
            "authority_effect": "None",
        }
    )


__all__ = [
    "check_freudenthal_spd_interval",
    "four_torus_linearized_scalar_bianchi",
    "ordered_dual_cell_bianchi_word",
]
