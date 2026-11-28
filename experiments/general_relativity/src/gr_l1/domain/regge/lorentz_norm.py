"""Exact rational frame-dependence and Lorentz Ad-invariant homogeneous norm no-go.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from gr_l1.domain.result import DomainError, Err, Ok, Result


def _parse_rational(value: object, label: str) -> Result[Fraction, DomainError]:
    if isinstance(value, bool):
        return Err(
            DomainError("BOOL_NOT_ALLOWED", f"{label} cannot be bool"),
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


def _matmul(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return [
        [
            sum((x * y for x, y in zip(row, col, strict=True)), Fraction(0))
            for col in zip(*b, strict=True)
        ]
        for row in a
    ]


def _transpose(a: list[list[Fraction]]) -> list[list[Fraction]]:
    return [list(col) for col in zip(*a, strict=True)]


def _add(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[x + y for x, y in zip(ar, br, strict=True)] for ar, br in zip(a, b, strict=True)]


def _scale(a: list[list[Fraction]], s: Fraction) -> list[list[Fraction]]:
    return [[s * x for x in row] for row in a]


def _diagonal(entries: Sequence[Fraction]) -> list[list[Fraction]]:
    return [
        [entries[i] if i == j else Fraction(0) for j in range(len(entries))]
        for i in range(len(entries))
    ]


def _embed(a: list[list[Fraction]], final_diag: Fraction) -> list[list[Fraction]]:
    return [row + [Fraction(0)] for row in a] + [[Fraction(0)] * len(a) + [final_diag]]


def _is_zero(a: Sequence[Sequence[Fraction]]) -> bool:
    return all(x == 0 for row in a for x in row)


def _det_3x3(m: Sequence[Sequence[Fraction]]) -> Fraction:
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def verify_so3_frame_matrix(
    q_raw: Sequence[Sequence[object]],
) -> Result[dict[str, object], DomainError]:
    """Validate an exact rational 3x3 SO(3) matrix (orthogonal and determinant +1)."""
    if len(q_raw) != 3 or any(len(row) != 3 for row in q_raw):
        return Err(
            DomainError("INVALID_SO3_SHAPE", "SO(3) matrix must be 3x3"),
            refusal=True,
        )
    q: list[list[Fraction]] = []
    for r_idx, row in enumerate(q_raw):
        parsed: list[Fraction] = []
        for c_idx, item in enumerate(row):
            res = _parse_rational(item, f"Q[{r_idx}][{c_idx}]")
            if isinstance(res, Err):
                return res
            parsed.append(res.value)
        q.append(parsed)
    ident = _diagonal([Fraction(1), Fraction(1), Fraction(1)])
    if _matmul(_transpose(q), q) != ident:
        return Err(
            DomainError("NON_ORTHOGONAL_SO3", "Matrix Q satisfies Q^T Q != I_3"),
            refusal=True,
        )
    det = _det_3x3(q)
    if det != 1:
        return Err(
            DomainError("IMPROPER_SO3_DET", f"Expected det(Q) == 1, got {det}"),
            refusal=True,
        )
    return Ok(
        {
            "is_so3": True,
            "determinant": "1",
            "matrix": [[str(x) for x in row] for row in q],
            "authority_effect": "None",
        }
    )


def lorentz_boost_matrix(
    t: object, dimension: int = 3
) -> Result[list[list[Fraction]], DomainError]:
    """Construct exact rational null-frame boost diag(t, 1, 1/t[, 1]) for t > 0."""
    if isinstance(dimension, bool) or not isinstance(dimension, int) or dimension < 3:
        return Err(
            DomainError("INVALID_DIMENSION", "dimension must be an integer >= 3"),
            refusal=True,
        )
    t_res = _parse_rational(t, "t")
    if isinstance(t_res, Err):
        return t_res
    t_val = t_res.value
    if t_val <= 0:
        return Err(
            DomainError("NONPOSITIVE_BOOST", f"Boost parameter t must be > 0, got {t_val}"),
            refusal=True,
        )
    entries = [t_val, Fraction(1), Fraction(1) / t_val] + [Fraction(1)] * (dimension - 3)
    return Ok(_diagonal(entries))


def frame_dependence_of_entrywise_l1() -> dict[str, object]:
    """Demonstrate that SO(3) rotation alters raw matrix-entry L1 (2 -> 14/5) vs Frobenius 2."""
    a_mat = [
        [Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]
    q_mat = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(3, 5), Fraction(-4, 5)],
        [Fraction(0), Fraction(4, 5), Fraction(3, 5)],
    ]
    so3_chk = verify_so3_frame_matrix(q_mat)
    if isinstance(so3_chk, Err):
        raise RuntimeError(so3_chk.error.message)
    b_mat = _matmul(_matmul(q_mat, a_mat), _transpose(q_mat))
    l1_before = sum((abs(x) for row in a_mat for x in row), Fraction(0))
    l1_after = sum((abs(x) for row in b_mat for x in row), Fraction(0))
    frob_a = sum((x * x for row in a_mat for x in row), Fraction(0))
    frob_b = sum((x * x for row in b_mat for x in row), Fraction(0))
    if l1_before != 2 or l1_after != Fraction(14, 5) or frob_a != 2 or frob_b != 2:
        raise RuntimeError("Unexpected SO(3) entrywise L1 rotation witness")
    return {
        "status": "CHECKED_EXACT",
        "entrywise_l1_before": str(l1_before),
        "entrywise_l1_after_frame_rotation": str(l1_after),
        "Frobenius_squared_both": str(frob_a),
        "meaning": (
            "L1 over cells and a frame-invariant inner norm are different choices; "
            "raw matrix-entry L1 is frame dependent."
        ),
        "authority_effect": "None",
    }


def _check_lorentz_dimension(
    eta: list[list[Fraction]], generator: list[list[Fraction]]
) -> dict[str, object]:
    dim = len(eta)
    if _is_zero(generator) or not _is_zero(
        _add(_matmul(_transpose(generator), eta), _matmul(eta, generator))
    ):
        raise RuntimeError("Generator is zero or not eta-skew")
    n2 = _matmul(generator, generator)
    if _is_zero(n2) or not _is_zero(_matmul(n2, generator)):
        raise RuntimeError("Generator does not have nilpotency index 3")

    rows: list[dict[str, object]] = []
    for t in (Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(4)):
        boost_res = lorentz_boost_matrix(t, dimension=dim)
        inv_res = lorentz_boost_matrix(Fraction(1) / t, dimension=dim)
        if isinstance(boost_res, Err) or isinstance(inv_res, Err):
            raise RuntimeError("Boost construction unexpectedly failed")
        boost, inverse = boost_res.value, inv_res.value
        metric_ok = _matmul(_matmul(_transpose(boost), eta), boost) == eta
        transformed = _matmul(_matmul(boost, generator), inverse)
        orbit_scaled = transformed == _scale(generator, t)
        det = Fraction(1)
        for i in range(dim):
            det *= boost[i][i]
        if not (metric_ok and orbit_scaled and det == 1):
            raise RuntimeError(f"Boost scaling invariant failed at t={t}")
        coord_l1 = sum((abs(x) for row in transformed for x in row), Fraction(0))
        rows.append(
            {
                "t": str(t),
                "metric_preserved": metric_ok,
                "determinant": str(det),
                "Ad_B_N_equals_t_N": orbit_scaled,
                "coordinate_l1": str(coord_l1),
            }
        )
    return {
        "dimension": dim,
        "eta": [[str(x) for x in row] for row in eta],
        "nonzero_generator": [[str(x) for x in row] for row in generator],
        "eta_skew": True,
        "nilpotency_index": 3,
        "exact_boost_cases": rows,
        "identity_component_reason": (
            "B(t)=diag(t,1,t^-1[,1]), t>0, is a continuous path from the identity."
        ),
    }


def lorentz_homogeneous_norm_witness() -> dict[str, object]:
    """Build exact 3D/4D rational witnesses against positive homogeneous Ad-invariant norms."""
    eta3 = [
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
    ]
    null_gen3 = [
        [Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]
    eta4 = _embed(eta3, Fraction(1))
    null_gen4 = _embed(null_gen3, Fraction(0))
    dims = [_check_lorentz_dimension(eta3, null_gen3), _check_lorentz_dimension(eta4, null_gen4)]
    return {
        "suite": "lorentz_homogeneous_norm_no_go",
        "status": "CHECKED_EXACT_WITNESS",
        "arithmetic": "rational",
        "checks_passed": len(dims),
        "dimensions": dims,
        "theorem": (
            "No finite-valued f:so(1,3)->[0,infinity) can simultaneously be positive "
            "homogeneous, Ad-invariant under SO+(1,3), and zero-separating."
        ),
        "authority_effect": "None",
    }


def validate_lorentz_norm_contract(
    *,
    coefficients: str,
    frame_change: str,
    zero_separation: bool,
    homogeneity: object,
    frame_behavior: str,
) -> Result[dict[str, object], DomainError]:
    """Refuse incompatible Ad-invariant + homogeneous + separating Lorentz norm triad."""
    if not isinstance(zero_separation, bool):
        return Err(
            DomainError("INVALID_CONTRACT_ARG", "zero_separation must be bool"),
            refusal=True,
        )
    hom_res = _parse_rational(homogeneity, "homogeneity")
    if isinstance(hom_res, Err):
        return hom_res
    if (
        coefficients == "lorentz_lie_algebra"
        and frame_change == "conjugation"
        and zero_separation
        and hom_res.value == 1
        and frame_behavior == "invariant"
    ):
        return Err(
            DomainError(
                "INCOMPATIBLE_LORENTZ_NORM_TRIAD",
                "Conjugation Ad-invariance, positive homogeneity, and zero-separation "
                "cannot simultaneously hold on so(1,3).",
            ),
            refusal=True,
        )
    return Ok(
        {
            "admitted": True,
            "coefficients": coefficients,
            "frame_change": frame_change,
            "zero_separation": zero_separation,
            "homogeneity": str(hom_res.value),
            "frame_behavior": frame_behavior,
            "authority_effect": "None",
        }
    )


__all__ = [
    "frame_dependence_of_entrywise_l1",
    "lorentz_boost_matrix",
    "lorentz_homogeneous_norm_witness",
    "validate_lorentz_norm_contract",
    "verify_so3_frame_matrix",
]
