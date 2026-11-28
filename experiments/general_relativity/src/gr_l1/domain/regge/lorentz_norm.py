"""Exact SO(3) frame-dependence witness and Lorentz homogeneous norm no-go contract.

Pure Python standard library plus ``gr_l1.domain.result``.
AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction
from typing import Any

from gr_l1.domain.result import DomainError, Err, Ok, Result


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


def _mat_transpose(mat: Sequence[Sequence[Fraction]]) -> list[list[Fraction]]:
    dim = len(mat)
    return [[mat[r][c] for r in range(dim)] for c in range(dim)]


def _det_3x3(m: Sequence[Sequence[Fraction]]) -> Fraction:
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def verify_so3_frame_matrix(matrix: object) -> bool:
    """Validate that a 3x3 exact rational matrix satisfies Q^T Q == I_3 and det(Q) == +1."""
    if isinstance(matrix, (str, bytes)) or not isinstance(matrix, Sequence) or len(matrix) != 3:
        raise ValueError("SO(3) frame matrix must be a 3x3 sequence")
    q: list[list[Fraction]] = []
    for r_idx, row in enumerate(matrix):
        if isinstance(row, (str, bytes)) or not isinstance(row, Sequence) or len(row) != 3:
            raise ValueError(f"SO(3) row {r_idx} must have length 3")
        q.append([_to_exact_rational(val, f"q[{r_idx}][{c_idx}]") for c_idx, val in enumerate(row)])

    ident = [[Fraction(int(r == c)) for c in range(3)] for r in range(3)]
    qt_q = _mat_mul(_mat_transpose(q), q)
    if qt_q != ident:
        raise ValueError("Matrix is not orthogonal: Q^T Q != I_3")
    det = _det_3x3(q)
    if det != 1:
        raise ValueError(f"Matrix is improper orthogonal: det(Q) == {det} != +1")
    return True


validate_so3_frame_matrix = verify_so3_frame_matrix


def frame_dependence_of_entrywise_l1() -> dict[str, Any]:
    """Demonstrate SO(3) frame dependence of entrywise l^1 on so(3): 2 vs 14/5."""
    gen_a = [
        [Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]
    rot_q = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(3, 5), Fraction(-4, 5)],
        [Fraction(0), Fraction(4, 5), Fraction(3, 5)],
    ]
    verify_so3_frame_matrix(rot_q)
    rotated = _mat_mul(_mat_mul(rot_q, gen_a), _mat_transpose(rot_q))

    l1_before = sum((abs(x) for row in gen_a for x in row), Fraction(0))
    l1_after = sum((abs(x) for row in rotated for x in row), Fraction(0))
    frob_before = sum((x * x for row in gen_a for x in row), Fraction(0))
    frob_after = sum((x * x for row in rotated for x in row), Fraction(0))
    if frob_before != frob_after:
        raise ValueError("Internal Frobenius invariance check failed")

    return {
        "entrywise_l1_before": str(l1_before),
        "entrywise_l1_after_frame_rotation": str(l1_after),
        "Frobenius_squared_both": str(frob_before),
        "entrywise_l1_is_so3_invariant": l1_before == l1_after,
        "rotated_generator": [[str(x) for x in row] for row in rotated],
        "authority_effect": "None",
    }


evaluate_so3_frame_l1_dependence = frame_dependence_of_entrywise_l1


def lorentz_boost_matrix(t: object, dimension: int = 4) -> list[list[Fraction]]:
    """Construct exact null-basis Lorentz boost diag(t, 1, 1/t[, 1]) for strictly positive t."""
    if isinstance(dimension, bool) or dimension not in (3, 4):
        raise ValueError("dimension must be 3 or 4 (not bool)")
    t_val = _to_exact_rational(t, "t")
    if t_val <= 0:
        raise ValueError(f"Boost scale parameter t must be > 0, got {t_val}")
    diag = [t_val, Fraction(1), Fraction(1) / t_val]
    if dimension == 4:
        diag.append(Fraction(1))
    dim = len(diag)
    return [[diag[r] if r == c else Fraction(0) for c in range(dim)] for r in range(dim)]


evaluate_lorentz_boost = lorentz_boost_matrix


def _null_basis_metric_and_nilpotent(
    dimension: int,
) -> tuple[list[list[Fraction]], list[list[Fraction]]]:
    eta_3 = [
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
    ]
    nil_3 = [
        [Fraction(0), Fraction(-1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]
    if dimension == 3:
        return eta_3, nil_3
    eta_4 = [row + [Fraction(0)] for row in eta_3] + [
        [Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    ]
    nil_4 = [row + [Fraction(0)] for row in nil_3] + [
        [Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    ]
    return eta_4, nil_4


def _nilpotency_index(mat: Sequence[Sequence[Fraction]], max_pow: int = 5) -> int:
    dim = len(mat)
    zero = [[Fraction(0) for _ in range(dim)] for _ in range(dim)]
    cur = [[Fraction(x) for x in row] for row in mat]
    for k in range(1, max_pow + 1):
        if cur == zero:
            return k
        cur = _mat_mul(cur, mat)
    raise ValueError("Matrix is not nilpotent within bound")


def lorentz_homogeneous_norm_witness() -> dict[str, Any]:
    """Verify exact (2,1) and (3,1) null-basis witnesses B(t) N B(t)^{-1} == t N."""
    boost_scales = (Fraction(1, 4), Fraction(1, 2), Fraction(1), Fraction(2), Fraction(4))
    dim_reports: list[dict[str, Any]] = []

    for dim in (3, 4):
        eta, nil_n = _null_basis_metric_and_nilpotent(dim)
        zero = [[Fraction(0) for _ in range(dim)] for _ in range(dim)]
        nt_eta = _mat_mul(_mat_transpose(nil_n), eta)
        eta_n = _mat_mul(eta, nil_n)
        skew_sum = [[nt_eta[r][c] + eta_n[r][c] for c in range(dim)] for r in range(dim)]
        eta_skew = skew_sum == zero
        nil_idx = _nilpotency_index(nil_n)

        cases: list[dict[str, Any]] = []
        for t_val in boost_scales:
            b_mat = lorentz_boost_matrix(t_val, dimension=dim)
            b_inv = lorentz_boost_matrix(Fraction(1) / t_val, dimension=dim)
            bt_eta_b = _mat_mul(_mat_mul(_mat_transpose(b_mat), eta), b_mat)
            ad_b_n = _mat_mul(_mat_mul(b_mat, nil_n), b_inv)
            scaled_n = [[t_val * x for x in row] for row in nil_n]
            cases.append(
                {
                    "t": str(t_val),
                    "metric_preserved": bt_eta_b == eta,
                    "Ad_B_N_equals_t_N": ad_b_n == scaled_n,
                }
            )
        dim_reports.append(
            {
                "dimension": dim,
                "signature": "(2,1)" if dim == 3 else "(3,1)",
                "eta_skew": eta_skew,
                "nilpotency_index": nil_idx,
                "exact_boost_cases": cases,
            }
        )

    return {
        "dimensions": dim_reports,
        "invariant_homogeneous_separating_norm_exists": False,
        "authority_effect": "None",
    }


verify_lorentz_norm_no_go = lorentz_homogeneous_norm_witness
evaluate_lorentz_norm_no_go = lorentz_homogeneous_norm_witness


def validate_lorentz_norm_contract(
    *,
    coefficients: str,
    frame_change: str,
    zero_separation: bool,
    homogeneity: int | Fraction,
    frame_behavior: str,
) -> Result[dict[str, Any], DomainError]:
    """Fail closed when requesting a boost-invariant, homogeneous, zero-separating Lorentz norm."""
    if type(zero_separation) is not bool:
        return Err(
            DomainError("INVALID_CONTRACT_PARAM", "zero_separation must be an exact bool"),
            refusal=True,
        )
    hom_val = (
        None
        if isinstance(homogeneity, (bool, float)) or not isinstance(homogeneity, (int, Fraction))
        else Fraction(homogeneity)
    )
    if hom_val is None or hom_val < 0:
        return Err(
            DomainError("INVALID_HOMOGENEITY", "homogeneity must be a non-negative int/Fraction"),
            refusal=True,
        )
    if frame_behavior not in ("invariant", "observer_relative", "declared_frame"):
        return Err(
            DomainError(
                "INVALID_FRAME_BEHAVIOR",
                f"Unsupported frame_behavior: {frame_behavior!r}",
            ),
            refusal=True,
        )
    if (
        coefficients == "lorentz_lie_algebra"
        and frame_change == "conjugation"
        and zero_separation
        and hom_val > 0
        and frame_behavior == "invariant"
    ):
        return Err(
            DomainError(
                "LORENTZ_NORM_NOGO",
                "Ad(B(t))(N) = t N obstructs a boost-invariant, positively homogeneous, "
                "zero-separating scalar norm on so(1,d-1)",
            ),
            refusal=True,
        )
    return Ok(
        {
            "coefficients": coefficients,
            "frame_change": frame_change,
            "zero_separation": zero_separation,
            "homogeneity": str(hom_val),
            "frame_behavior": frame_behavior,
            "admissible": True,
            "authority_effect": "None",
        }
    )


check_lorentz_norm_contract = validate_lorentz_norm_contract


__all__ = [
    "check_lorentz_norm_contract",
    "evaluate_lorentz_boost",
    "evaluate_lorentz_norm_no_go",
    "evaluate_so3_frame_l1_dependence",
    "frame_dependence_of_entrywise_l1",
    "lorentz_boost_matrix",
    "lorentz_homogeneous_norm_witness",
    "validate_lorentz_norm_contract",
    "validate_so3_frame_matrix",
    "verify_lorentz_norm_no_go",
    "verify_so3_frame_matrix",
]
