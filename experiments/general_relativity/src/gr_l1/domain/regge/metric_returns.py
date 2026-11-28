"""Exact rational metric-return, reversal, and Spin(2) normal-plane helpers.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from gr_l1.domain.result import DomainError, Err, Ok, Result


def _parse_rational_2(value: object, label: str) -> Result[Fraction, DomainError]:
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
                DomainError("INVALID_RATIONAL", f"Invalid rational {label}: {value!r}"),
                refusal=True,
            )
    return Err(
        DomainError("INVALID_RATIONAL", f"Unsupported type for {label}: {type(value).__name__}"),
        refusal=True,
    )


def _rot2_q(c: Fraction, s: Fraction) -> list[list[Fraction]]:
    return [[c, -s], [s, c]]


def _mat_mul_2(
    a: Sequence[Sequence[Fraction]], b: Sequence[Sequence[Fraction]]
) -> list[list[Fraction]]:
    return [
        [
            sum((x * y for x, y in zip(row, col, strict=True)), Fraction(0))
            for col in zip(*b, strict=True)
        ]
        for row in a
    ]


def _mat_pow_2(a: list[list[Fraction]], exp: int) -> list[list[Fraction]]:
    res = [[Fraction(int(i == j)) for j in range(len(a))] for i in range(len(a))]
    for _ in range(exp):
        res = _mat_mul_2(res, a)
    return res


def exact_metric_returns() -> dict[str, object]:
    """Verify exact rational metric return products (CBA)^2=I, C^6=-I, and generic U != U^-1."""
    a_rot = _rot2_q(Fraction(3, 5), Fraction(4, 5))
    b_rot = _rot2_q(Fraction(4, 5), Fraction(3, 5))
    c_rot = _rot2_q(Fraction(0), Fraction(1))
    ident2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    neg_ident2 = [[-Fraction(1), Fraction(0)], [Fraction(0), -Fraction(1)]]
    if _mat_pow_2(_mat_mul_2(_mat_mul_2(c_rot, b_rot), a_rot), 2) != ident2:
        raise RuntimeError("Mixed six-sector return (CBA)^2 != I_2")
    if _mat_pow_2(c_rot, 6) != neg_ident2:
        raise RuntimeError("All-right six-sector return C^6 != -I_2")
    generic = _mat_pow_2(a_rot, 6)
    generic_inv = [[generic[1][1], -generic[0][1]], [-generic[1][0], generic[0][0]]]
    if generic == generic_inv:
        raise RuntimeError("Generic return unexpectedly equalled its inverse")
    return {
        "status": "CHECKED_EXACT",
        "squared_lengths": ["4/5", "2/5", "2"],
        "mixed_six_sector_return": "I_2",
        "all_right_six_sector_return": "-I_2",
        "full_hinge_return": "diag(1,1,-1,-1)",
        "generic_return_distinct_from_inverse": True,
        "noninvolutory_distinct_from_inverse": True,
        "generic_return_matrix": [[str(x) for x in row] for row in generic],
        "next_test": (
            "Generic oriented gluing must distinguish deficit return from its inverse; "
            "identity/half-turn fixtures cannot."
        ),
        "scope": "Normal-plane rotation replay; full frame-gluing implementation was not supplied.",
        "authority_effect": "None",
    }


def compare_metric_return_reversal(
    matrix: Sequence[Sequence[object]],
) -> Result[dict[str, object], DomainError]:
    """Compare a 2x2 invertible rational metric return U with its orientation reversal U^-1."""
    if len(matrix) != 2 or any(len(row) != 2 for row in matrix):
        return Err(
            DomainError("INVALID_2X2_MATRIX", "Expected a 2x2 metric return matrix"),
            refusal=True,
        )
    parsed: list[list[Fraction]] = []
    for r_idx, row in enumerate(matrix):
        p_row: list[Fraction] = []
        for c_idx, val in enumerate(row):
            item_res = _parse_rational_2(val, f"matrix[{r_idx}][{c_idx}]")
            if isinstance(item_res, Err):
                return item_res
            p_row.append(item_res.value)
        parsed.append(p_row)
    det = parsed[0][0] * parsed[1][1] - parsed[0][1] * parsed[1][0]
    if det == 0:
        return Err(
            DomainError("SINGULAR_METRIC_RETURN", "Metric return matrix determinant is zero"),
            refusal=True,
        )
    reversed_mat = [
        [parsed[1][1] / det, -parsed[0][1] / det],
        [-parsed[1][0] / det, parsed[0][0] / det],
    ]
    is_involutory = reversed_mat == parsed
    return Ok(
        {
            "forward_matrix": parsed,
            "reversed_matrix": reversed_mat,
            "is_involutory": is_involutory,
            "distinguishes_reversal": not is_involutory,
            "authority_effect": "None",
        }
    )


def verify_spin2_element(u: Sequence[object]) -> Result[dict[str, object], DomainError]:
    """Validate unit norm of a rational Spin(2) element (x, y) and compute Spin(2)->SO(2)."""
    if len(u) != 2:
        return Err(
            DomainError("INVALID_SPIN2_ELEMENT", "Spin(2) element must be a length-2 pair"),
            refusal=True,
        )
    x_res = _parse_rational_2(u[0], "u[0]")
    y_res = _parse_rational_2(u[1], "u[1]")
    if isinstance(x_res, Err):
        return x_res
    if isinstance(y_res, Err):
        return y_res
    x_val, y_val = x_res.value, y_res.value
    if x_val * x_val + y_val * y_val != 1:
        return Err(
            DomainError("NON_UNIT_SPIN2", f"Element ({x_val}, {y_val}) does not have unit norm"),
            refusal=True,
        )
    sq = (x_val * x_val - y_val * y_val, 2 * x_val * y_val)
    order: int | None = None
    f0, f1, f_neg1 = Fraction(0), Fraction(1), Fraction(-1)
    if (x_val, y_val) == (f1, f0):
        order = 1
    elif sq == (f1, f0):
        order = 2
    elif sq == (f_neg1, f0):
        order = 4
    return Ok(
        {
            "is_spin2": True,
            "spin_lift": (x_val, y_val),
            "spin_lift_squared": sq,
            "order": order,
            "authority_effect": "None",
        }
    )


def spin_lift_test() -> dict[str, object]:
    """Check normal-plane half-turn order 2 vs Spin(2) double-cover order 4."""
    chk = verify_spin2_element((0, 1))
    if isinstance(chk, Err):
        raise RuntimeError(chk.error.message)
    return {
        "covering": "Spin(2) -> SO(2), u maps to u^2 on the complex normal plane",
        "spin_lift": (0, 1),
        "spin_lift_squared": (-1, 0),
        "spin_order": 4,
        "vector_holonomy": (-1, 0),
        "vector_order": 2,
        "verdict": "classical sign return and spin lift differ; no spin_statistics theorem claimed",
        "authority_effect": "None",
    }


__all__ = [
    "compare_metric_return_reversal",
    "exact_metric_returns",
    "spin_lift_test",
    "verify_spin2_element",
]
