"""Conditional nonlinear extension of an L1 dual residual certificate.

Pure Python standard library only. AuthorityEffect: None.

The caller must establish the stated L1 Taylor remainder bound on the entire
allowed update ball. This module verifies the finite algebra ONLY, not the
analytic remainder premise, geometric realizability, or gravitational equations.

With F(x0 + B z) = F0 + J z + r(z), ||r(z)||_1 <= M ||z||_1^2 / 2, and
||y||_inf <= 1, every ||z||_1 <= rho satisfies:
    ||F(x0 + B z)||_1 >= y^T F0 - eta * rho - M * rho^2 / 2,
where eta = ||J^T y||_inf. Exact annihilation is the eta = 0 special case.
"""

from __future__ import annotations

import math
from collections.abc import Sequence
from dataclasses import dataclass
from enum import Enum
from fractions import Fraction

from gr_l1.domain.result import DomainError, Err, Ok, Result


class AnalyticPremiseStatus(str, Enum):
    """Explicit provenance status of the analytic Taylor remainder bound M."""

    CALLER_MUST_SUPPLY_PROOF_OR_CERTIFIED_BOUND = (
        "CALLER_MUST_SUPPLY_PROOF_OR_CERTIFIED_BOUND"
    )


@dataclass(frozen=True, slots=True)
class NonlinearLowerBoundCertificate:
    """Immutable exact-rational certificate for a conditional nonlinear L1 bound."""

    dual_value: Fraction
    jacobian_annihilation_error: Fraction
    radius_l1: Fraction
    remainder_M: Fraction
    conditional_lower_bound: Fraction
    excludes_zero_in_ball_if_remainder_bound_holds: bool
    analytic_premise_status: AnalyticPremiseStatus = (
        AnalyticPremiseStatus.CALLER_MUST_SUPPLY_PROOF_OR_CERTIFIED_BOUND
    )
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(
            other, NonlinearLowerBoundCertificate
        ):
            return False
        return (
            self.dual_value,
            self.jacobian_annihilation_error,
            self.radius_l1,
            self.remainder_M,
            self.conditional_lower_bound,
            self.excludes_zero_in_ball_if_remainder_bound_holds,
            self.analytic_premise_status,
            self.authority_effect,
        ) == (
            other.dual_value,
            other.jacobian_annihilation_error,
            other.radius_l1,
            other.remainder_M,
            other.conditional_lower_bound,
            other.excludes_zero_in_ball_if_remainder_bound_holds,
            other.analytic_premise_status,
            other.authority_effect,
        )

    def to_dict(self) -> dict[str, object]:
        return {
            "dual_value": str(self.dual_value),
            "jacobian_annihilation_error": str(self.jacobian_annihilation_error),
            "radius_l1": str(self.radius_l1),
            "remainder_M": str(self.remainder_M),
            "conditional_lower_bound": str(self.conditional_lower_bound),
            "excludes_zero_in_ball_if_remainder_bound_holds": (
                self.excludes_zero_in_ball_if_remainder_bound_holds
            ),
            "analytic_premise_status": self.analytic_premise_status.value,
            "authority_effect": self.authority_effect,
        }


def _to_fraction(value: object, label: str) -> Result[Fraction, DomainError]:
    if isinstance(value, bool):
        return Err(
            DomainError("INVALID_SCALAR", f"{label} contains boolean scalar {value!r}"),
            refusal=True,
        )
    if isinstance(value, float):
        if not math.isfinite(value):
            return Err(
                DomainError(
                    "NON_FINITE_INPUT",
                    f"{label} contains non-finite float {value!r}",
                ),
                refusal=True,
            )
        return Ok(Fraction(value))
    if isinstance(value, (int, str, Fraction)):
        try:
            return Ok(Fraction(value))
        except (ValueError, OverflowError, ZeroDivisionError) as exc:
            return Err(
                DomainError("INVALID_SCALAR", f"{label} invalid scalar {value!r}: {exc}"),
                refusal=True,
            )
    return Err(
        DomainError(
            "INVALID_SCALAR",
            f"{label} contains unsupported scalar type {type(value).__name__}",
        ),
        refusal=True,
    )


def _parse_vector(
    values: Sequence[object], label: str
) -> Result[list[Fraction], DomainError]:
    out: list[Fraction] = []
    for idx, val in enumerate(values):
        conv = _to_fraction(val, f"{label}[{idx}]")
        if isinstance(conv, Err):
            return conv
        out.append(conv.value)
    return Ok(out)


def _parse_matrix(
    rows: Sequence[Sequence[object]], expected_rows: int
) -> Result[list[list[Fraction]], DomainError]:
    if len(rows) != expected_rows:
        return Err(
            DomainError(
                "SHAPE_MISMATCH",
                f"jacobian rows {len(rows)} != residual len {expected_rows}",
            ),
            refusal=True,
        )
    ncols = len(rows[0])
    out: list[list[Fraction]] = []
    for i, row in enumerate(rows):
        if len(row) != ncols:
            return Err(
                DomainError(
                    "RAGGED_MATRIX",
                    f"jacobian row {i} has len {len(row)} != {ncols}",
                ),
                refusal=True,
            )
        parsed_row = _parse_vector(row, f"jacobian[{i}]")
        if isinstance(parsed_row, Err):
            return parsed_row
        out.append(parsed_row.value)
    return Ok(out)


def evaluate_conditional_lower_bound(
    f0: Sequence[object],
    jacobian: Sequence[Sequence[object]],
    witness: Sequence[object],
    radius: object,
    remainder_M: object,
) -> Result[NonlinearLowerBoundCertificate, DomainError]:
    """Compute exact conditional L1 residual lower bound over a radius-rho ball."""
    m = len(f0)
    if m == 0:
        return Err(
            DomainError("EMPTY_RESIDUAL", "Residual f0 must be non-empty"),
            refusal=True,
        )
    if len(witness) != m:
        return Err(
            DomainError(
                "SHAPE_MISMATCH",
                f"witness len {len(witness)} != residual len {m}",
            ),
            refusal=True,
        )

    f0_res = _parse_vector(f0, "f0")
    if isinstance(f0_res, Err):
        return f0_res
    witness_res = _parse_vector(witness, "witness")
    if isinstance(witness_res, Err):
        return witness_res
    jac_res = _parse_matrix(jacobian, m)
    if isinstance(jac_res, Err):
        return jac_res
    radius_res = _to_fraction(radius, "radius")
    if isinstance(radius_res, Err):
        return radius_res
    rem_res = _to_fraction(remainder_M, "remainder_M")
    if isinstance(rem_res, Err):
        return rem_res

    return _build_certificate(
        f0_q=f0_res.value,
        jac_q=jac_res.value,
        witness_q=witness_res.value,
        radius_q=radius_res.value,
        remainder_q=rem_res.value,
    )


def _build_certificate(
    f0_q: list[Fraction],
    jac_q: list[list[Fraction]],
    witness_q: list[Fraction],
    radius_q: Fraction,
    remainder_q: Fraction,
) -> Result[NonlinearLowerBoundCertificate, DomainError]:
    if radius_q < 0 or remainder_q < 0:
        return Err(
            DomainError(
                "NEGATIVE_BUDGET",
                "Nonnegative radius and remainder_M are required",
            ),
            refusal=True,
        )
    for idx, val in enumerate(witness_q):
        if abs(val) > 1:
            return Err(
                DomainError(
                    "DUAL_BOX_VIOLATION",
                    f"|witness[{idx}]| = {abs(val)} > 1",
                ),
                refusal=True,
            )

    m = len(f0_q)
    n = len(jac_q[0])
    eta = max(
        (
            abs(sum((jac_q[i][j] * witness_q[i] for i in range(m)), Fraction(0)))
            for j in range(n)
        ),
        default=Fraction(0),
    )
    dual_value = sum(
        (a * b for a, b in zip(f0_q, witness_q, strict=True)), Fraction(0)
    )
    lower = dual_value - eta * radius_q - remainder_q * radius_q * radius_q / 2
    return Ok(
        NonlinearLowerBoundCertificate(
            dual_value=dual_value,
            jacobian_annihilation_error=eta,
            radius_l1=radius_q,
            remainder_M=remainder_q,
            conditional_lower_bound=lower,
            excludes_zero_in_ball_if_remainder_bound_holds=(lower > 0),
        )
    )


def conditional_lower_bound(
    f0: Sequence[object],
    jacobian: Sequence[Sequence[object]],
    witness: Sequence[object],
    radius: object,
    remainder_M: object,
) -> dict[str, object]:
    """Compute conditional L1 lower bound and return a serialized dict."""
    res = evaluate_conditional_lower_bound(
        f0=f0,
        jacobian=jacobian,
        witness=witness,
        radius=radius,
        remainder_M=remainder_M,
    )
    if isinstance(res, Err):
        raise ValueError(res.error.message)
    return res.value.to_dict()


def verify_quadratic_1d_fixture() -> dict[str, object]:
    """Verify the F(x) = 1 - x^2 at x0 = 0 canonical fixture in memory."""
    local = conditional_lower_bound([1], [[0]], [1], Fraction(1, 2), 2)
    at_root = conditional_lower_bound([1], [[0]], [1], 1, 2)
    if local["conditional_lower_bound"] != "3/4":
        raise RuntimeError("Unexpected quadratic fixture bound at radius 1/2")
    if local["excludes_zero_in_ball_if_remainder_bound_holds"] is not True:
        raise RuntimeError("Quadratic fixture should exclude zero on |x| <= 1/2")
    if at_root["conditional_lower_bound"] != "0":
        raise RuntimeError("Unexpected quadratic fixture bound at radius 1")
    if at_root["excludes_zero_in_ball_if_remainder_bound_holds"] is not False:
        raise RuntimeError("Quadratic fixture must not exclude zero on |x| <= 1")
    return {
        "status": "PASS",
        "arithmetic": "exact fractions",
        "fixture": "F(x)=1-x^2, x0=0",
        "analytic_remainder_proof_for_this_fixture": (
            "F(x)-F(0)-F'(0)*x=-x^2, so absolute remainder is x^2 and M=2 globally"
        ),
        "radius_one_half": local,
        "radius_one": at_root,
        "meaning": (
            "First-order obstruction can coexist with a nonlinear root; "
            "the remainder budget gives a valid local no-root certificate only."
        ),
        "authority_effect": "None",
    }


def five_triangle_fan_descent() -> dict[str, object]:
    """Evaluate exact 5-triangle fan curl mass under uncoupled 1/3 vs fixture-damped 1/7 step."""
    faces = tuple((0, 1, k) for k in range(2, 7))
    edges = sorted({(a, b) for f in faces for a, b in ((f[0], f[1]), (f[0], f[2]), (f[1], f[2]))})
    d1: list[list[Fraction]] = [[Fraction(0) for _ in edges] for _ in faces]
    for r_idx, face in enumerate(faces):
        d1[r_idx][edges.index((face[1], face[2]))] = Fraction(1)
        d1[r_idx][edges.index((face[0], face[2]))] = Fraction(-1)
        d1[r_idx][edges.index((face[0], face[1]))] = Fraction(1)

    omega = [Fraction(int(e == (0, 1))) for e in edges]
    curl_before = [
        sum((d1[r_idx][c_idx] * omega[c_idx] for c_idx in range(len(edges))), Fraction(0))
        for r_idx in range(len(faces))
    ]
    grad_curl = [
        sum((d1[r_idx][c_idx] * curl_before[r_idx] for r_idx in range(len(faces))), Fraction(0))
        for c_idx in range(len(edges))
    ]
    omega_unit = [omega[i] - Fraction(1, 3) * grad_curl[i] for i in range(len(edges))]
    omega_damped = [omega[i] - Fraction(1, 7) * grad_curl[i] for i in range(len(edges))]

    curl_unit = [
        sum((d1[r_idx][c_idx] * omega_unit[c_idx] for c_idx in range(len(edges))), Fraction(0))
        for r_idx in range(len(faces))
    ]
    curl_damped = [
        sum((d1[r_idx][c_idx] * omega_damped[c_idx] for c_idx in range(len(edges))), Fraction(0))
        for r_idx in range(len(faces))
    ]
    before_l1 = sum((abs(x) for x in curl_before), Fraction(0))
    unit_after_l1 = sum((abs(x) for x in curl_unit), Fraction(0))
    damped_after_l1 = sum((abs(x) for x in curl_damped), Fraction(0))

    return {
        "before": str(before_l1),
        "unit_step_after": str(unit_after_l1),
        "fixture_specific_damped_after": str(damped_after_l1),
        "uncoupled_step_increases_mass": unit_after_l1 > before_l1,
        "universal_descent_proved": False,
        "authority_effect": "None",
    }


fan_descent_fixture = five_triangle_fan_descent
check_fan_descent = five_triangle_fan_descent


__all__ = [
    "AnalyticPremiseStatus",
    "NonlinearLowerBoundCertificate",
    "check_fan_descent",
    "conditional_lower_bound",
    "evaluate_conditional_lower_bound",
    "fan_descent_fixture",
    "five_triangle_fan_descent",
    "verify_quadratic_1d_fixture",
]
