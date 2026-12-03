"""Independent check of one proposed Regge update.

The record binds the offsets, the inlet, the boundary count, the varied edge,
the hinge areas and deficits, and the linear model. This module recomputes the
residual, the signed hinge action, and the curvature mass. It does not import
the inlet solver and it does not treat a caller boolean as acceptance.
The linear primal–dual certificate covers only the weighted one-row model
F0 + J z. AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from typing import Mapping

from gr_l1.domain.cochain.dual_certificate import verify_exact_primal_dual_certificate
from gr_l1.domain.regge.s4b_branch_certificate import EDGE, certify_s4b_branch
from gr_l1.domain.result import DomainError, Err, Ok, Result
from gr_l1.domain.solvers.exact_lp import solve_exact_l1_quotient_checked

Interval = tuple[Fraction, Fraction]
_BOUND_KEYS = (
    "input_offset",
    "proposed_offset",
    "declared_inlet",
    "boundary_square_count",
    "varied_edge",
    "branch_lo",
    "branch_hi",
    "sheet",
    "gravity_before",
    "gravity_after",
    "stress_before",
    "stress_after",
    "hinges_after",
    "linear_f0",
    "linear_jacobian",
    "linear_budget",
)
_LINEAR_SCOPE = "weighted l1 quotient of the one-row model F0 + J z"


def record_digest(record: Mapping[str, object]) -> str:
    """Hash the bound fields. Caller acceptance flags are not part of the hash."""
    body = {key: record[key] for key in _BOUND_KEYS}
    payload = json.dumps(body, sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


def _fraction(value: object, label: str) -> Result[Fraction, DomainError]:
    if isinstance(value, bool) or isinstance(value, float):
        return Err(DomainError("FLOAT_FORBIDDEN", f"{label} must be an exact rational"), True)
    if isinstance(value, int):
        return Ok(Fraction(value))
    if isinstance(value, Fraction):
        return Ok(value)
    if isinstance(value, str):
        try:
            return Ok(Fraction(value))
        except (ValueError, ZeroDivisionError):
            return Err(DomainError("INVALID_RATIONAL", f"{label} is not a rational"), True)
    return Err(DomainError("INVALID_RATIONAL", f"{label} has type {type(value).__name__}"), True)


def _interval(value: object, label: str) -> Result[Interval, DomainError]:
    if not isinstance(value, (list, tuple)) or len(value) != 2:
        return Err(DomainError("INVALID_INTERVAL", f"{label} must be a pair"), True)
    left = _fraction(value[0], f"{label} lo")
    if isinstance(left, Err):
        return left
    right = _fraction(value[1], f"{label} hi")
    if isinstance(right, Err):
        return right
    if left.value > right.value:
        return Err(DomainError("INVALID_INTERVAL", f"{label} is reversed"), True)
    return Ok((left.value, right.value))


def _scale(factor: Fraction, interval: Interval) -> Interval:
    left, right = factor * interval[0], factor * interval[1]
    return (min(left, right), max(left, right))


def _add(left: Interval, right: Interval) -> Interval:
    return (left[0] + right[0], left[1] + right[1])


def _product(left: Interval, right: Interval) -> Interval:
    corners = (
        left[0] * right[0],
        left[0] * right[1],
        left[1] * right[0],
        left[1] * right[1],
    )
    return (min(corners), max(corners))


def _absolute(interval: Interval) -> Interval:
    if interval[0] > 0:
        return interval
    if interval[1] < 0:
        return (-interval[1], -interval[0])
    return (Fraction(0), max(-interval[0], interval[1]))


def _nearer(interval: Interval) -> Fraction | None:
    if interval[0] > 0:
        return interval[0]
    if interval[1] < 0:
        return -interval[1]
    return None


def _sum_hinges(
    hinges: object,
) -> Result[tuple[Interval, Interval], DomainError]:
    if not isinstance(hinges, list) or not hinges:
        return Err(DomainError("NO_HINGES", "The update needs the active hinge rows"), True)
    action = (Fraction(0), Fraction(0))
    mass = (Fraction(0), Fraction(0))
    for index, hinge in enumerate(hinges):
        if not isinstance(hinge, dict):
            return Err(DomainError("INVALID_HINGE", f"hinges_after[{index}] is not a row"), True)
        area = _interval(hinge.get("area"), f"hinges_after[{index}].area")
        if isinstance(area, Err):
            return area
        deficit = _interval(hinge.get("deficit"), f"hinges_after[{index}].deficit")
        if isinstance(deficit, Err):
            return deficit
        term = _product(area.value, deficit.value)
        action = _add(action, term)
        mass = _add(mass, _absolute(term))
    return Ok((action, mass))


def _linear_model(
    residual: Interval, f0: Fraction, jacobian: Fraction, budget: Fraction
) -> Result[dict[str, object], DomainError]:
    if not residual[0] <= f0 <= residual[1]:
        return Err(DomainError("LINEAR_F0_OUTSIDE", "F0 is outside the recomputed residual"), True)
    if budget <= 0:
        return Err(DomainError("INVALID_BUDGET", "The linear budget must be positive"), True)
    operator = ((-jacobian,),)
    solved = solve_exact_l1_quotient_checked((f0,), operator)
    if isinstance(solved, Err):
        return solved
    verified = verify_exact_primal_dual_certificate(
        operator, (f0,), solved.value.primal_alpha, solved.value.dual_witness
    )
    if isinstance(verified, Err):
        return verified
    if verified.value != solved.value.primal_obj:
        return Err(DomainError("LINEAR_CERTIFICATE", "The linear objective did not match"), True)
    step = solved.value.primal_alpha[0]
    return Ok(
        {
            "linear_objective": str(verified.value),
            "linear_step": str(step),
            "linear_step_inside_budget": abs(step) <= budget,
            "linear_certificate_covers": _LINEAR_SCOPE,
            "covers_nonlinear_residual": False,
            "toy_remainder_proved": False,
        }
    )


def _declared_identity(record: Mapping[str, object]) -> Result[None, DomainError]:
    if record.get("boundary_square_count") != 64:
        return Err(DomainError("BOUNDARY_COUNT", "Expected 64 fixed boundary squares"), True)
    edge = record["varied_edge"]
    if not isinstance(edge, (list, tuple)) or tuple(edge) != EDGE:
        return Err(DomainError("VARIED_EDGE", "Expected the interior edge (6, 15)"), True)
    if record.get("sheet") != "sector_wise_short_arc":
        return Err(
            DomainError("WRONG_SHEET", "The declared sheet is not the short-arc sheet"),
            True,
        )
    return Ok(None)


def _bound_offsets(
    record: Mapping[str, object],
) -> Result[tuple[Fraction, Fraction, Fraction], DomainError]:
    missing = [key for key in _BOUND_KEYS if key not in record]
    if missing:
        return Err(DomainError("MISSING_FIELD", "Missing " + ", ".join(missing)), True)
    try:
        digest = record_digest(record)
    except (TypeError, ValueError):
        return Err(DomainError("INVALID_RECORD", "Bound fields must be JSON encodable"), True)
    if record.get("digest") != digest:
        return Err(DomainError("DIGEST_MISMATCH", "The bound-field digest does not match"), True)
    identity = _declared_identity(record)
    if isinstance(identity, Err):
        return identity
    current = _fraction(record["input_offset"], "input_offset")
    if isinstance(current, Err):
        return current
    proposed = _fraction(record["proposed_offset"], "proposed_offset")
    if isinstance(proposed, Err):
        return proposed
    inlet = _fraction(record["declared_inlet"], "declared_inlet")
    if isinstance(inlet, Err):
        return inlet
    if current.value == proposed.value:
        return Err(DomainError("ZERO_STEP", "The proposed offset equals the input"), True)
    return Ok((current.value, proposed.value, inlet.value))


def _residuals(
    record: Mapping[str, object], inlet: Fraction
) -> Result[tuple[Interval, Interval], DomainError]:
    gravity_before = _interval(record["gravity_before"], "gravity_before")
    if isinstance(gravity_before, Err):
        return gravity_before
    gravity_after = _interval(record["gravity_after"], "gravity_after")
    if isinstance(gravity_after, Err):
        return gravity_after
    stress_before = _interval(record["stress_before"], "stress_before")
    if isinstance(stress_before, Err):
        return stress_before
    stress_after = _interval(record["stress_after"], "stress_after")
    if isinstance(stress_after, Err):
        return stress_after
    before = _add(gravity_before.value, _scale(inlet, stress_before.value))
    after = _add(gravity_after.value, _scale(inlet, stress_after.value))
    return Ok((before, after))


def _branch_window(
    record: Mapping[str, object],
    current: Fraction,
    proposed: Fraction,
) -> Result[dict[str, object], DomainError]:
    branch_lo = _fraction(record["branch_lo"], "branch_lo")
    if isinstance(branch_lo, Err):
        return branch_lo
    branch_hi = _fraction(record["branch_hi"], "branch_hi")
    if isinstance(branch_hi, Err):
        return branch_hi
    current_inside = branch_lo.value <= current <= branch_hi.value
    proposed_inside = branch_lo.value <= proposed <= branch_hi.value
    if not current_inside or not proposed_inside:
        return Err(
            DomainError("STEP_OUTSIDE_BRANCH", "The step leaves the declared branch"),
            True,
        )
    certified = certify_s4b_branch(branch_lo.value, branch_hi.value)
    if isinstance(certified, Err):
        return Err(DomainError(certified.error.code, certified.error.message), True)
    return Ok(certified.value)


def _linear_inputs(
    record: Mapping[str, object], before: Interval
) -> Result[dict[str, object], DomainError]:
    jacobian = _fraction(record["linear_jacobian"], "linear_jacobian")
    if isinstance(jacobian, Err):
        return jacobian
    budget = _fraction(record["linear_budget"], "linear_budget")
    if isinstance(budget, Err):
        return budget
    f0 = _fraction(record["linear_f0"], "linear_f0")
    if isinstance(f0, Err):
        return f0
    return _linear_model(before, f0.value, jacobian.value, budget.value)


def _closer(before: Interval, after: Interval) -> bool:
    near_before = _nearer(before)
    near_after = _nearer(after)
    if near_before is None or near_after is None:
        return False
    return max(abs(after[0]), abs(after[1])) < near_before


def _accepted(
    action: Interval,
    mass: Interval,
    before: Interval,
    after: Interval,
    certified: dict[str, object],
    linear: dict[str, object],
) -> dict[str, object]:
    return {
        "authority_effect": "None",
        "decision": "accepted",
        "signed_action": [str(action[0]), str(action[1])],
        "curvature_mass": [str(mass[0]), str(mass[1])],
        "residual_before": [str(before[0]), str(before[1])],
        "residual_after": [str(after[0]), str(after[1])],
        "closer_to_zero": True,
        "branch_certificate": certified["interval"],
        "comparison_class": (
            "One interior-edge step on the 24-cell family, short-arc sheet, residual g + B s"
        ),
        **linear,
    }


def _accept_or_refuse(
    record: Mapping[str, object],
    inlet: Fraction,
    certified: dict[str, object],
) -> Result[dict[str, object], DomainError]:
    residuals = _residuals(record, inlet)
    if isinstance(residuals, Err):
        return residuals
    before, after = residuals.value
    hinges = _sum_hinges(record["hinges_after"])
    if isinstance(hinges, Err):
        return hinges
    action, mass = hinges.value
    linear = _linear_inputs(record, before)
    if isinstance(linear, Err):
        return linear
    if not _closer(before, after):
        return Err(
            DomainError(
                "NOT_IMPROVING",
                "The residual enclosure is not strictly closer to zero",
            ),
            True,
        )
    return Ok(_accepted(action, mass, before, after, certified, linear.value))


def check_regge_update(record: Mapping[str, object]) -> Result[dict[str, object], DomainError]:
    """Accept an improving step only from recomputed enclosures on a certified branch."""
    bounds = _bound_offsets(record)
    if isinstance(bounds, Err):
        return bounds
    current, proposed, inlet = bounds.value
    window = _branch_window(record, current, proposed)
    if isinstance(window, Err):
        return window
    return _accept_or_refuse(record, inlet, window.value)
