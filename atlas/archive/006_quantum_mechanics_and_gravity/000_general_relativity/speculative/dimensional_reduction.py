"""Dimensional analysis and Planck-unit scaling (from 03_bounty_602_dimensional_reduction.py).

Fixes the physical and numerical defects in the legacy script:
1. A 3-dimensional unit basis [L, T, M] cannot be determined from (l, t, alpha) without an
   explicit mass scale m_0; the legacy ansatz h = alpha * l^2 / t had units L^2 T^-1 (off by kg
   and 5.34e4 in magnitude) and G = alpha * l^2 * c / (2*pi) had units L^3 T^-1 (off by 54 orders
   of magnitude from G_SI).
2. Labels the default (l_P, t_P, m_P) -> (c, hbar, G) evaluation explicitly as an algebraic and
   floating round trip rather than an independent determination of SI constants.
3. Evaluates c = l/t, hbar = m*l*c, G = (l/m)*c^2 to avoid intermediate power overflow/underflow
   when principal answers remain representable, with finite-output validation.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

from .core import DomainError, Err, GateStatus, LandauReceipt, Ok, Result, guard_positive_float

H_SI: float = 6.62607015e-34
HBAR_SI: float = H_SI / (2.0 * math.pi)
C_SI: float = 299792458.0
G_SI: float = 6.67430e-11
L_PLANCK: float = math.sqrt(HBAR_SI * G_SI / (C_SI**3))
T_PLANCK: float = L_PLANCK / C_SI
M_PLANCK: float = math.sqrt(HBAR_SI * C_SI / G_SI)
ALPHA_EM: float = 1.0 / 137.035999177


@dataclass(frozen=True, slots=True)
class DimensionalExponents:
    """SI base-dimension exponents (L^length * M^mass * T^time)."""

    length: int
    mass: int
    time: int

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, DimensionalExponents):
            return False
        return (self.length, self.mass, self.time) == (other.length, other.mass, other.time)


DIM_VELOCITY = DimensionalExponents(1, 0, -1)
DIM_ACTION = DimensionalExponents(2, 1, -1)
DIM_GRAVITY = DimensionalExponents(3, -1, -2)
DIM_KINEMATIC_DIFFUSIVITY = DimensionalExponents(2, 0, -1)


@dataclass(frozen=True, slots=True)
class PlanckScalingReceipt:
    """Dimensionally consistent Planck-lattice scaling receipt."""

    lattice_spacing_m: float
    tick_duration_s: float
    mass_scale_kg: float
    alpha: float
    c_derived: float
    hbar_derived: float
    g_derived: float
    kinematic_action_per_kg: float
    si_c_rel_err: float
    si_hbar_rel_err: float
    si_g_rel_err: float
    legacy_h_missing_mass_ratio: float | None
    legacy_g_discrepancy_ratio: float | None
    default_si_comparison_is_round_trip: bool
    independently_determines_si_constants: bool = False
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, PlanckScalingReceipt):
            return False
        return (
            self.lattice_spacing_m,
            self.tick_duration_s,
            self.mass_scale_kg,
            self.alpha,
            self.c_derived,
            self.hbar_derived,
            self.g_derived,
            self.kinematic_action_per_kg,
            self.si_c_rel_err,
            self.si_hbar_rel_err,
            self.si_g_rel_err,
            self.legacy_h_missing_mass_ratio,
            self.legacy_g_discrepancy_ratio,
            self.default_si_comparison_is_round_trip,
            self.independently_determines_si_constants,
            self.authority_effect,
        ) == (
            other.lattice_spacing_m,
            other.tick_duration_s,
            other.mass_scale_kg,
            other.alpha,
            other.c_derived,
            other.hbar_derived,
            other.g_derived,
            other.kinematic_action_per_kg,
            other.si_c_rel_err,
            other.si_hbar_rel_err,
            other.si_g_rel_err,
            other.legacy_h_missing_mass_ratio,
            other.legacy_g_discrepancy_ratio,
            other.default_si_comparison_is_round_trip,
            other.independently_determines_si_constants,
            other.authority_effect,
        )


def _validate_scaling_inputs(
    l_m: object, t_s: object, m_kg: object, alpha: object
) -> Result[tuple[float, float, float, float], DomainError]:
    l_res = guard_positive_float(l_m, "lattice_spacing_m")
    if isinstance(l_res, Err):
        return l_res
    t_res = guard_positive_float(t_s, "tick_duration_s")
    if isinstance(t_res, Err):
        return t_res
    m_res = guard_positive_float(m_kg, "mass_scale_kg")
    if isinstance(m_res, Err):
        return m_res
    a_res = guard_positive_float(alpha, "alpha")
    if isinstance(a_res, Err):
        return a_res
    return Ok((l_res.value, t_res.value, m_res.value, a_res.value))


def _safe_legacy_ratios(kinematic: float, l0: float) -> tuple[float | None, float | None]:
    try:
        h_ratio_raw = kinematic / H_SI
        g_ratio_raw = (kinematic / G_SI) * (l0 / (2.0 * math.pi))
    except OverflowError:
        return (None, None)
    h_ratio = h_ratio_raw if math.isfinite(h_ratio_raw) else None
    g_ratio = g_ratio_raw if math.isfinite(g_ratio_raw) else None
    return (h_ratio, g_ratio)


def evaluate_planck_scaling(
    lattice_spacing_m: float = L_PLANCK,
    tick_duration_s: float = T_PLANCK,
    mass_scale_kg: float = M_PLANCK,
    alpha: float = ALPHA_EM,
) -> Result[PlanckScalingReceipt, DomainError]:
    """Compute dimensionally consistent (c, hbar, G) from (l_0, t_0, m_0) and audit legacy."""
    validated = _validate_scaling_inputs(
        lattice_spacing_m, tick_duration_s, mass_scale_kg, alpha
    )
    if isinstance(validated, Err):
        return validated
    l0, t0, m0, a0 = validated.value

    try:
        c_val = l0 / t0
        hbar_val = m0 * l0 * c_val
        g_val = (l0 / m0) * c_val * c_val
        kinematic = a0 * l0 * c_val
    except OverflowError:
        return Err(
            DomainError("SCALING_OVERFLOW", "Intermediate overflow in Planck scaling"),
            refusal=True,
        )

    if not all(
        math.isfinite(v) and v > 0.0 for v in (c_val, hbar_val, g_val, kinematic)
    ):
        return Err(
            DomainError(
                "NON_REPRESENTABLE_SCALING",
                "Derived (c, hbar, G, kinematic) overflowed or underflowed IEEE-754 float64",
            ),
            refusal=True,
        )

    h_ratio, g_ratio = _safe_legacy_ratios(kinematic, l0)
    is_round_trip = (
        abs(l0 - L_PLANCK) <= 1e-15 * L_PLANCK
        and abs(t0 - T_PLANCK) <= 1e-15 * T_PLANCK
        and abs(m0 - M_PLANCK) <= 1e-15 * M_PLANCK
    )

    return Ok(
        PlanckScalingReceipt(
            lattice_spacing_m=l0,
            tick_duration_s=t0,
            mass_scale_kg=m0,
            alpha=a0,
            c_derived=c_val,
            hbar_derived=hbar_val,
            g_derived=g_val,
            kinematic_action_per_kg=kinematic,
            si_c_rel_err=abs(c_val - C_SI) / C_SI,
            si_hbar_rel_err=abs(hbar_val - HBAR_SI) / HBAR_SI,
            si_g_rel_err=abs(g_val - G_SI) / G_SI,
            legacy_h_missing_mass_ratio=h_ratio,
            legacy_g_discrepancy_ratio=g_ratio,
            default_si_comparison_is_round_trip=is_round_trip,
        )
    )


def sweep_kinematic_alpha(
    alphas: tuple[float, ...] = (1e-4, 1e-3, ALPHA_EM, 1e-2, 0.1, 0.5),
    lattice_spacing_m: float = L_PLANCK,
    tick_duration_s: float = T_PLANCK,
    mass_scale_kg: float = M_PLANCK,
) -> Result[tuple[PlanckScalingReceipt, ...], DomainError]:
    """Sweep dimensionless coupling alpha while preserving [L, M, T] dimensional homogeneity."""
    if not alphas:
        return Err(DomainError("EMPTY_SWEEP", "alphas must be non-empty"), refusal=True)
    receipts: list[PlanckScalingReceipt] = []
    for a in alphas:
        res = evaluate_planck_scaling(lattice_spacing_m, tick_duration_s, mass_scale_kg, a)
        if isinstance(res, Err):
            return res
        receipts.append(res.value)
    return Ok(tuple(receipts))


def landau_dimensional_receipt(
    receipt: PlanckScalingReceipt | None = None,
    *,
    tol: float = 1e-12,
) -> LandauReceipt:
    """Audit a PlanckScalingReceipt (or default run) for dimensional round-trip consistency."""
    target = receipt
    if target is None:
        res = evaluate_planck_scaling()
        if isinstance(res, Ok):
            target = res.value

    if target is None:
        return LandauReceipt(
            claim_id="DIM-REDUCTION-001",
            invariant="rank([L, M, T]) = 3 requires three scales (l_0, t_0, m_0) for (c, hbar, G)",
            boundary="SI base units {m, kg, s} with supplied positive scales (l_0, t_0, m_0)",
            witness="Evaluation failed before producing a PlanckScalingReceipt",
            falsifier="Omitting m_0 leaves kinematic diffusivity L^2 T^-1 instead of action",
            status="FAIL",
            passed=False,
            observations_checked=1,
            observed_value=None,
            tolerance=tol,
            evidence_kind="numerical_evaluation",
            input_summary="evaluate_planck_scaling() returned Err",
            assumptions=("SI [L, M, T] dimensional algebra",),
        )

    max_rel_err = max(target.si_c_rel_err, target.si_hbar_rel_err, target.si_g_rel_err)
    legacy_ok = (
        target.legacy_g_discrepancy_ratio is not None
        and target.legacy_g_discrepancy_ratio < 1e-50
    )
    ok = (
        target.default_si_comparison_is_round_trip
        and max_rel_err < tol
        and legacy_ok
        and not target.independently_determines_si_constants
    )
    status: GateStatus = "PASS" if ok else "FAIL"
    return LandauReceipt(
        claim_id="DIM-REDUCTION-001",
        invariant="rank([L, M, T]) = 3; (l_P, t_P, m_P) -> (c, hbar, G) round-trips CODATA SI",
        boundary=(
            "Algebraic round trip on supplied CODATA Planck scales (l_P, t_P, m_P); "
            "does not independently determine SI constants"
        ),
        witness=(
            f"max_si_rel_err={max_rel_err:.3e} < {tol:.1e}; "
            f"legacy_g_ratio={target.legacy_g_discrepancy_ratio}"
        ),
        falsifier=(
            "Omitting m_0 yields h_legacy/H_SI = 5.336e4 (m^2/s) "
            "and G_legacy/G_SI = 1.363e-54"
        ),
        status=status,
        passed=(status == "PASS"),
        observations_checked=3,
        observed_value=max_rel_err,
        tolerance=tol,
        evidence_kind="hybrid_exact_and_numerical",
        input_summary=(
            f"l0={target.lattice_spacing_m:.3e}, t0={target.tick_duration_s:.3e}, "
            f"m0={target.mass_scale_kg:.3e}"
        ),
        assumptions=(
            "CODATA SI constants (c, h, G) define default (l_P, t_P, m_P) inputs",
            "Comparison tests dimensional algebra and float round-trip, not ab-initio prediction",
        ),
    )


__all__ = [
    "ALPHA_EM",
    "C_SI",
    "DIM_ACTION",
    "DIM_GRAVITY",
    "DIM_KINEMATIC_DIFFUSIVITY",
    "DIM_VELOCITY",
    "DimensionalExponents",
    "G_SI",
    "HBAR_SI",
    "H_SI",
    "L_PLANCK",
    "M_PLANCK",
    "PlanckScalingReceipt",
    "T_PLANCK",
    "evaluate_planck_scaling",
    "landau_dimensional_receipt",
    "sweep_kinematic_alpha",
]
