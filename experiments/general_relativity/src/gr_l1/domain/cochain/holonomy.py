"""Salvaged discrete triangle holonomy and U(3) gauge D-invariance checks.

Extracted from speculative/master_l1_derivation.py (execute_31 and execute_33)
with bounded, claim-disciplined outputs and AuthorityEffect: None.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np
from numpy.typing import NDArray

from gr_l1.domain.regge.freudenthal_bianchi import (
    evaluate_dual_cell_bianchi_word,
    evaluate_spin2_lift_and_memory,
    ordered_dual_cell_bianchi_word,
    spin_lift_order,
    spin_lift_test,
    verify_dual_cell_bianchi_word,
    verify_spin2_element,
    verify_spin2_lift,
)


@dataclass(frozen=True, slots=True)
class TriangleHolonomyResult:
    """Result of composing three directional SU(2) link transports on a triangle."""

    alpha_unit: float
    trace_loop: float
    alpha_eff: float
    loop_matrix: tuple[tuple[complex, ...], ...]
    authority_effect: str = "None"
    alpha_provenance_note: str = "external_arc_average_not_derived"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, TriangleHolonomyResult):
            return False
        return (
            self.alpha_unit,
            self.trace_loop,
            self.alpha_eff,
            self.loop_matrix,
            self.authority_effect,
            self.alpha_provenance_note,
        ) == (
            other.alpha_unit,
            other.trace_loop,
            other.alpha_eff,
            other.loop_matrix,
            other.authority_effect,
            other.alpha_provenance_note,
        )


@dataclass(frozen=True, slots=True)
class GaugeInvarianceReceipt:
    """Verification receipt for U(3) similarity invariance of trace(I - T^dag T)/3."""

    alpha_unit: float
    d_baseline: float
    d_transformed: float
    difference: float
    invariant_within_tol: bool
    seed: int
    authority_effect: str = "None"
    sampler_dof: int = 9
    max_unitarity_err: float = 0.0
    alpha_provenance_note: str = "external_arc_average_not_derived"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, GaugeInvarianceReceipt):
            return False
        return (
            self.alpha_unit,
            self.d_baseline,
            self.d_transformed,
            self.difference,
            self.invariant_within_tol,
            self.seed,
            self.authority_effect,
            self.sampler_dof,
            self.max_unitarity_err,
            self.alpha_provenance_note,
        ) == (
            other.alpha_unit,
            other.d_baseline,
            other.d_transformed,
            other.difference,
            other.invariant_within_tol,
            other.seed,
            other.authority_effect,
            other.sampler_dof,
            other.max_unitarity_err,
            other.alpha_provenance_note,
        )


def _mat2_mul(
    left: tuple[tuple[complex, complex], tuple[complex, complex]],
    right: tuple[tuple[complex, complex], tuple[complex, complex]],
) -> tuple[tuple[complex, complex], tuple[complex, complex]]:
    return (
        (
            left[0][0] * right[0][0] + left[0][1] * right[1][0],
            left[0][0] * right[0][1] + left[0][1] * right[1][1],
        ),
        (
            left[1][0] * right[0][0] + left[1][1] * right[1][0],
            left[1][0] * right[0][1] + left[1][1] * right[1][1],
        ),
    )


def _su2_link_transport(
    theta: float, alpha_unit: float
) -> tuple[tuple[complex, complex], tuple[complex, complex]]:
    ct, st = math.cos(theta), math.sin(theta)
    ca, sa = math.cos(alpha_unit), math.sin(alpha_unit)
    # M = cos(theta) * sigma_x + sin(theta) * sigma_y has zero diagonal and
    # off-diagonal entries exp(-i*theta), exp(+i*theta), giving exp(i*alpha*M).
    off_01 = 1j * sa * complex(ct, -st)
    off_10 = 1j * sa * complex(ct, st)
    return (
        (complex(ca, 0.0), off_01),
        (off_10, complex(ca, 0.0)),
    )


def _require_finite_real(value: object, name: str) -> float:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValueError(f"{name} must be a real number (not bool)")
    out = float(value)
    if not math.isfinite(out):
        raise ValueError(f"{name} must be finite")
    return out


def evaluate_su2_triangle_holonomy(
    alpha_unit: float = 3.0 / math.pi,
) -> TriangleHolonomyResult:
    """Compose three SU(2) link transports oriented at 0, pi/3, and 2*pi/3."""
    alpha_val = _require_finite_real(alpha_unit, "alpha_unit")
    t1 = _su2_link_transport(0.0, alpha_val)
    t2 = _su2_link_transport(math.pi / 3.0, alpha_val)
    t3 = _su2_link_transport(2.0 * math.pi / 3.0, alpha_val)
    t_loop = _mat2_mul(t3, _mat2_mul(t2, t1))
    trace_loop = float((t_loop[0][0] + t_loop[1][1]).real)
    clamped = max(min(trace_loop / 2.0, 1.0), -1.0)
    return TriangleHolonomyResult(
        alpha_unit=alpha_val,
        trace_loop=trace_loop,
        alpha_eff=float(math.acos(clamped)),
        loop_matrix=t_loop,
        authority_effect="None",
        alpha_provenance_note="external_arc_average_not_derived",
    )


def _random_u3(rng: np.random.Generator) -> NDArray[np.complex128]:
    """Sample a 9-DOF Haar-distributed U(3) matrix via complex Ginibre QR."""
    z = (rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))) / math.sqrt(2.0)
    q, r = np.linalg.qr(z)
    diag = np.diag(r)
    ph = diag / np.where(np.abs(diag) > 1e-15, np.abs(diag), 1.0)
    return np.asarray(q * ph, dtype=complex)


def verify_u3_gauge_d_invariance(
    alpha_unit: float = 3.0 / math.pi,
    seed: int = 42,
    tol: float = 1e-12,
    link_matrix: NDArray[np.complex128] | None = None,
) -> GaugeInvarianceReceipt:
    """Verify U(3) vertex-gauge invariance of D = Tr(I - T_cycle^dag T_cycle) / 3."""
    alpha_val = _require_finite_real(alpha_unit, "alpha_unit")
    tol_val = _require_finite_real(tol, "tol")
    if tol_val <= 0.0:
        raise ValueError("tol must be strictly positive")
    if isinstance(seed, bool) or not isinstance(seed, int):
        raise ValueError("seed must be an integer (not bool)")

    rng = np.random.default_rng(seed)
    ident = np.eye(3, dtype=complex)
    if link_matrix is None:
        link = alpha_val * ident
    else:
        link = np.asarray(link_matrix, dtype=complex)
        if link.shape != (3, 3):
            raise ValueError(f"link_matrix must have shape (3, 3), got {link.shape}")
        if not np.all(np.isfinite(link)):
            raise ValueError("link_matrix entries must be finite")
    t_cycle = link @ link @ link
    d_base = float(np.trace(ident - t_cycle.conj().T @ t_cycle).real / 3.0)

    v1, v2, v3 = _random_u3(rng), _random_u3(rng), _random_u3(rng)
    max_unitarity_err = max(
        float(np.linalg.norm(v.conj().T @ v - ident, ord="fro"))
        for v in (v1, v2, v3)
    )
    t12_p = v1 @ link @ v2.conj().T
    t23_p = v2 @ link @ v3.conj().T
    t31_p = v3 @ link @ v1.conj().T
    t_cycle_p = t12_p @ t23_p @ t31_p
    d_prime = float(np.trace(ident - t_cycle_p.conj().T @ t_cycle_p).real / 3.0)
    diff = abs(d_base - d_prime)
    return GaugeInvarianceReceipt(
        alpha_unit=alpha_val,
        d_baseline=d_base,
        d_transformed=d_prime,
        difference=diff,
        invariant_within_tol=bool(diff < tol_val and max_unitarity_err < tol_val),
        seed=seed,
        authority_effect="None",
        sampler_dof=9,
        max_unitarity_err=max_unitarity_err,
        alpha_provenance_note="external_arc_average_not_derived",
    )


__all__ = [
    "GaugeInvarianceReceipt",
    "TriangleHolonomyResult",
    "evaluate_dual_cell_bianchi_word",
    "evaluate_spin2_lift_and_memory",
    "evaluate_su2_triangle_holonomy",
    "ordered_dual_cell_bianchi_word",
    "spin_lift_order",
    "spin_lift_test",
    "verify_dual_cell_bianchi_word",
    "verify_spin2_element",
    "verify_spin2_lift",
    "verify_u3_gauge_d_invariance",
]
