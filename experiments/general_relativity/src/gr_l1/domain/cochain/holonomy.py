"""Salvaged discrete triangle holonomy and U(3) gauge D-invariance checks.

Extracted from speculative/master_l1_derivation.py (execute_31 and execute_33)
with bounded, claim-disciplined outputs and AuthorityEffect: None.
"""

from __future__ import annotations

import cmath
import math
from dataclasses import dataclass

import numpy as np
from numpy.typing import NDArray


@dataclass(frozen=True, slots=True)
class TriangleHolonomyResult:
    """Result of composing three directional SU(2) link transports on a triangle."""

    alpha_unit: float
    trace_loop: float
    alpha_eff: float
    loop_matrix: tuple[tuple[complex, ...], ...]
    authority_effect: str = "None"

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, TriangleHolonomyResult):
            return False
        return (
            self.alpha_unit,
            self.trace_loop,
            self.alpha_eff,
            self.loop_matrix,
            self.authority_effect,
        ) == (
            other.alpha_unit,
            other.trace_loop,
            other.alpha_eff,
            other.loop_matrix,
            other.authority_effect,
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
        ) == (
            other.alpha_unit,
            other.d_baseline,
            other.d_transformed,
            other.difference,
            other.invariant_within_tol,
            other.seed,
            other.authority_effect,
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


def evaluate_su2_triangle_holonomy(
    alpha_unit: float = 3.0 / math.pi,
) -> TriangleHolonomyResult:
    """Compose three SU(2) link transports oriented at 0, pi/3, and 2*pi/3."""
    t1 = _su2_link_transport(0.0, alpha_unit)
    t2 = _su2_link_transport(math.pi / 3.0, alpha_unit)
    t3 = _su2_link_transport(2.0 * math.pi / 3.0, alpha_unit)
    t_loop = _mat2_mul(t3, _mat2_mul(t2, t1))
    trace_loop = float((t_loop[0][0] + t_loop[1][1]).real)
    clamped = max(min(trace_loop / 2.0, 1.0), -1.0)
    return TriangleHolonomyResult(
        alpha_unit=alpha_unit,
        trace_loop=trace_loop,
        alpha_eff=float(math.acos(clamped)),
        loop_matrix=t_loop,
        authority_effect="None",
    )


def _random_u3(rng: np.random.Generator) -> np.ndarray:
    a, b, g = rng.uniform(0.0, 2.0 * math.pi, size=3)
    rz = np.array(
        [[math.cos(a), -math.sin(a), 0.0], [math.sin(a), math.cos(a), 0.0], [0.0, 0.0, 1.0]],
        dtype=complex,
    )
    ry = np.array(
        [[math.cos(b), 0.0, math.sin(b)], [0.0, 1.0, 0.0], [-math.sin(b), 0.0, math.cos(b)]],
        dtype=complex,
    )
    rx = np.array(
        [[1.0, 0.0, 0.0], [0.0, math.cos(g), -math.sin(g)], [0.0, math.sin(g), math.cos(g)]],
        dtype=complex,
    )
    diag = np.diag([cmath.exp(1j * float(ph)) for ph in rng.uniform(0.0, 2.0 * math.pi, size=3)])
    return np.asarray(rz @ ry @ rx @ diag, dtype=complex)


def verify_u3_gauge_d_invariance(
    alpha_unit: float = 3.0 / math.pi,
    seed: int = 42,
    tol: float = 1e-12,
    link_matrix: NDArray[np.complex128] | None = None,
) -> GaugeInvarianceReceipt:
    """Verify U(3) vertex-gauge invariance of D = Tr(I - T_cycle^dag T_cycle) / 3."""
    rng = np.random.default_rng(seed)
    ident = np.eye(3, dtype=complex)
    if link_matrix is None:
        link = alpha_unit * ident
    else:
        link = np.asarray(link_matrix, dtype=complex)
        if link.shape != (3, 3):
            raise ValueError(f"link_matrix must have shape (3, 3), got {link.shape}")
    t_cycle = link @ link @ link
    d_base = float(np.trace(ident - t_cycle.conj().T @ t_cycle).real / 3.0)

    v1, v2, v3 = _random_u3(rng), _random_u3(rng), _random_u3(rng)
    t12_p = v1 @ link @ v2.conj().T
    t23_p = v2 @ link @ v3.conj().T
    t31_p = v3 @ link @ v1.conj().T
    t_cycle_p = t12_p @ t23_p @ t31_p
    d_prime = float(np.trace(ident - t_cycle_p.conj().T @ t_cycle_p).real / 3.0)
    diff = abs(d_base - d_prime)
    return GaugeInvarianceReceipt(
        alpha_unit=alpha_unit,
        d_baseline=d_base,
        d_transformed=d_prime,
        difference=diff,
        invariant_within_tol=diff < tol,
        seed=seed,
        authority_effect="None",
    )


__all__ = [
    "GaugeInvarianceReceipt",
    "TriangleHolonomyResult",
    "evaluate_su2_triangle_holonomy",
    "verify_u3_gauge_d_invariance",
]
