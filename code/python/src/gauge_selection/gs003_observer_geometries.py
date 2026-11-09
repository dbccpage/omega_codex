"""GS-003: Vector and quantum observer geometries, triangle benchmark, and Helstrom trace distance.

AuthorityEffect: None; not PROVED; exact rational mechanization.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence, Tuple

from po.core import GaussianRational, RationalMatrix, require_fraction, require_vector
from po.dual_certifier import solve_projection_obstruction
from gauge_selection.gs002_so_k import so_k_cycle_obstruction_norm


@dataclass(frozen=True)
class TriangleObserverBenchmark:
    """Exact computational receipts for triangle observer geometries."""

    phi_1_1: Fraction
    phi_2_1_sq: Fraction
    helstrom_trace_distance: Fraction
    linear_separation_bound: Fraction

    def to_tuple(self) -> Tuple[Fraction, Fraction]:
        """Backward-compatible tuple representation (Phi_{1,1}, Phi_{2,1}^2)."""
        return self.phi_1_1, self.phi_2_1_sq


def helstrom_trace_distance(
    diag_rho0: Sequence[object],
    diag_rho1: Sequence[object],
) -> Fraction:
    """Exact Helstrom trace distance D_tr(rho_0, rho_1) = 1/2 * ||rho_0 - rho_1||_1 for diagonal density matrices."""
    r0 = require_vector(diag_rho0)
    r1 = require_vector(diag_rho1)
    if len(r0) != len(r1):
        raise ValueError(f"Density matrices dimension mismatch: {len(r0)} != {len(r1)}")
    if len(r0) < 2:
        raise ValueError("Density matrices must have dimension >= 2")
    if any(x < 0 for x in r0) or any(x < 0 for x in r1):
        raise ValueError("Density matrix diagonal entries must be non-negative")
    if sum(r0) != 1 or sum(r1) != 1:
        raise ValueError("Density matrices must have unit trace")
    diff = sum(abs(r0[i] - r1[i]) for i in range(len(r0)))
    return diff / Fraction(2)


def helstrom_trace_distance_qubit(
    diag_rho0: Sequence[object],
    diag_rho1: Sequence[object],
) -> Fraction:
    """Exact Helstrom trace distance D_tr(rho_0, rho_1) = 1/2 * ||rho_0 - rho_1||_1 for diagonal qubit states."""
    r0 = require_vector(diag_rho0)
    r1 = require_vector(diag_rho1)
    if len(r0) != 2 or len(r1) != 2:
        raise ValueError("Qubit states must have 2 diagonal entries")
    return helstrom_trace_distance(r0, r1)


def triangle_separation_benchmark() -> Tuple[Fraction, Fraction]:
    """Compute exact quotient separation benchmark on unfilled triangle K_3.

    Constructs the directed 3-cycle coboundary matrix d0 and 1-cochain defect,
    solves the exact rational L1 projection obstruction LP via solve_projection_obstruction,
    and evaluates the SO(2) cycle obstruction norm via so_k_cycle_obstruction_norm.

    Under L1 coordinate gauge: Phi_{1,1} = 2.
    Under L2 coordinate gauge: Phi_{2,1}^2 = 2 (so Phi_{2,1} = sqrt(2)).
    Returns (Phi_{1,1}, Phi_{2,1}^2).
    """
    # Directed 3-cycle coboundary matrix d0: C^0 -> C^1
    d0_data = [
        [Fraction(-1), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(-1), Fraction(1)],
        [Fraction(1), Fraction(0), Fraction(-1)],
    ]
    d0 = RationalMatrix.from_rows(d0_data)

    # Solve exact L1 projection obstruction for x and y cochain channels
    res_x = solve_projection_obstruction(d0, [Fraction(1), Fraction(0), Fraction(0)])
    res_y = solve_projection_obstruction(d0, [Fraction(0), Fraction(1), Fraction(0)])
    if not res_x.is_ok or not res_y.is_ok:
        raise RuntimeError("Exact simplex LP failed on triangle benchmark")

    phi_1_1 = res_x.value.primal_value + res_y.value.primal_value

    # Evaluate SO(2) cycle obstruction norm
    cycle_edges = [
        [Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(1)],
        [Fraction(0), Fraction(0)],
    ]
    weights = [Fraction(1), Fraction(1), Fraction(1)]
    phi_2_1_sq = so_k_cycle_obstruction_norm(cycle_edges, weights)

    return phi_1_1, phi_2_1_sq


def compute_triangle_observer_benchmark() -> TriangleObserverBenchmark:
    """Compute full benchmark suite for triangle observer geometries including quantum trace bounds."""
    phi_1_1, phi_2_1_sq = triangle_separation_benchmark()

    # 3-state equilateral triangle in Hilbert space (classical 2-simplex Delta_2)
    rho0 = (Fraction(1), Fraction(0), Fraction(0))
    rho1 = (Fraction(0), Fraction(1), Fraction(0))
    d_tr = helstrom_trace_distance(rho0, rho1)
    lin_bound = Fraction(1, 2) * (Fraction(1) + d_tr)

    return TriangleObserverBenchmark(
        phi_1_1=phi_1_1,
        phi_2_1_sq=phi_2_1_sq,
        helstrom_trace_distance=d_tr,
        linear_separation_bound=lin_bound,
    )
