"""Port of ``omega_solvers/src/certifiers/quotient_separability_checker.rs``.

Logic ported faithfully, but it calls ``solve_l1_hodge_primal_dual`` (three
times) which is ``unimplemented!()`` in the Rust source -- so in Rust this
function panics. The Python port performs the same calls; the first one raises
``NotImplementedError`` for parity.
"""

from __future__ import annotations

from enum import Enum, auto
from typing import List

from .topology.solver_hodge_primal_dual_decomp import solve_l1_hodge_primal_dual


class SeparabilityStatus(Enum):
    Certified = auto()
    CoupledExactRepair = auto()
    StrictSubadditive = auto()


def check_quotient_separability(
    graph, tau, partition_a: List[int], partition_b: List[int], tol: float
) -> SeparabilityStatus:
    # Validate partition edge indices before any indexing (negative indices are
    # valid Python indices and would silently corrupt tau_a/tau_b).
    edge_count = len(graph.edges())
    for e in list(partition_a) + list(partition_b):
        if e < 0 or e >= edge_count:
            raise ValueError(
                f"partition edge index out of range: {e} (edges={edge_count})"
            )
    # Global problem (unwrap() in Rust -> panics here because Hodge is archived).
    out_global = solve_l1_hodge_primal_dual(graph, tau, 12000, 1e-10)
    phi_global = sum(abs(x) for x in out_global.delta_irr)

    tau_a = [0.0] * len(graph.edges())
    for e in partition_a:
        tau_a[e] = tau[e]
    out_a = solve_l1_hodge_primal_dual(graph, tau_a, 12000, 1e-10)
    phi_a = sum(abs(x) for x in out_a.delta_irr)

    tau_b = [0.0] * len(graph.edges())
    for e in partition_b:
        tau_b[e] = tau[e]
    out_b = solve_l1_hodge_primal_dual(graph, tau_b, 12000, 1e-10)
    phi_b = sum(abs(x) for x in out_b.delta_irr)

    if phi_global < (phi_a + phi_b) - tol:
        return SeparabilityStatus.StrictSubadditive

    for i in range(len(graph.edges())):
        expected_e = out_a.delta_exact[i] + out_b.delta_exact[i]
        if abs(out_global.delta_exact[i] - expected_e) > tol:
            return SeparabilityStatus.CoupledExactRepair

    return SeparabilityStatus.Certified
