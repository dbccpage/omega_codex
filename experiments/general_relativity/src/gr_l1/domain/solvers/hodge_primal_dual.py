"""Port of omega_solvers/src/topology/solver_hodge_primal_dual_decomp.rs.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Optional

from gr_l1.domain.result import DomainError, Err, Result
from gr_l1.domain.solvers.evidence import SolverResult
from gr_l1.domain.solvers.q_obstruction import (
    QObstructionInputDegree1,
    QObstructionSolver,
    QSpectralReceipt,
    degree1_hodge_laplacian,
    solve_degree1,
)

DEFAULT_MAX_ITER = 8000
DEFAULT_TOL = 1e-10
PHI_EPS = 1e-8

_ARCHIVED = "Heuristic float-based solvers are deprecated. Use Exact Obstruction Calculus."


@dataclass
class Topology:
    """Topology enum: either a graph, or an independent edge count."""

    graph: Optional[Any] = None
    num_edges_independent: Optional[int] = None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Topology):
            return False
        return (self.graph, self.num_edges_independent) == (
            other.graph,
            other.num_edges_independent,
        )

    @staticmethod
    def from_graph(graph: Any) -> Topology:
        return Topology(graph=graph)

    @staticmethod
    def independent(num_edges: int) -> Topology:
        if isinstance(num_edges, bool) or not isinstance(num_edges, int) or num_edges < 0:
            raise ValueError("num_edges must be a non-negative integer (not bool)")
        return Topology(num_edges_independent=num_edges)

    def num_edges(self) -> int:
        if self.graph is not None:
            return len(self.graph.edges())
        return int(self.num_edges_independent or 0)


@dataclass
class CoreDiagnostics:
    reconstruction_error: float
    dual_stationary: bool
    box_feasible: bool
    kkt_like: bool
    iterations_executed: int
    numerically_converged: bool

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, CoreDiagnostics):
            return False
        return (
            self.reconstruction_error,
            self.dual_stationary,
            self.box_feasible,
            self.kkt_like,
            self.iterations_executed,
            self.numerically_converged,
        ) == (
            other.reconstruction_error,
            other.dual_stationary,
            other.box_feasible,
            other.kkt_like,
            other.iterations_executed,
            other.numerically_converged,
        )


@dataclass
class QuotientDecomposition:
    exact: list[float] = field(default_factory=list)
    irreducible: list[float] = field(default_factory=list)
    vertex_potential: list[float] = field(default_factory=list)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, QuotientDecomposition):
            return False
        return (self.exact, self.irreducible, self.vertex_potential) == (
            other.exact,
            other.irreducible,
            other.vertex_potential,
        )


@dataclass
class HarmonicDecomposition:
    exact: list[float] = field(default_factory=list)
    vertex_potential: list[float] = field(default_factory=list)
    harmonic: list[float] = field(default_factory=list)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, HarmonicDecomposition):
            return False
        return (self.exact, self.vertex_potential, self.harmonic) == (
            other.exact,
            other.vertex_potential,
            other.harmonic,
        )


@dataclass
class L1HodgeCoreOutput:
    f_star: list[float] = field(default_factory=list)
    delta_exact: list[float] = field(default_factory=list)
    delta_irr: list[float] = field(default_factory=list)
    dual_witness: list[float] = field(default_factory=list)
    diagnostics: Optional[CoreDiagnostics] = None

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, L1HodgeCoreOutput):
            return False
        return (
            self.f_star,
            self.delta_exact,
            self.delta_irr,
            self.dual_witness,
            self.diagnostics,
        ) == (
            other.f_star,
            other.delta_exact,
            other.delta_irr,
            other.dual_witness,
            other.diagnostics,
        )


def _deprecated_heuristic_refusal() -> Err[DomainError]:
    return Err(DomainError("DEPRECATED_HEURISTIC_SOLVER", _ARCHIVED), refusal=True)


def quotient_decomposition(
    topology: Any, delta: Any
) -> Result[QuotientDecomposition, DomainError]:
    del topology, delta
    return _deprecated_heuristic_refusal()


def irreducible_representative(
    topology: Any, delta: Any
) -> Result[list[float], DomainError]:
    del topology, delta
    return _deprecated_heuristic_refusal()


def irreducible_l1_obstruction(
    graph: Any, tau: Any, config: Any
) -> Result[QuotientDecomposition, DomainError]:
    del graph, tau, config
    return _deprecated_heuristic_refusal()


def compute_l2_hodge_graph(
    graph: Any, tau: Any
) -> Result[QuotientDecomposition, DomainError]:
    del graph, tau
    return _deprecated_heuristic_refusal()


def compute_l2_hodge_independent(
    topology: Any, tau: Any
) -> Result[QuotientDecomposition, DomainError]:
    del topology, tau
    return _deprecated_heuristic_refusal()


def chambolle_pock_l1_hodge(
    topology: Any, tau: Any, max_iter: int, tol: float
) -> Result[L1HodgeCoreOutput, DomainError]:
    del topology, tau, max_iter, tol
    return _deprecated_heuristic_refusal()


def solve_l1_hodge_primal_dual(
    topology: Any, tau: Any, max_iter: int, tol: float
) -> Result[L1HodgeCoreOutput, DomainError]:
    del topology, tau, max_iter, tol
    return _deprecated_heuristic_refusal()


def solve_l1_hodge(
    topology: Any, tau: Any
) -> Result[QuotientDecomposition, DomainError]:
    del topology, tau
    return _deprecated_heuristic_refusal()


SpectralHodgeInput = QObstructionInputDegree1


def spectral_hodge_laplacian(input_data: SpectralHodgeInput) -> Any:
    """Build the finite l2 degree-1 Hodge Laplacian in topology space."""
    return degree1_hodge_laplacian(input_data)


def solve_spectral_hodge(
    input_data: SpectralHodgeInput,
    solver: QObstructionSolver | None = None,
) -> SolverResult[QSpectralReceipt]:
    """Solve the finite degree-1 Hodge spectrum through the canonical Q kernel."""
    return solve_degree1(solver or QObstructionSolver(), input_data)


__all__ = [
    "CoreDiagnostics",
    "DEFAULT_MAX_ITER",
    "DEFAULT_TOL",
    "HarmonicDecomposition",
    "L1HodgeCoreOutput",
    "PHI_EPS",
    "QuotientDecomposition",
    "SpectralHodgeInput",
    "Topology",
    "chambolle_pock_l1_hodge",
    "compute_l2_hodge_graph",
    "compute_l2_hodge_independent",
    "irreducible_l1_obstruction",
    "irreducible_representative",
    "quotient_decomposition",
    "solve_l1_hodge",
    "solve_l1_hodge_primal_dual",
    "solve_spectral_hodge",
    "spectral_hodge_laplacian",
]
