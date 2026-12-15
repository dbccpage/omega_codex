"""Port of ``omega_solvers/src/continuous/solver_subgradient_l1.rs``.

Projected subgradient method minimising the L1 norm of the residual
``tau - B f`` over vertex potentials ``f``, where ``B`` is the oriented
edge-node incidence matrix (rows=edges, source=-1/target=+1). Implements the
``FixpointConverge`` protocol with diminishing step size and gauge centring.
"""

from __future__ import annotations

import math
from dataclasses import dataclass

import numpy as np

from .fixpoint import fixpoint_bounded_recursion
from .incidence_matrix import incidence_matrix


@dataclass
class SubgradientState:
    iteration: int
    potential: np.ndarray
    phi: float
    stationarity: float


class SubgradientL1Solver:
    def __init__(self, graph, tau_slice, step_size_init: float, tolerance: float):
        n_v = graph.num_nodes()
        n_e = len(graph.edges())
        if len(tau_slice) != n_e:
            raise ValueError("Dimension mismatch between tau and edges")

        b_i64 = incidence_matrix(n_v, graph.edges())
        self.graph = graph
        self.b = b_i64.astype(float)
        self.bt = self.b.T
        self.tau = np.array(tau_slice, dtype=float)
        self.step_size_init = step_size_init
        self.tolerance = tolerance

    def initial_state(self) -> SubgradientState:
        n_v = self.graph.num_nodes()
        return SubgradientState(
            iteration=0,
            potential=np.zeros(n_v),
            phi=float("inf"),  # f64::MAX sentinel; finiteness is what tests check
            stationarity=float("inf"),
        )

    def step(self, state: SubgradientState) -> SubgradientState:
        k = state.iteration
        f = state.potential

        # 1. residual r = tau - B f
        bf = self.b @ f
        residual = self.tau - bf

        # 2. current L1 norm (phi)
        phi = float(np.sum(np.abs(residual)))

        # 3. subgradient sign(r)
        sign_r = np.where(residual > 1e-15, 1.0, np.where(residual < -1e-15, -1.0, 0.0))

        # 4. direction B^T sign(r)
        grad = self.bt @ sign_r
        stationarity = float(np.linalg.norm(grad))

        # 5. diminishing step size eta_k = eta0 / sqrt(k+1)
        eta = self.step_size_init / math.sqrt(k + 1)

        # 6. update f_next = f + eta * grad
        next_f = f + eta * grad

        # 7. gauge correction: centre the potential (project off the 1-vector)
        mean = float(np.mean(next_f)) if next_f.size else 0.0
        next_f = next_f - mean

        return SubgradientState(
            iteration=k + 1,
            potential=next_f,
            phi=phi,
            stationarity=stationarity,
        )

    def has_converged(self, old: SubgradientState, new: SubgradientState) -> bool:
        return new.stationarity < self.tolerance


def solve_subgradient_l1_fixpoint(
    graph, tau, max_iterations: int, tolerance: float
) -> SubgradientState:
    solver = SubgradientL1Solver(graph, tau, 0.1, tolerance)
    initial = solver.initial_state()
    return fixpoint_bounded_recursion(solver, initial, max_iterations)


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/continuous/solver_subgradient_l1.rs
# Rust sha256: 3690d631b461ea83fb900873e50dd4299bf8387884ca62f2a6c0514a5977b14d
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402
from typing import Any  # noqa: E402


class _RustSurfaceMeta(type):
    def __getattr__(cls, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {cls.__name__}.{name} is not ported"
            )

        return unavailable


class _RustSurfaceObject(metaclass=_RustSurfaceMeta):
    def __getattr__(self, name: str) -> Any:
        if name.startswith("__") and name.endswith("__"):
            raise AttributeError(name)

        def unavailable(*args: Any, **kwargs: Any) -> Any:
            raise NotImplementedError(
                f"Behavioral method {type(self).__name__}.{name} is not ported"
            )

        return unavailable


def new(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/continuous/solver_subgradient_l1.rs::new"
    )


def initial_state(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``initial_state``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/continuous/solver_subgradient_l1.rs::initial_state"
    )


# END GENERATED RUST SURFACE
