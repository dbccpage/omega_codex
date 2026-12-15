"""Port of ``omega_solvers/src/continuous/solver_l1_projector.rs``.

Delegates to ``topology::solve_l1_hodge_primal_dual``, which is ``unimplemented!()``
("Heuristic float-based solvers are deprecated") in the Rust source. The Python
``project`` therefore raises ``NotImplementedError`` for parity.
"""

from __future__ import annotations

from .topology.solver_hodge_primal_dual_decomp import solve_l1_hodge_primal_dual


class L1Projector:
    def __init__(self, max_iterations: int, tolerance: float):
        self.max_iterations = max_iterations
        self.tolerance = tolerance

    def project(self, graph, initial_tau):
        # Rust calls solve_l1_hodge(graph, tau, 1000, 1e-6) which is unimplemented.
        return solve_l1_hodge_primal_dual(graph, initial_tau, 1000, 1e-6)


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/continuous/solver_l1_projector.rs
# Rust sha256: ababf0c1ef9499bdb76a5bdb5ed3a69225f385f31e608ed0484540b1efe0a773
# Structural parity only; no behavioral or authority claim.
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
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/continuous/solver_l1_projector.rs::new"
    )


def project(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``project``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/continuous/solver_l1_projector.rs::project"
    )


# END GENERATED RUST SURFACE
