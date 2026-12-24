"""Port of ``omega_solvers/src/certifiers/solver_l1_obstruction_witness.rs``.

Heuristic L1 obstruction proposal (NOT an L5 certificate). The ``try_from_core``
constructors are real and operate on a ported ``L1HodgeCoreOutput``. The
``L1ObstructionWitness.compute`` path delegates to ``solve_admm_consensus``,
which is archived in Rust, so it raises ``NotImplementedError`` for parity.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from typing import List

from .solver_compliance import SolverResult


def _check_core_lengths(core) -> None:
    # Silent zip truncation is not acceptable: require matching delta lengths.
    if len(core.delta_exact) != len(core.delta_irr):
        raise ValueError(
            f"core delta length mismatch: exact={len(core.delta_exact)} "
            f"irr={len(core.delta_irr)}"
        )


@dataclass
class L1ObstructionProposal:
    tau: List[float] = field(default_factory=list)
    potential: List[float] = field(default_factory=list)
    phi1: float = 0.0
    stationarity: float = 0.0
    heuristically_converged: bool = False

    @staticmethod
    def try_from_core(graph, core) -> SolverResult:
        _check_core_lengths(core)
        phi1 = sum(abs(x) for x in core.delta_irr)
        stationarity = 0.0  # placeholder, matching Rust
        proposal = L1ObstructionProposal(
            tau=[e + i for e, i in zip(core.delta_exact, core.delta_irr)],
            potential=list(core.f_star),
            phi1=phi1,
            stationarity=stationarity,
            heuristically_converged=True,
        )
        # Heuristic float solver -> NOT a certified result.
        return SolverResult.new_untrusted(proposal)


@dataclass
class L1ObstructionWitness:
    phi1: float = 0.0

    @staticmethod
    def try_from_core(graph, core) -> "L1ObstructionWitness":
        _check_core_lengths(core)
        phi1 = sum(abs(x) for x in core.delta_irr)
        return L1ObstructionWitness(phi1=phi1)

    @staticmethod
    def compute(
        graph, tau, max_iterations: int, tolerance: float
    ) -> "L1ObstructionWitness":
        if max_iterations <= 0:
            raise ValueError("max_iterations must be positive")
        if not math.isfinite(tolerance) or tolerance < 0:
            raise ValueError("tolerance must be finite and non-negative")
        # Delegates to solve_admm_consensus, which is archived in Rust.
        from .continuous.solver_admm_consensus import (
            AdmmConsensusConfig,
            solve_admm_consensus,
        )

        config = AdmmConsensusConfig(max_iterations=max_iterations, tolerance=tolerance)
        admm = solve_admm_consensus(graph, tau, config)
        phi1 = sum(abs(v) for v in admm.harmonic)
        return L1ObstructionWitness(phi1=phi1)


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/certifiers/solver_l1_obstruction_witness.rs
# Rust sha256: bfcfd8b28091544d1e96cce4c0c3068cea0651d3aa01eca65a23d42c3485d3d8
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


def try_from_core(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``try_from_core``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/certifiers/solver_l1_obstruction_witness.rs::try_from_core"
    )


def compute(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``compute``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/certifiers/solver_l1_obstruction_witness.rs::compute"
    )


# END GENERATED RUST SURFACE
