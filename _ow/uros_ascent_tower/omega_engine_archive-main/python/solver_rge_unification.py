"""Port of ``omega_solvers/src/algebra/solver_rge_unification.rs``.

Determines unification scale and SUSY scale constraints structurally.
Solves exact linear system for 1-loop RG flows across thresholds.
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Optional


@dataclass
class BetaCoefficients:
    """One-loop beta function coefficients for gauge couplings."""

    b1: float
    b2: float
    b3: float


@dataclass
class RGESolverConfig:
    """Input parameters for RGE unification at M_Z."""

    alpha_em_inv_mz: float
    sin2_theta_w_mz: float
    alpha_s_mz: float
    m_z: float
    target_alpha_gut_inv: Optional[float] = None


@dataclass
class RGEUnificationResult:
    """Output of the RGE unification solver."""

    m_gut: float
    m_susy: float
    alpha_gut_inv: float
    is_unified: bool


class RGEUnificationSolver:
    """Solves exactly for M_SUSY and M_GUT given beta functions and a target 1/alpha_GUT."""

    def __init__(
        self,
        config: RGESolverConfig,
        beta_low: BetaCoefficients,
        beta_high: BetaCoefficients,
    ) -> None:
        self.config = config
        self.beta_low = beta_low
        self.beta_high = beta_high

    def solve_for_scales(self, target_alpha_gut_inv: float) -> RGEUnificationResult:
        """Solve for M_SUSY and M_GUT given target 1/alpha_GUT.

        Raises ``ValueError`` on degenerate beta functions.
        """
        a1_mz = (
            (3.0 / 5.0)
            * self.config.alpha_em_inv_mz
            * (1.0 - self.config.sin2_theta_w_mz)
        )
        a2_mz = self.config.alpha_em_inv_mz * self.config.sin2_theta_w_mz

        k = 1.0 / (2.0 * math.pi)

        det = (
            self.beta_high.b1 * self.beta_low.b2 - self.beta_high.b2 * self.beta_low.b1
        )
        if abs(det) < 1e-9:
            raise ValueError("Degenerate beta functions, cannot invert scales")

        c1 = (a1_mz - target_alpha_gut_inv) / k
        c2 = (a2_mz - target_alpha_gut_inv) / k

        x = (c1 * self.beta_low.b2 - c2 * self.beta_low.b1) / det
        y = (self.beta_high.b1 * c2 - self.beta_high.b2 * c1) / det

        m_susy = self.config.m_z * math.exp(y)
        m_gut = m_susy * math.exp(x)

        return RGEUnificationResult(
            m_gut=m_gut,
            m_susy=m_susy,
            alpha_gut_inv=target_alpha_gut_inv,
            is_unified=True,
        )


__all__ = [
    "BetaCoefficients",
    "RGESolverConfig",
    "RGEUnificationResult",
    "RGEUnificationSolver",
]

# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/algebra/solver_rge_unification.rs
# Rust sha256: 07ab263617ca202c7901da9798eed9d71677461374a4ea33bd1bdd0069e566e7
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
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_rge_unification.rs::new"
    )


def solve_for_scales(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``solve_for_scales``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/algebra/solver_rge_unification.rs::solve_for_scales"
    )


# END GENERATED RUST SURFACE
