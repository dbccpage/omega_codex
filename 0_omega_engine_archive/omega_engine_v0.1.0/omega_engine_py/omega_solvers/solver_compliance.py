"""Port of ``omega_solvers/src/solver_compliance.rs``.

Fact-only solver interface: ``Solver`` protocol, ``SolverResult``,
``SolverDiagnostics``, ``Certificate``/``CertificateKind``, ``SolverError``,
plus the runtime compliance assertions and the certificate -> trust link.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from enum import Enum, auto
from typing import Callable, Generic, List, Optional, Protocol, TypeVar

O = TypeVar("O")  # noqa: E741 - mirrors the Rust Solver<I, O> contract
W = TypeVar("W")
I = TypeVar("I", contravariant=True)  # noqa: E741 - mirrors Solver<I, O>


class SolverError(Exception):
    """Mirror of the Rust ``SolverError`` enum.

    Distinguished by ``kind`` so callers can match like the Rust enum variants.
    """

    NON_FINITE_INPUT = "NonFiniteInput"
    INFEASIBLE = "Infeasible"
    NUMERICAL_FAILURE = "NumericalFailure"

    def __init__(self, kind: str, message: str = ""):
        self.kind = kind
        self.message = message
        super().__init__(f"{kind}: {message}" if message else kind)

    @classmethod
    def non_finite_input(cls) -> "SolverError":
        return cls(cls.NON_FINITE_INPUT)

    @classmethod
    def infeasible(cls) -> "SolverError":
        return cls(cls.INFEASIBLE)

    @classmethod
    def numerical_failure(cls, message: str) -> "SolverError":
        return cls(cls.NUMERICAL_FAILURE, message)

    def __eq__(self, other):
        return (
            isinstance(other, SolverError)
            and self.kind == other.kind
            and self.message == other.message
        )

    def __hash__(self):
        return hash((self.kind, self.message))


class CertificateKind(Enum):
    UnsatCore = auto()
    DualWitness = auto()
    PrimalWitness = auto()
    Eigenpair = auto()
    FlowCut = auto()


@dataclass(eq=True)
class Certificate:
    kind: CertificateKind
    payload: bytes = b""

    def as_dict(self) -> dict:
        """JSON-stable serialization: certificate kind BY NAME (not Enum auto() int)."""
        return {"kind": self.kind.name, "payload_len": len(self.payload)}


@dataclass(eq=True)
class SolverDiagnostics:
    converged: bool
    primal_residual: Optional[float] = None
    dual_residual: Optional[float] = None
    primal_dual_gap: Optional[float] = None
    iteration_count: Optional[int] = None
    tolerance: Optional[float] = None
    certificates: List[Certificate] = field(default_factory=list)


@dataclass(eq=True)
class SolverResult(Generic[O]):
    value: O
    diagnostics: SolverDiagnostics

    @classmethod
    def new_with_diagnostics(
        cls, value: O, diagnostics: SolverDiagnostics
    ) -> "SolverResult[O]":
        return cls(value=value, diagnostics=diagnostics)

    @classmethod
    def new_certified(
        cls, value: O, diagnostics: SolverDiagnostics
    ) -> "SolverResult[O]":
        """Compatibility alias; diagnostics are evidence, not authority."""
        return cls.new_with_diagnostics(value, diagnostics)

    @classmethod
    def new_untrusted(cls, value: O) -> "SolverResult[O]":
        return cls(
            value=value,
            diagnostics=SolverDiagnostics(
                converged=False,
                primal_residual=None,
                dual_residual=None,
                primal_dual_gap=None,
                iteration_count=None,
                tolerance=None,
                certificates=[],
            ),
        )


class Solver(Protocol[I, O]):
    """Trait ``Solver<I, O>``: ``solve(input) -> SolverResult`` (raises SolverError)."""

    def solve(self, input: I) -> SolverResult[O]:  # pragma: no cover - protocol
        ...


# ----- runtime compliance assertions -----------------------------------------


def assert_deterministic(solver, input) -> None:
    r1 = solver.solve(input)
    r2 = solver.solve(input)
    if r1 != r2:
        raise AssertionError("Solver is non-deterministic on identical input")


def assert_disclosure(res: SolverResult) -> None:
    d = res.diagnostics
    if not d.converged:
        if d.primal_residual is None and d.dual_residual is None:
            raise AssertionError("Approximate solver did not disclose residuals")
        if d.iteration_count is None:
            raise AssertionError("Approximate solver did not disclose iteration_count")


def assert_non_finite_rejected(solver, bad_input) -> None:
    try:
        solver.solve(bad_input)
    except SolverError as e:
        if e.kind == SolverError.NON_FINITE_INPUT:
            return
    raise AssertionError("Solver did not reject non-finite input")


def assert_repeated_same_input(solver, input, runs: int) -> None:
    baseline = solver.solve(input)
    for _ in range(runs):
        out = solver.solve(input)
        if out != baseline:
            raise AssertionError(
                "Hidden state detected: output drift on identical input"
            )


def assert_canonical_equivalent_input(
    solver, input_a, input_b, canonicalize_out: Callable
) -> None:
    out_a = solver.solve(input_a)
    out_b = solver.solve(input_b)
    if canonicalize_out(out_a.value) != canonicalize_out(out_b.value):
        raise AssertionError("Equivalent inputs yielded non-equivalent outputs")


# ----- certificate -> trust link ---------------------------------------------


@dataclass
class TrustPolicy:
    required_certificates: List[CertificateKind] = field(default_factory=list)
    allow_approximate: bool = False
    max_residual: Optional[float] = None


class TrustDecision:
    """Mirror of the Rust ``TrustDecision`` enum."""

    def __init__(self, trusted: bool, reason: str = ""):
        self.trusted = trusted
        self.reason = reason

    @classmethod
    def new_trusted(cls) -> "TrustDecision":
        return cls(True)

    @classmethod
    def untrusted(cls, reason: str) -> "TrustDecision":
        return cls(False, reason)

    def __eq__(self, other):
        return (
            isinstance(other, TrustDecision)
            and self.trusted == other.trusted
            and self.reason == other.reason
        )


def decide_trust(res: SolverResult, policy: TrustPolicy) -> TrustDecision:
    for req in policy.required_certificates:
        if not any(c.kind == req for c in res.diagnostics.certificates):
            return TrustDecision.untrusted(f"Missing required certificate kind: {req}")
    if not res.diagnostics.converged and not policy.allow_approximate:
        return TrustDecision.untrusted("Approximate solution not allowed")
    # Numeric-domain firewall: a NaN residual passes ``r > max`` (NaN comparisons
    # are False), so validate finiteness and sign BEFORE the policy gate.
    for r in (
        res.diagnostics.primal_residual,
        res.diagnostics.dual_residual,
        res.diagnostics.primal_dual_gap,
    ):
        if r is None:
            continue
        if not math.isfinite(r):
            return TrustDecision.untrusted("Non-finite residual or gap")
        if r < 0:
            return TrustDecision.untrusted("Negative residual or gap")
        if policy.max_residual is not None and r > policy.max_residual:
            return TrustDecision.untrusted("Residual or gap exceeds policy")
    return TrustDecision.new_trusted()


class TrustRefusal(Exception):
    """Typed refusal raised when untrusted solver output must not be used."""


def enforce_trust_or_refuse(decision: TrustDecision) -> None:
    if not decision.trusted:
        raise TrustRefusal(
            f"Untrusted solver output; refusing to compute Φ₁/Γ₂: {decision.reason}"
        )


# BEGIN GENERATED RUST SURFACE
# Rust source: omega_engine/crates/omega_solvers/src/solver_compliance.rs
# Rust sha256: 7a6e8d1d1c603b46c3e6c7e8130b5b657175acfdee48566e08f845be2996d3bf
# Structural parity only; no behavioral or authority claim.
from dataclasses import dataclass  # noqa: E402
from enum import Enum  # noqa: E402
from typing import Any, Protocol  # noqa: E402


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


class SolverSealed(Protocol):
    """Structural protocol for Rust trait ``SolverSealed``."""

    pass


def new_with_diagnostics(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new_with_diagnostics``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/solver_compliance.rs::new_with_diagnostics"
    )


def new_untrusted(*args: Any, **kwargs: Any) -> Any:
    """Structural mirror of Rust callable ``new_untrusted``."""

    raise NotImplementedError(
        "Behavioral port not implemented; Rust authority: omega_engine/crates/omega_solvers/src/solver_compliance.rs::new_untrusted"
    )


# END GENERATED RUST SURFACE
