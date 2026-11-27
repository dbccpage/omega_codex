"""Solver evidence records for gr_l1.domain.

AuthorityEffect: None.
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from enum import Enum, auto
from typing import Generic, Optional, Protocol, TypeVar

from gr_l1.domain.result import DomainError, Err, Ok, Result

AUTHORITY_EFFECT_NONE = "None"
EVIDENCE_ONLY = "EvidenceOnly"

InputT = TypeVar("InputT", contravariant=True)
OutputT = TypeVar("OutputT")


class SolverError(Exception):
    NON_FINITE_INPUT = "NonFiniteInput"
    INFEASIBLE = "Infeasible"
    NUMERICAL_FAILURE = "NumericalFailure"

    def __init__(self, kind: str, message: str = "") -> None:
        self.kind = kind
        self.message = message
        super().__init__(f"{kind}: {message}" if message else kind)

    @classmethod
    def non_finite_input(cls) -> SolverError:
        return cls(cls.NON_FINITE_INPUT)

    @classmethod
    def infeasible(cls) -> SolverError:
        return cls(cls.INFEASIBLE)

    @classmethod
    def numerical_failure(cls, message: str) -> SolverError:
        return cls(cls.NUMERICAL_FAILURE, message)

    def __eq__(self, other: object) -> bool:
        return (
            type(self) is type(other)
            and isinstance(other, SolverError)
            and self.kind == other.kind
            and self.message == other.message
        )

    def __hash__(self) -> int:
        return hash((self.kind, self.message))


class CertificateKind(Enum):
    UnsatCore = auto()
    DualWitness = auto()
    PrimalWitness = auto()
    Eigenpair = auto()
    FlowCut = auto()


@dataclass(frozen=True)
class Certificate:
    kind: CertificateKind
    payload: bytes = b""
    verification_status: str = field(default="Unverified", init=False)
    evidence_class: str = field(default=EVIDENCE_ONLY, init=False)
    authority_effect: str = field(default=AUTHORITY_EFFECT_NONE, init=False)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, Certificate):
            return False
        return (self.kind, self.payload, self.verification_status) == (
            other.kind,
            other.payload,
            other.verification_status,
        )

    def as_dict(self) -> dict[str, object]:
        return {
            "kind": self.kind.name,
            "payload_len": len(self.payload),
            "verification_status": self.verification_status,
        }


@dataclass(frozen=True)
class SolverDiagnostics:
    converged: bool
    primal_residual: Optional[float] = None
    dual_residual: Optional[float] = None
    primal_dual_gap: Optional[float] = None
    iteration_count: Optional[int] = None
    tolerance: Optional[float] = None
    certificates: tuple[Certificate, ...] = ()
    evidence_class: str = field(default=EVIDENCE_ONLY, init=False)
    authority_effect: str = field(default=AUTHORITY_EFFECT_NONE, init=False)

    def __post_init__(self) -> None:
        object.__setattr__(self, "certificates", tuple(self.certificates))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SolverDiagnostics):
            return False
        return (
            self.converged,
            self.primal_residual,
            self.dual_residual,
            self.primal_dual_gap,
            self.iteration_count,
            self.tolerance,
            self.certificates,
        ) == (
            other.converged,
            other.primal_residual,
            other.dual_residual,
            other.primal_dual_gap,
            other.iteration_count,
            other.tolerance,
            other.certificates,
        )


@dataclass(frozen=True)
class SolverResult(Generic[OutputT]):
    value: OutputT
    diagnostics: SolverDiagnostics
    evidence_class: str = field(default=EVIDENCE_ONLY, init=False)
    authority_effect: str = field(default=AUTHORITY_EFFECT_NONE, init=False)

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, SolverResult):
            return False
        return bool((self.value, self.diagnostics) == (other.value, other.diagnostics))

    @classmethod
    def new_with_diagnostics(
        cls,
        value: OutputT,
        diagnostics: SolverDiagnostics,
    ) -> SolverResult[OutputT]:
        return cls(value=value, diagnostics=diagnostics)

    @classmethod
    def try_new_certified(
        cls,
        value: OutputT,
        diagnostics: SolverDiagnostics,
    ) -> Result[SolverResult[OutputT], DomainError]:
        """Construct a certified SolverResult when convergence, certificates, and gap hold."""
        if not isinstance(diagnostics, SolverDiagnostics):
            return Err(
                DomainError("INVALID_DIAGNOSTICS", "diagnostics must be SolverDiagnostics"),
                refusal=True,
            )
        if not diagnostics.converged:
            return Err(
                DomainError("NOT_CONVERGED", "cannot certify non-converged solver output"),
                refusal=True,
            )
        if not diagnostics.certificates or any(
            not isinstance(cert, Certificate) or len(cert.payload) == 0
            for cert in diagnostics.certificates
        ):
            return Err(
                DomainError(
                    "MISSING_CERTIFICATE_WITNESS",
                    "certified output requires at least one non-empty Certificate payload",
                ),
                refusal=True,
            )
        gap = diagnostics.primal_dual_gap
        if gap is not None:
            if not math.isfinite(gap) or gap < 0.0:
                return Err(
                    DomainError("INVALID_GAP", f"primal_dual_gap must be finite >= 0, got {gap}"),
                    refusal=True,
                )
            tol = diagnostics.tolerance
            if tol is not None and (not math.isfinite(tol) or gap > tol):
                return Err(
                    DomainError("DUALITY_GAP_EXCEEDED", f"primal_dual_gap {gap} > tol {tol}"),
                    refusal=True,
                )
        return Ok(cls(value=value, diagnostics=diagnostics))

    @classmethod
    def new_certified(
        cls,
        value: OutputT,
        diagnostics: SolverDiagnostics,
    ) -> SolverResult[OutputT]:
        res = cls.try_new_certified(value, diagnostics)
        if isinstance(res, Err):
            raise ValueError(res.error.message)
        return res.value

    @classmethod
    def new_untrusted(cls, value: OutputT) -> SolverResult[OutputT]:
        return cls(value=value, diagnostics=SolverDiagnostics(converged=False))


class Solver(Protocol[InputT, OutputT]):
    def solve(self, problem: InputT) -> SolverResult[OutputT]: ...


__all__ = [
    "AUTHORITY_EFFECT_NONE",
    "Certificate",
    "CertificateKind",
    "EVIDENCE_ONLY",
    "Solver",
    "SolverDiagnostics",
    "SolverError",
    "SolverResult",
]
