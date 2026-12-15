"""Bounded Omega entry contract (Rust: ``omega_pipelines::runtime``).

Hash-only prompt identity, distinct producer/evaluator roles, typed upper-role
handoffs. Cannot mint authority — always ``AuthorityEffect.None``.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from hashlib import blake2b
from typing import List, Optional, Sequence


class AuthorityEffect(str, Enum):
    None_ = "None"
    Refused = "Refused"
    Uncertified = "Uncertified"


class OmegaTerminal(str, Enum):
    Completed = "Completed"
    Refused = "Refused"
    OpenResidual = "OpenResidual"
    NoPacket = "NoPacket"
    BudgetExhausted = "BudgetExhausted"
    InfrastructureFailure = "InfrastructureFailure"
    Halted = "Halted"


class OmegaRole(str, Enum):
    Admission = "Admission"
    Producer = "Producer"
    IndependentEvaluator = "IndependentEvaluator"
    Gtfoc = "Gtfoc"
    Dda = "Dda"
    Gtfda = "Gtfda"
    Gtmur = "Gtmur"
    Gtor = "Gtor"
    Gttc = "Gttc"
    Gtta = "Gtta"
    GtlaGovernance = "GtlaGovernance"
    Q = "Q"


class RequestedEffect(str, Enum):
    None_ = "None"
    Evidence = "Evidence"
    Artifact = "Artifact"
    StateChange = "StateChange"
    Authority = "Authority"


class TraceStage(str, Enum):
    Admit = "Admit"
    Produce = "Produce"
    Evaluate = "Evaluate"
    Terminalize = "Terminalize"


@dataclass(frozen=True)
class ContentHash:
    digest: bytes

    @staticmethod
    def domain_separated(domain: bytes, value: bytes) -> "ContentHash":
        h = blake2b(digest_size=32)
        h.update(domain)
        h.update(b"\0")
        h.update(value)
        return ContentHash(h.digest())

    def hex(self) -> str:
        return self.digest.hex()


@dataclass(frozen=True)
class PromptIdentity:
    hash: ContentHash

    @staticmethod
    def from_prompt(prompt: str) -> Optional["PromptIdentity"]:
        if not prompt.strip():
            return None
        return PromptIdentity(
            ContentHash.domain_separated(
                b"omega.prompt-identity.v1", prompt.encode("utf-8")
            )
        )


@dataclass(frozen=True)
class OmegaBudgets:
    max_repairs: int
    max_operator_calls: int


@dataclass
class ProblemPacket:
    prompt_identity: PromptIdentity
    carrier: str
    regime: str
    assumptions: List[str]
    constraints: List[str]
    observer: str
    budgets: OmegaBudgets
    context_refs: List[str]
    requested_effect: RequestedEffect
    permitted_operators: List[str]

    @staticmethod
    def from_prompt(
        prompt: str,
        *,
        carrier: str,
        regime: str,
        observer: str,
        budgets: OmegaBudgets,
        permitted_operators: Sequence[str],
        assumptions: Optional[List[str]] = None,
        constraints: Optional[List[str]] = None,
        context_refs: Optional[List[str]] = None,
        requested_effect: RequestedEffect = RequestedEffect.None_,
    ) -> Optional["ProblemPacket"]:
        identity = PromptIdentity.from_prompt(prompt)
        if identity is None:
            return None
        if not carrier.strip() or not regime.strip() or not observer.strip():
            return None
        if not permitted_operators:
            return None
        return ProblemPacket(
            prompt_identity=identity,
            carrier=carrier,
            regime=regime,
            assumptions=list(assumptions or []),
            constraints=list(constraints or []),
            observer=observer,
            budgets=budgets,
            context_refs=list(context_refs or []),
            requested_effect=requested_effect,
            permitted_operators=list(permitted_operators),
        )


@dataclass
class OmegaResult:
    """Canonical runtime result. Always evidence-only in this package."""

    terminal: OmegaTerminal
    authority_effect: AuthorityEffect = AuthorityEffect.None_
    roles_seen: List[OmegaRole] = field(default_factory=list)
    stages: List[TraceStage] = field(default_factory=list)
    residual: Optional[str] = None


def run_omega(packet: ProblemPacket) -> OmegaResult:
    """
    Bounded fail-closed shadow of ``run_omega``.

    Validates the packet shape and returns an open residual with no authority.
    Full producer/evaluator orchestration lives in the Rust host path.
    """
    if packet.requested_effect is RequestedEffect.Authority:
        return OmegaResult(
            terminal=OmegaTerminal.Refused,
            authority_effect=AuthorityEffect.None_,
            residual="AuthorityEffectRequested",
            stages=[TraceStage.Admit],
        )
    return OmegaResult(
        terminal=OmegaTerminal.OpenResidual,
        authority_effect=AuthorityEffect.None_,
        roles_seen=[OmegaRole.Admission],
        stages=[TraceStage.Admit],
        residual="PythonShadowNoLiveOrchestration",
    )


__all__ = [
    "AuthorityEffect",
    "OmegaTerminal",
    "OmegaRole",
    "RequestedEffect",
    "TraceStage",
    "ContentHash",
    "PromptIdentity",
    "OmegaBudgets",
    "ProblemPacket",
    "OmegaResult",
    "run_omega",
]
