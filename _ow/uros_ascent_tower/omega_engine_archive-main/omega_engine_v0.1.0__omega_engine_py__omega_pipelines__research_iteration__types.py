"""Typed public contracts for OmegaResearchIterationPipeline.

Frozen, slotted dataclasses and enums only. No heterogeneous Any payloads.
AuthorityEffect remains None on every evidence-bearing surface.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import hashlib
import json
import re
from pathlib import PurePosixPath
from typing import Any, Mapping

from omega_contract_core.kinds import AuthorityEffect
from omega_research_engine.evaluation import (
    GateReceipt,
    ResearchEvaluation,
    ResearchTerminal,
)
from omega_symbol_game.research_packets import (
    ResearchProposal,
    ResearchSeedPacket,
    digest_payload,
)

_SHA256 = re.compile(r"^[0-9a-f]{64}$")


def require_sha256(value: str, label: str) -> str:
    if not isinstance(value, str) or _SHA256.fullmatch(value) is None:
        raise ValueError(f"{label} must be a lowercase SHA-256 digest")
    return value


def require_relative_posix(value: str, label: str) -> str:
    path = PurePosixPath(value)
    if not value or path.is_absolute() or ".." in path.parts or "\\" in value:
        raise ValueError(f"{label} must be a normalized relative POSIX path")
    return value


def require_nonempty(value: str, label: str) -> str:
    stripped = value.strip() if isinstance(value, str) else ""
    if not stripped:
        raise ValueError(f"{label} must be a nonempty string")
    return stripped


class IterationTargetKind(str, Enum):
    PROPOSAL = "proposal"
    PAPER = "paper"
    PROGRAM = "program"


class IterationState(str, Enum):
    PLANNED = "planned"
    RUNNING = "running"
    CANDIDATE = "candidate"
    BLOCKED = "blocked"
    READY_FOR_HUMAN_REVIEW = "ready_for_human_review"
    LANDED = "landed"
    MAINTENANCE_FAILED = "maintenance_failed"
    COMPLETED = "completed"
    REFUSED = "refused"


class AgentRole(str, Enum):
    PRODUCER = "producer"
    EVALUATOR = "evaluator"
    ADVERSARY = "adversary"
    MAINTENANCE = "maintenance"
    HOST = "host"


class RefusalCode(str, Enum):
    ORPHAN_PROPOSAL = "orphan_proposal"
    SEED_MISMATCH = "seed_mismatch"
    SELF_REVIEW = "self_review"
    SAME_PROVIDER_REVIEW = "same_provider_review"
    SAME_MODEL_REVIEW = "same_model_review"
    INVALID_TARGET = "invalid_target"
    MISSING_PAPERS = "missing_papers"
    HASH_COLLISION = "hash_collision"
    FULL_PROTOCOL_MULTI = "full_protocol_multi"
    LANDING_MISMATCH = "landing_mismatch"
    LANDING_NOT_CANDIDATE = "landing_not_candidate"
    MAINTENANCE_NOT_LANDED = "maintenance_not_landed"
    MUTUALLY_EXCLUSIVE_INPUT = "mutually_exclusive_input"
    UNSUPPORTED = "unsupported"


class OutcomeKind(str, Enum):
    PROPOSAL = "proposal"
    PAPER = "paper"
    PROGRAM = "program"
    REFUSAL = "refusal"


class MaintenanceStatus(str, Enum):
    PASS = "pass"
    CHECK_FAILURE = "check_failure"
    INFRASTRUCTURE_FAILURE = "infrastructure_failure"


@dataclass(frozen=True, slots=True)
class AgentIdentity:
    provider_id: str
    model_id: str
    agent_id: str
    role: AgentRole

    def __post_init__(self) -> None:
        object.__setattr__(
            self, "provider_id", require_nonempty(self.provider_id, "provider_id")
        )
        object.__setattr__(
            self, "model_id", require_nonempty(self.model_id, "model_id")
        )
        object.__setattr__(
            self, "agent_id", require_nonempty(self.agent_id, "agent_id")
        )
        if not isinstance(self.role, AgentRole):
            raise TypeError("role must be an AgentRole")

    def canonical_payload(self) -> dict[str, str]:
        return {
            "provider_id": self.provider_id,
            "model_id": self.model_id,
            "agent_id": self.agent_id,
            "role": self.role.value,
        }

    def conflicts_with_strict_reviewer(
        self, other: "AgentIdentity"
    ) -> RefusalCode | None:
        """Strict adversarial eligibility: distinct provider AND distinct model."""
        if self.agent_id == other.agent_id:
            return RefusalCode.SELF_REVIEW
        if self.provider_id == other.provider_id:
            return RefusalCode.SAME_PROVIDER_REVIEW
        if self.model_id == other.model_id:
            return RefusalCode.SAME_MODEL_REVIEW
        return None


@dataclass(frozen=True, slots=True)
class ProposalEnvelope:
    """Seed packet + bound research proposal + evaluator identity/receipts.

    A proposal cannot be evaluated alone. Orphan JSON without a seed is refused.
    """

    seed: ResearchSeedPacket
    proposal: ResearchProposal
    evaluator: AgentIdentity
    external_receipts: tuple[GateReceipt, ...] = ()
    schema_version: str = "omega.proposal_envelope.v1"

    def __post_init__(self) -> None:
        if not isinstance(self.seed, ResearchSeedPacket):
            raise TypeError("seed must be a ResearchSeedPacket")
        if not isinstance(self.proposal, ResearchProposal):
            raise TypeError("proposal must be a ResearchProposal")
        if not isinstance(self.evaluator, AgentIdentity):
            raise TypeError("evaluator must be an AgentIdentity")
        if self.evaluator.role not in (
            AgentRole.EVALUATOR,
            AgentRole.ADVERSARY,
            AgentRole.HOST,
        ):
            raise ValueError("evaluator identity must use an evaluator-capable role")
        if self.proposal.seed_sha256 != self.seed.packet_sha256:
            raise ValueError(
                "proposal is not bound to the seed packet (seed_sha256 mismatch)"
            )
        if self.seed.authority_effect is not AuthorityEffect.None_:
            raise ValueError("seed must carry AuthorityEffect::None")
        if self.proposal.authority_effect is not AuthorityEffect.None_:
            raise ValueError("proposal must carry AuthorityEffect::None")

    @property
    def envelope_sha256(self) -> str:
        return digest_payload(
            {
                "schema_version": self.schema_version,
                "seed_sha256": self.seed.packet_sha256,
                "proposal_sha256": self.proposal.proposal_sha256,
                "evaluator": self.evaluator.canonical_payload(),
                "external_receipts": [
                    r.canonical_payload() for r in self.external_receipts
                ],
            }
        )


@dataclass(frozen=True, slots=True)
class PaperTarget:
    path: str
    source_sha256: str
    absolute_path: str
    expected_sha256: str | None = None
    corpus_sha256: str | None = None

    def __post_init__(self) -> None:
        require_sha256(self.source_sha256, "source_sha256")
        if self.expected_sha256 is not None:
            require_sha256(self.expected_sha256, "expected_sha256")
        if self.corpus_sha256 is not None:
            require_sha256(self.corpus_sha256, "corpus_sha256")
        if not self.path or not self.absolute_path:
            raise ValueError("paper target needs path and absolute_path")

    def job_material(self) -> dict[str, Any]:
        return {
            "kind": IterationTargetKind.PAPER.value,
            "path": self.path,
            "source_sha256": self.source_sha256,
            "expected_sha256": self.expected_sha256,
            "corpus_sha256": self.corpus_sha256,
        }


@dataclass(frozen=True, slots=True)
class ResearchProgramSpec:
    root: str
    paper_paths: tuple[str, ...]
    paper_absolute_paths: tuple[str, ...]
    paper_sha256s: tuple[str, ...]
    corpus_sha256: str
    manifest_supplied: bool
    include_rules: str
    exclude_directories: tuple[str, ...]

    def __post_init__(self) -> None:
        require_sha256(self.corpus_sha256, "corpus_sha256")
        if not self.paper_paths:
            raise ValueError("research program must admit at least one paper")
        if not (
            len(self.paper_paths)
            == len(self.paper_absolute_paths)
            == len(self.paper_sha256s)
        ):
            raise ValueError("program paper path/hash lists must be aligned")
        for path in self.paper_paths:
            require_relative_posix(path, "program paper path")
        for digest in self.paper_sha256s:
            require_sha256(digest, "program paper hash")

    def paper_targets(self) -> tuple[PaperTarget, ...]:
        return tuple(
            PaperTarget(
                path=rel,
                source_sha256=digest,
                absolute_path=abs_path,
                corpus_sha256=self.corpus_sha256,
            )
            for rel, abs_path, digest in zip(
                self.paper_paths,
                self.paper_absolute_paths,
                self.paper_sha256s,
                strict=True,
            )
        )


@dataclass(frozen=True, slots=True)
class IterationJob:
    job_id: str
    kind: IterationTargetKind
    state: IterationState
    config_sha256: str
    paper: PaperTarget | None = None
    program: ResearchProgramSpec | None = None
    envelope_sha256: str | None = None

    def __post_init__(self) -> None:
        require_sha256(self.job_id, "job_id") if len(self.job_id) == 64 else None
        if not self.job_id.strip():
            raise ValueError("job_id must be nonempty")
        require_sha256(self.config_sha256, "config_sha256")
        if not isinstance(self.kind, IterationTargetKind):
            raise TypeError("kind must be IterationTargetKind")
        if not isinstance(self.state, IterationState):
            raise TypeError("state must be IterationState")


def stable_job_id(material: Mapping[str, Any]) -> str:
    return digest_payload(
        {"schema_version": "omega.iteration_job.v1", **dict(material)}
    )


@dataclass(frozen=True, slots=True)
class IterationPlan:
    kind: IterationTargetKind
    jobs: tuple[IterationJob, ...]
    corpus_sha256: str | None
    plan_sha256: str

    def __post_init__(self) -> None:
        if self.corpus_sha256 is not None:
            require_sha256(self.corpus_sha256, "corpus_sha256")
        require_sha256(self.plan_sha256, "plan_sha256")


@dataclass(frozen=True, slots=True)
class ProposalOutcomeDetail:
    proposal_id: str
    packet_sha256: str
    proposal_sha256: str
    evaluation_sha256: str
    terminal: ResearchTerminal
    ledger_entry_sha256: str | None
    evaluator: AgentIdentity
    authority_effect: AuthorityEffect = AuthorityEffect.None_


@dataclass(frozen=True, slots=True)
class PaperCandidateSummary:
    """Typed paper result without embedding heterogeneous sweep reports."""

    run_id: str
    source_sha256: str
    candidate_sha256: str
    workflow_state: str
    workflow_terminal: str
    mathematical_terminal: str
    bundle_dir: str
    authority_effect: AuthorityEffect = AuthorityEffect.None_
    unbound_log_count: int = 0
    selected_finding_id: str = ""
    provider_calls: int = 0
    artifact_count: int = 0
    paper_name: str = ""
    compatibility_status: str = ""


@dataclass(frozen=True, slots=True)
class ProgramOutcomeDetail:
    program_root: str
    total_jobs: int
    completed_jobs: int
    blocked_jobs: int
    refused_jobs: int
    corpus_sha256: str
    paper_outcomes: tuple["IterationOutcome", ...]


@dataclass(frozen=True, slots=True)
class IterationOutcome:
    kind: OutcomeKind
    state: IterationState
    job_id: str
    refusal_code: RefusalCode | None = None
    refusal_message: str | None = None
    proposal: ProposalOutcomeDetail | None = None
    paper: PaperCandidateSummary | None = None
    program: ProgramOutcomeDetail | None = None
    authority_effect: AuthorityEffect = AuthorityEffect.None_

    def __post_init__(self) -> None:
        if self.authority_effect is not AuthorityEffect.None_:
            raise ValueError("iteration outcomes must carry AuthorityEffect::None")
        if self.state is IterationState.REFUSED and self.refusal_code is None:
            raise ValueError("refused outcomes require a refusal_code")
        if (
            self.kind is OutcomeKind.PROPOSAL
            and self.proposal is None
            and self.refusal_code is None
        ):
            raise ValueError("proposal outcomes need proposal detail or refusal")
        if (
            self.kind is OutcomeKind.PAPER
            and self.paper is None
            and self.refusal_code is None
        ):
            raise ValueError("paper outcomes need paper detail or refusal")
        if (
            self.kind is OutcomeKind.PROGRAM
            and self.program is None
            and self.refusal_code is None
        ):
            raise ValueError("program outcomes need program detail or refusal")

    def summary_dict(self) -> dict[str, Any]:
        payload: dict[str, Any] = {
            "kind": self.kind.value,
            "state": self.state.value,
            "job_id": self.job_id,
            "authority_effect": self.authority_effect.value,
            "refusal_code": self.refusal_code.value if self.refusal_code else None,
            "refusal_message": self.refusal_message,
        }
        if self.proposal is not None:
            payload["proposal_id"] = self.proposal.proposal_id
            payload["terminal"] = self.proposal.terminal.value
            payload["evaluation_sha256"] = self.proposal.evaluation_sha256
        if self.paper is not None:
            payload["source_sha256"] = self.paper.source_sha256
            payload["candidate_sha256"] = self.paper.candidate_sha256
            payload["workflow_state"] = self.paper.workflow_state
            payload["bundle_dir"] = self.paper.bundle_dir
        if self.program is not None:
            payload["total_jobs"] = self.program.total_jobs
            payload["completed_jobs"] = self.program.completed_jobs
            payload["blocked_jobs"] = self.program.blocked_jobs
            payload["corpus_sha256"] = self.program.corpus_sha256
        return payload


def refused(
    *,
    kind: OutcomeKind,
    job_id: str,
    code: RefusalCode,
    message: str,
) -> IterationOutcome:
    return IterationOutcome(
        kind=kind,
        state=IterationState.REFUSED,
        job_id=job_id,
        refusal_code=code,
        refusal_message=message,
    )


def evaluation_sha256(evaluation: ResearchEvaluation) -> str:
    return digest_payload(evaluation.canonical_payload())


def canonical_json(payload: Mapping[str, Any]) -> str:
    return json.dumps(payload, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


def config_hash(config: Mapping[str, Any]) -> str:
    return digest_payload(dict(config))


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: str) -> str:
    with open(path, "rb") as handle:
        return sha256_bytes(handle.read())


@dataclass(frozen=True, slots=True)
class LandingReceipt:
    """Externally supplied host fact that a candidate solution landed.

    The pipeline never invents landings. AuthorityEffect is always None.
    """

    solution_or_proposal_id: str
    source_sha256: str
    candidate_sha256: str
    base_revision: str
    landed_revision: str
    changed_paths: tuple[str, ...]
    actor_host_identity: str
    schema_version: str = "omega.landing_receipt.v1"
    authority_effect: AuthorityEffect = AuthorityEffect.None_

    def __post_init__(self) -> None:
        require_nonempty(self.solution_or_proposal_id, "solution_or_proposal_id")
        require_sha256(self.source_sha256, "source_sha256")
        require_sha256(self.candidate_sha256, "candidate_sha256")
        require_nonempty(self.base_revision, "base_revision")
        require_nonempty(self.landed_revision, "landed_revision")
        require_nonempty(self.actor_host_identity, "actor_host_identity")
        if self.authority_effect is not AuthorityEffect.None_:
            raise ValueError("landing receipts must carry AuthorityEffect::None")
        paths = tuple(
            require_relative_posix(p, "changed path") for p in self.changed_paths
        )
        if list(paths) != sorted(paths) or len(paths) != len(set(paths)):
            raise ValueError("changed_paths must be unique and sorted POSIX paths")
        object.__setattr__(self, "changed_paths", paths)

    def canonical_payload(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "solution_or_proposal_id": self.solution_or_proposal_id,
            "source_sha256": self.source_sha256,
            "candidate_sha256": self.candidate_sha256,
            "base_revision": self.base_revision,
            "landed_revision": self.landed_revision,
            "changed_paths": list(self.changed_paths),
            "actor_host_identity": self.actor_host_identity,
            "authority_effect": self.authority_effect.value,
        }

    @property
    def receipt_sha256(self) -> str:
        return digest_payload(self.canonical_payload())


@dataclass(frozen=True, slots=True)
class MaintenanceReceipt:
    landing_receipt_sha256: str
    landed_revision: str
    changed_paths: tuple[str, ...]
    command_config_sha256: str
    exit_codes: tuple[int, ...]
    evidence_artifact_hashes: tuple[str, ...]
    status: MaintenanceStatus
    runner_identity: AgentIdentity
    schema_version: str = "omega.maintenance_receipt.v1"
    authority_effect: AuthorityEffect = AuthorityEffect.None_
    notes: str = ""

    def __post_init__(self) -> None:
        require_sha256(self.landing_receipt_sha256, "landing_receipt_sha256")
        require_nonempty(self.landed_revision, "landed_revision")
        require_sha256(self.command_config_sha256, "command_config_sha256")
        if not isinstance(self.status, MaintenanceStatus):
            raise TypeError("status must be MaintenanceStatus")
        if not isinstance(self.runner_identity, AgentIdentity):
            raise TypeError("runner_identity must be AgentIdentity")
        if self.runner_identity.role is not AgentRole.MAINTENANCE:
            raise ValueError(
                "maintenance runner identity must use AgentRole.MAINTENANCE"
            )
        if self.authority_effect is not AuthorityEffect.None_:
            raise ValueError("maintenance receipts must carry AuthorityEffect::None")
        for digest in self.evidence_artifact_hashes:
            require_sha256(digest, "evidence artifact hash")

    def canonical_payload(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "landing_receipt_sha256": self.landing_receipt_sha256,
            "landed_revision": self.landed_revision,
            "changed_paths": list(self.changed_paths),
            "command_config_sha256": self.command_config_sha256,
            "exit_codes": list(self.exit_codes),
            "evidence_artifact_hashes": list(self.evidence_artifact_hashes),
            "status": self.status.value,
            "runner_identity": self.runner_identity.canonical_payload(),
            "authority_effect": self.authority_effect.value,
            "notes": self.notes,
        }

    @property
    def receipt_sha256(self) -> str:
        return digest_payload(self.canonical_payload())


__all__ = [
    "AgentIdentity",
    "AgentRole",
    "IterationJob",
    "IterationOutcome",
    "IterationPlan",
    "IterationState",
    "IterationTargetKind",
    "LandingReceipt",
    "MaintenanceReceipt",
    "MaintenanceStatus",
    "OutcomeKind",
    "PaperCandidateSummary",
    "PaperTarget",
    "ProgramOutcomeDetail",
    "ProposalEnvelope",
    "ProposalOutcomeDetail",
    "RefusalCode",
    "ResearchProgramSpec",
    "canonical_json",
    "config_hash",
    "evaluation_sha256",
    "refused",
    "require_relative_posix",
    "require_sha256",
    "sha256_bytes",
    "sha256_file",
    "stable_job_id",
]
