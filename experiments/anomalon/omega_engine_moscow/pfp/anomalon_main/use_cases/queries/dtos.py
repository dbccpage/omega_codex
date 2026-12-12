"""dtos.py — Typed Query DTOs for CQRS Read Boundary.

AuthorityEffect: None.
Immutable Data Transfer Objects for read-only queries, evaluations, projections, and verifications.
"""

from __future__ import annotations

import datetime
import uuid
from dataclasses import dataclass, field
from typing import Any

from omega_engine_pfp.domain.entities.turn_driver_state import (
    EngineTurnStateV1,
    PromptPolicyV1,
)


@dataclass(frozen=True, slots=True)
class QueryDTO:
    """Base Query DTO."""

    query_id: str = field(default_factory=lambda: str(uuid.uuid4()))
    created_at: str = field(
        default_factory=lambda: datetime.datetime.now(datetime.timezone.utc).isoformat()
    )


# ------------------------------------------------------------------------------
# 1. Compile Prompt Query & Result
# ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class CompilePromptQuery(QueryDTO):
    """Query to compile a prompt from engine turn state and policy."""

    state: EngineTurnStateV1 = field(default=None)  # type: ignore[assignment]
    policy: PromptPolicyV1 = field(default=None)  # type: ignore[assignment]


@dataclass(frozen=True, slots=True)
class CompilePromptResult:
    """Result of prompt compilation."""

    prompt_artifact: dict[str, Any] | None
    is_valid: bool
    error_message: str | None = None


# ------------------------------------------------------------------------------
# 2. Candidate Evaluation Query
# ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class EvaluateCandidateQuery(QueryDTO):
    """Query to evaluate a candidate proposal's efficiency and admissibility."""

    run_root_id: str = ""
    candidate_id: str = ""
    initial_mass: Any = 1
    final_mass: Any = 0


@dataclass(frozen=True, slots=True)
class EvaluateCandidateResult:
    """Result of candidate proposal evaluation."""

    candidate_id: str
    is_admissible: bool
    efficiency: float
    kill_reason: str = "None"


# ------------------------------------------------------------------------------
# 3. Patch Gates Query
# ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class EvaluatePatchGatesQuery(QueryDTO):
    """Query to evaluate patch gates against a code diff."""

    patch_id: str = ""
    diff_content: str = ""


@dataclass(frozen=True, slots=True)
class EvaluatePatchGatesResult:
    """Result of patch gates evaluation."""

    patch_id: str
    passed: bool
    gate_receipts: tuple[dict[str, Any], ...] = ()


# ------------------------------------------------------------------------------
# 4. Pilot & Pilot Suite Evaluation Queries
# ------------------------------------------------------------------------------


# ------------------------------------------------------------------------------
# 5. Certified Ladder Evaluation Query
# ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class EvaluateCertifiedLadderQuery(QueryDTO):
    """Query to evaluate certified ladder progression."""

    carrier_id: str = ""
    level_range: tuple[int, int] = (1, 10)


@dataclass(frozen=True, slots=True)
class EvaluateCertifiedLadderResult:
    """Result of certified ladder evaluation."""

    carrier_id: str
    certified_levels: int
    all_certified: bool


# ------------------------------------------------------------------------------
# 6. Coboundary Scoring Query
# ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class EvaluateCoboundaryScoreQuery(QueryDTO):
    """Query to compute coboundary norm and check descent."""

    proposal_id: str = ""
    claims: dict[tuple[str, str], int] = field(default_factory=dict)


@dataclass(frozen=True, slots=True)
class EvaluateCoboundaryScoreResult:
    """Result of coboundary scoring."""

    proposal_id: str
    coboundary_norm: float
    is_descent: bool


# ------------------------------------------------------------------------------
# 7. Research Claim Verification Query
# ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class VerifyResearchClaimQuery(QueryDTO):
    """Query to audit and verify a research claim against evidence."""

    claim_statement: str = ""
    supporting_evidence_ids: tuple[str, ...] = ()


@dataclass(frozen=True, slots=True)
class VerifyResearchClaimResult:
    """Result of research claim verification."""

    claim_statement: str
    is_verified: bool
    audit_status: str


# ------------------------------------------------------------------------------
# 8. PFP Contract Verification Query
# ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class VerifyContractsQuery(QueryDTO):
    """Query to verify Nomos contracts across a target suite."""

    contract_suite: str = ""


@dataclass(frozen=True, slots=True)
class VerifyContractsResult:
    """Result of contract verification."""

    contract_suite: str
    total_contracts: int
    passed_contracts: int
    all_passed: bool


# ------------------------------------------------------------------------------
# 9. Problem Runner Query
# ------------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class ProblemRunnerQuery(QueryDTO):
    """Query to run problem resolution or search."""

    problem_id: str = ""
    parameters: dict[str, Any] = field(default_factory=dict)


@dataclass(frozen=True, slots=True)
class ProblemRunnerResult:
    """Result of running a problem."""

    problem_id: str
    solution: Any | None
    status: str
