"""queries package — CQRS Read Operations for the Symbol Game Bounded Context.

AuthorityEffect: None.
Contains typed query DTOs and query handlers for read-only evaluations, projections, and verifications.
"""

from __future__ import annotations

from omega_engine_pfp.use_cases.queries.dtos import (
    CompilePromptQuery,
    CompilePromptResult,
    EvaluateCandidateQuery,
    EvaluateCandidateResult,
    EvaluateCertifiedLadderQuery,
    EvaluateCertifiedLadderResult,
    EvaluateCoboundaryScoreQuery,
    EvaluateCoboundaryScoreResult,
    EvaluatePatchGatesQuery,
    EvaluatePatchGatesResult,
    ProblemRunnerQuery,
    ProblemRunnerResult,
    QueryDTO,
    VerifyContractsQuery,
    VerifyContractsResult,
    VerifyResearchClaimQuery,
    VerifyResearchClaimResult,
)
from omega_engine_pfp.use_cases.queries.handlers import (
    CompilePromptQueryHandler,
    EvaluateCandidateQueryHandler,
    EvaluateCertifiedLadderQueryHandler,
    EvaluateCoboundaryScoreQueryHandler,
    EvaluatePatchGatesQueryHandler,
    ProblemRunnerQueryHandler,
    VerifyContractsQueryHandler,
    VerifyResearchClaimQueryHandler,
)

__all__ = [
    "CompilePromptQuery",
    "CompilePromptQueryHandler",
    "CompilePromptResult",
    "EvaluateCandidateQuery",
    "EvaluateCandidateQueryHandler",
    "EvaluateCandidateResult",
    "EvaluateCertifiedLadderQuery",
    "EvaluateCertifiedLadderQueryHandler",
    "EvaluateCertifiedLadderResult",
    "EvaluateCoboundaryScoreQuery",
    "EvaluateCoboundaryScoreQueryHandler",
    "EvaluateCoboundaryScoreResult",
    "EvaluatePatchGatesQuery",
    "EvaluatePatchGatesQueryHandler",
    "EvaluatePatchGatesResult",
    "ProblemRunnerQuery",
    "ProblemRunnerQueryHandler",
    "ProblemRunnerResult",
    "QueryDTO",
    "VerifyContractsQuery",
    "VerifyContractsQueryHandler",
    "VerifyContractsResult",
    "VerifyResearchClaimQuery",
    "VerifyResearchClaimQueryHandler",
    "VerifyResearchClaimResult",
]
