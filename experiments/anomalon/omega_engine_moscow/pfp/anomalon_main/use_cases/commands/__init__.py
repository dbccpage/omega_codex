"""commands package — CQRS Write Operations for the Symbol Game Bounded Context.

AuthorityEffect: None.
Contains typed command DTOs and command handlers for state-mutating workflows.
"""

from __future__ import annotations

from omega_engine_pfp.use_cases.commands.dtos import (
    CommandDTO,
    CreateCodeChangeProposalCommand,
    CreateCodeChangeProposalResult,
    CreateTurnCommand,
    CreateTurnResult,
    DriveTurnCommand,
    DriveTurnResult,
    EliminateObstructionCommand,
    EliminateObstructionResult,
    ExecuteStagePipelineCommand,
    ExecuteStagePipelineResult,
    FinalizeCodeChangeRunCommand,
    FinalizeCodeChangeRunResult,
    FreezeCorpusCommand,
    FreezeCorpusResult,
    IntakeResearchSourcesCommand,
    IntakeResearchSourcesResult,
    SubmitCandidateCommand,
    SubmitCandidateResult,
    SubmitPatchCandidateCommand,
    SubmitPatchCandidateResult,
)
from omega_engine_pfp.use_cases.commands.handlers import (
    CreateCodeChangeProposalCommandHandler,
    CreateTurnCommandHandler,
    DriveTurnCommandHandler,
    EliminateObstructionCommandHandler,
    ExecuteStagePipelineCommandHandler,
    FinalizeCodeChangeRunCommandHandler,
    FreezeCorpusCommandHandler,
    IntakeResearchSourcesCommandHandler,
    SubmitCandidateCommandHandler,
    SubmitPatchCandidateCommandHandler,
)

__all__ = [
    "CommandDTO",
    "CreateCodeChangeProposalCommand",
    "CreateCodeChangeProposalCommandHandler",
    "CreateCodeChangeProposalResult",
    "CreateTurnCommand",
    "CreateTurnCommandHandler",
    "CreateTurnResult",
    "DriveTurnCommand",
    "DriveTurnCommandHandler",
    "DriveTurnResult",
    "EliminateObstructionCommand",
    "EliminateObstructionCommandHandler",
    "EliminateObstructionResult",
    "ExecuteStagePipelineCommand",
    "ExecuteStagePipelineCommandHandler",
    "ExecuteStagePipelineResult",
    "FinalizeCodeChangeRunCommand",
    "FinalizeCodeChangeRunCommandHandler",
    "FinalizeCodeChangeRunResult",
    "FreezeCorpusCommand",
    "FreezeCorpusCommandHandler",
    "FreezeCorpusResult",
    "IntakeResearchSourcesCommand",
    "IntakeResearchSourcesCommandHandler",
    "IntakeResearchSourcesResult",
    "SubmitCandidateCommand",
    "SubmitCandidateCommandHandler",
    "SubmitCandidateResult",
    "SubmitPatchCandidateCommand",
    "SubmitPatchCandidateCommandHandler",
    "SubmitPatchCandidateResult",
]
