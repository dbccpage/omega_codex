"""OmegaResearchIterationPipeline — canonical research iteration facade.

Paper Iterator remains a compatibility alias via
``omega_engine_research_paper_iterator``.
"""

from .concurrency import (
    ConcurrencyLimits as ConcurrencyLimits,
    InFlightTracker as InFlightTracker,
    run_jobs_bounded as run_jobs_bounded,
)
from .discovery import (
    build_paper_target,
    build_program_spec,
    discover_markdown_papers,
    plan_paper,
    plan_program,
)
from .maintenance import (
    LandingMaintenanceLedger as LandingMaintenanceLedger,
    MaintenanceRunner as MaintenanceRunner,
)
from .pipeline import (
    OmegaResearchIterationPipeline as OmegaResearchIterationPipeline,
    make_proposal_envelope as make_proposal_envelope,
)
from .ports import (
    LlmAgentPort as LlmAgentPort,
    PaperJobRunner as PaperJobRunner,
    PaperProfile as PaperProfile,
)
from .profiles import (
    ConstitutiveSuccessionProfile as ConstitutiveSuccessionProfile,
    StructuralPaperProfile as StructuralPaperProfile,
)
from .resume import ResumeStore as ResumeStore
from .types import (
    AgentIdentity,
    AgentRole,
    IterationJob,
    IterationOutcome,
    IterationPlan,
    IterationState,
    IterationTargetKind,
    LandingReceipt,
    MaintenanceReceipt,
    MaintenanceStatus,
    OutcomeKind,
    PaperCandidateSummary,
    PaperTarget,
    ProgramOutcomeDetail,
    ProposalEnvelope,
    ProposalOutcomeDetail,
    RefusalCode,
    ResearchProgramSpec,
)

__all__ = [
    "AgentIdentity",
    "AgentRole",
    "ConcurrencyLimits",
    "ConstitutiveSuccessionProfile",
    "InFlightTracker",
    "IterationJob",
    "IterationOutcome",
    "IterationPlan",
    "IterationState",
    "IterationTargetKind",
    "LandingMaintenanceLedger",
    "LandingReceipt",
    "LlmAgentPort",
    "MaintenanceReceipt",
    "MaintenanceRunner",
    "MaintenanceStatus",
    "OmegaResearchIterationPipeline",
    "OutcomeKind",
    "PaperCandidateSummary",
    "PaperJobRunner",
    "PaperProfile",
    "PaperTarget",
    "ProgramOutcomeDetail",
    "ProposalEnvelope",
    "ProposalOutcomeDetail",
    "RefusalCode",
    "ResearchProgramSpec",
    "ResumeStore",
    "StructuralPaperProfile",
    "build_paper_target",
    "build_program_spec",
    "discover_markdown_papers",
    "make_proposal_envelope",
    "plan_paper",
    "plan_program",
    "run_jobs_bounded",
]
