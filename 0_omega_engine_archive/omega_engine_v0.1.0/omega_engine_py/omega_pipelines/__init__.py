"""Pipeline orchestration for Omega Python engines."""

from . import (
    bounded_rewrite,
    encyclopedia_schema,
    finite_lambda_adapter,
    gtlanf,
    gtoc_gtla,
    kleisli,
    loop_step,
    pipeline,
    rewrite_scheduler,
)
from .coda_librarian import (
    AUTHORITY_EFFECT as CODA_LIBRARIAN_AUTHORITY_EFFECT,
    SCHEMA_VERSION as CODA_ESTATE_CENSUS_SCHEMA,
    CodaLibrarianError,
    census_estate,
    write_census,
)
from .omega_engine_prompt_intake_pipeline import (
    DDAEmissionCollision as DDAEmissionCollision,
    emit_dda_module as emit_dda_module,
    OmegaEnginePromptIntakePipeline as OmegaEnginePromptIntakePipeline,
    PromptVerdict as PromptVerdict,
    PromptDensityMatrixSummary as PromptDensityMatrixSummary,
    UnifiedTraceEntry as UnifiedTraceEntry,
)

from .hypothesis_tree import (
    AUTHORITY_EFFECT as HYPOTHESIS_TREE_AUTHORITY_EFFECT,
    SCHEMA_VERSION as HYPOTHESIS_TREE_SCHEMA,
    HypothesisTreeError,
    create_tree,
    propose_child,
    record_scores,
    summarize as summarize_hypothesis_tree,
    try_merge,
)
from .obstruction_pipeline import (
    ObstructionPipeline as ObstructionPipeline,
    ObstructionStep as ObstructionStep,
)
from .paper_bundle_verify import (
    BundleVerifyError,
    BundleVerifyResult,
    verify_paper_sweep_bundle,
)
from .paper_iterator import (
    PaperIteratorResult,
    ResearchProgramSweepReport,
    SweepMode,
    omega_engine_research_paper_iterator,
)
from .paper_sweep_coordinator import (
    PaperSweepBundleReport,
    PaperSweepCoordinator,
    PaperSweepError,
)
from .research_pipeline import OmegaResearchPipeline as OmegaResearchPipeline
from .omega_engine_main_pipeline import OmegaEnginePipeline as OmegaEnginePipeline
from .research_iteration import (
    AgentIdentity,
    AgentRole,
    IterationOutcome,
    IterationPlan,
    IterationState,
    IterationTargetKind,
    OmegaResearchIterationPipeline,
    ProposalEnvelope,
    RefusalCode,
)
from .skill_admission import (
    AUTHORITY_EFFECT as SKILL_ADMISSION_AUTHORITY_EFFECT,
    SCHEMA_VERSION as SKILL_ADMISSION_SCHEMA,
    AdmissionReport,
    scan_many,
    scan_skill_directory,
)

__all__ = [
    "AdmissionReport",
    "AgentIdentity",
    "AgentRole",
    "BundleVerifyError",
    "BundleVerifyResult",
    "CODA_ESTATE_CENSUS_SCHEMA",
    "CODA_LIBRARIAN_AUTHORITY_EFFECT",
    "CodaLibrarianError",
    "DDAEmissionCollision",
    "HYPOTHESIS_TREE_AUTHORITY_EFFECT",
    "HYPOTHESIS_TREE_SCHEMA",
    "HypothesisTreeError",
    "IterationOutcome",
    "IterationPlan",
    "IterationState",
    "IterationTargetKind",
    "ObstructionPipeline",
    "ObstructionStep",
    "OmegaResearchIterationPipeline",
    "OmegaEnginePipeline",
    "OmegaResearchPipeline",
    "PaperIteratorResult",
    "PaperSweepBundleReport",
    "PaperSweepCoordinator",
    "PaperSweepError",
    "ProposalEnvelope",
    "RefusalCode",
    "ResearchProgramSweepReport",
    "SKILL_ADMISSION_AUTHORITY_EFFECT",
    "SKILL_ADMISSION_SCHEMA",
    "SweepMode",
    "bounded_rewrite",
    "census_estate",
    "create_tree",
    "emit_dda_module",
    "finite_lambda_adapter",
    "gtlanf",
    "gtoc_gtla",
    "kleisli",
    "loop_step",
    "omega_engine_research_paper_iterator",
    "pipeline",
    "propose_child",
    "record_scores",
    "rewrite_scheduler",
    "scan_many",
    "scan_skill_directory",
    "summarize_hypothesis_tree",
    "try_merge",
    "verify_paper_sweep_bundle",
    "write_census",
]
