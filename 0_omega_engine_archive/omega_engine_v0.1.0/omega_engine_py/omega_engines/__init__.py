# ruff: noqa: F401
# omega_engines package

from .engine_invariants import (
    EngineError,
    TerminationViolation,
    RuntimeFailure,
    Tolerances,
    EscalationRoute,
    EvaluationVerdict,
    TerminationCondition,
    EngineDecision,
    EngineTraceStep,
    EngineRuntimeState,
    assert_trace_integrity,
    assert_meta_escalation_resolution,
    assert_stagnation_resolves,
    EvaluationAudit,
    assert_candidate_accounting,
    RunSummary,
    assert_search_endpoint_invariance,
)

from .prompt_intake_engine import (
    PromptGeometry,
    perceive,
    PromptRecord,
    CotRecord,
    PromptIntakeEngine,
    normalize_text,
    fallback_id_for,
    parse_csv_fields,
)

from .operator_algebra_engine import (
    OperatorAlgebraError,
    ZeroDimension,
    EmptyGenerators,
    NonSquareMatrix,
    DimensionMismatch,
    NonUnitalState,
    NonPositiveState,
    NonFaithfulState,
    NonDiagonalState,
    InvalidObservable,
    CStarAlgebra,
    MatrixCStarAlgebra,
    AlgebraicState,
    GnsConstruction,
    DoubleCommutantDiagnostic,
    FiniteVonNeumannAlgebra,
    ModularFlow,
)

from .everett import EverettNodeId, EverettNode, EverettArena, ManyWorldsDAG

from .obstruction_engine import (
    ObstructionMetrics,
    ObstructionVerdict,
    ObstructionThresholds,
    ScoreWeights,
    obstruction_score,
    ObstructionFunctional,
    ObstructionEvaluator,
    DefaultObstructionEvaluator,
    OperatorId,
    Provenance,
    Candidate,
    CandidateGenerator,
    EvaluatedCandidate,
    CandidateSelector,
    BestScoreSelector,
)

from .cycle_aware import (
    XiWitnessError,
    XiWitness,
    try_compute_xi_witness,
    XiDiagnosticError,
    XiDiagnostic,
    XiDiagnosticFunctional,
    CorrectionStrategy,
    CycleAwareConfig,
    CycleCorrectableState,
    apply_correction,
    CycleAwareGenerator,
)

# Quantum engines subpackage (faithful port of omega_engines::quantum).
from . import quantum as quantum

from .obstruction_branch_search import (
    ObstructionSearchPoint,
    ObstructionBranchCandidate,
    ObstructionBranchSearchConfig,
    ObstructionImprovementTier,
    ObstructionBranchVerdict,
    ObstructionBranchCandidateReport,
    ObstructionBranchSearchReport,
    obstruction_branch_search_report,
)

from .engine_stream import StreamingEngine as StreamingEngine

from .omega_engine_algo_prime_0_engine import (
    AlgoPrimeDdaEngine,
    PhaseReceipt,
)
