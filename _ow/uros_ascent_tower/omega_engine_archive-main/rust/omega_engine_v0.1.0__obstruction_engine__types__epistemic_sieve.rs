use serde::{Deserialize, Serialize};
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub enum TrapDetector {
    HiddenBoundaryCondition,
    ImperativeCodeFallback,
    CategoryTheoryLexiconViolation,
    UrosMappingViolation,
    DomainSpecificFileHallucination,
    MisappliedSymmetry,
    RenormalizedRestatement,
    TextbookRegression,
    DimensionalAbstractionDrift,
    ConceptualAttractorLoop,
    ElegantNonsense,
    CircularFormalism,
    FixedNodeApproximation,
    ConstrainedPathMonteCarlo,
    ClassicalSignAnsatz,
    SignSmoothingRegression,
    CanonicalMCRegression,
    ExactDiagSaturationRegression,
    TopologicalBerryPhaseOmission,
    QuantumInterferenceErased,
    ThermodynamicLimitAvoidance,
    NodalAnsatzValidationMissing,
    ImplicitSymmetryAssumption,
    ComputationalAdvantageUnquantified,
    PrematureCognitiveDecoherence,
    PrematureHypothesisCollapse,
    ConstructorCounterfactualViolation,
    StatisticalThermodynamicApproximation,
    InfiniteTimeAveragingViolation,
    IntuitionisticLogicViolation,
    FloerWallCrossingViolation,
    MarkovBlanketViolation,
    NonZWTransformProposed,
    NPHardnessBarrierViolation,
    GodelianExploitDetector,
    GravitationalAnomaly,
    PrematureSheafification,
    ThermodynamicIrreversibility,
    SwamplandPathology,
    ConformalAnomalyBRST,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TrapAlert {
    pub detector: TrapDetector,
    pub severity: f64,
    pub evidence: String,
    pub historical_context: String,
    pub round: u8,
    pub lambda_subgraph: Option<String>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum EpistemicVerdict {
    Constructed {
        confidence: EpistemicConfidence,
        invariant_summary: String,
        tests: Vec<String>,
    },
    Plausible {
        reason: String,
        suggested_reframe: Option<String>,
        remaining_budget: u8,
    },
    Falsified {
        reason: String,
        primary_trap: Option<TrapDetector>,
        known_dead_ends: Vec<String>,
        uncertainty_statement: String,
    },
    SignObstruction {
        pattern: crate::obstruction_engine::types::sign_cancellation::SignCancellationPattern,
        severity: f64,
        mitigation: String,
        trace_data: crate::obstruction_engine::observables::sign_trace::SignTraceData,
    },
    SovereignMirror {
        invariant_match: String,
    },
    // GreenSchwarzCancellation {
    //     b_field_constraint: crate::obstruction_engine::types::forge_types::AntiMorphismConstraint,
    // },
    TopologicallyIrreducible {
        reason: String,
        stable_norm: f64,
    },
}
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum EpistemicConfidence {
    High,
    Medium,
    Low,
    Conditional(String),
}
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum CognitiveMeasurement {
    SBEValidation,
    CuratorVerdict,
    CanonicalCrystallization,
    FitnessUpdate,
    BridgeExport,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MeasurementEvent {
    pub operator: CognitiveMeasurement,
    pub pre_entropy: f64,
    pub post_entropy: f64,
    pub round: u8,
    pub purity_at_measurement: f64,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HilbertBridge {
    pub projected_purity: f64,
    pub projected_fidelity: f64,
    pub projected_entropy: f64,
    pub decoherence_cause: Option<TrapDetector>,
    pub measurement_history: Vec<MeasurementEvent>,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DecoherenceAlert {
    pub alert_type: DecoherenceAlertType,
    pub severity: f64,
    pub message: String,
    pub round: u8,
    pub lambda_subgraph: Option<String>,
}
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum DecoherenceAlertType {
    EntropyCollapse,
    PurityJump,
    HypothesisCollapse,
}
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RoundResult {
    pub round: u8,
    pub text: String,
    pub sbe_score: f64,
    #[serde(default)]
    pub purity: f64,
    #[serde(default)]
    pub fidelity: f64,
    pub new_invariant_structures: u32,
    pub testable_proposals: Vec<String>,
    pub alerts: Vec<TrapAlert>,
    pub edit_distance_from_previous: Option<f64>,
    #[serde(default)]
    pub resources_burned: u32,
    #[serde(default)]
    pub hilbert_bridge: Option<HilbertBridge>,
}
#[derive(Debug, Clone, PartialEq)]
pub struct TopologicalInvariant {
    pub euler_char: i64,
    pub betti_1: usize,
    pub momentum_spectrum: Vec<f64>,
    pub winding_spectrum: Vec<f64>,
}
#[derive(Debug, Clone)]
pub struct ProblemVector {
    pub constraints: usize,
}
#[derive(Debug, Clone)]
pub struct GeneratedCode {
    pub variables: usize,
}
#[derive(Debug, Clone)]
pub struct GravitationalAnomaly {
    pub problem_dim: usize,
    pub code_dim: usize,
    pub excess_dimensions: usize,
}
