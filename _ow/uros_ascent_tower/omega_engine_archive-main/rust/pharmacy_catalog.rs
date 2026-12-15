use chrono::{DateTime, Utc};
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// ------------------------------
/// Root catalog
/// ------------------------------

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub struct Catalog {
    pub catalog_version: String,
    pub updated_at: DateTime<Utc>,

    /// Admitted/normalized anti-morphism classes, grouped by domain if desired at the app layer.
    pub anti_morphisms: Vec<AntiMorphismClass>,

    /// Runtime-admissible operators and candidates.
    pub operator_registry: Vec<OperatorRegistryEntry>,

    /// Aggregated recurring motifs.
    pub motif_clusters: Vec<MotifCluster>,

    /// Raw evidence. In production this should usually live in separate storage.
    pub observations: Vec<FailureObservation>,
}

/// ------------------------------
/// Common enums
/// ------------------------------

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
pub enum RecordType {
    FailureObservation,
    MotifCluster,
    AntiMorphismClass,
    OperatorRegistryEntry,
}

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
pub enum Domain {
    Semantic,
    Structural,
    Formal,
    Computational,
    Policy,
    Topological,
}

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
pub enum OperatorType {
    Lambda,
    Reducer,
    Transform,
}

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
pub enum PharmacyStatus {
    ObserveOnly,
    Candidate,
    Admitted,
    Rejected,
    Deprecated,
}

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
pub enum Operatorizability {
    Repairable,
    DiagnosticOnly,
    OfflineSynthesisOnly,
}

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
pub enum RuntimeAction {
    Repair,
    Block,
    Compost,
    ObserveOnly,
}

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
pub enum EvidenceStrength {
    Weak,
    ThresholdMet,
    Strong,
    AdmittedThresholdMet,
}

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    Observed,
    Candidate,
    Stable,
    Rejected,
}

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
pub enum SourceSystem {
    RunFailureAnalysis,
    MotifMiningAutoSynthesis,
    MotifMiningStructuralSynthesis,
    ManualCuration,
    RuntimeTelemetry,
    OfflineEvaluation,
}

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
pub enum Verdict {
    Accepted,
    Rejected,
    Composted,
    Unknown,
}

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema, PartialEq, Eq, PartialOrd, Ord)]
#[serde(rename_all = "snake_case")]
pub enum RecognitionRuleKind {
    DeterministicLocalRule,
    DeterministicClassifier,
    StructuralMatcher,
    TopologySignatureMatcher,
}

/// ------------------------------
/// Shared structs
/// ------------------------------

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub struct SeveritySummary {
    pub avg: f64,
    pub max: u8,
}

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub struct RecognitionRule {
    pub kind: RecognitionRuleKind,
    pub version: String,

    /// Exact requirements to recognize this class.
    pub requires: Vec<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub struct AdmissionBasis {
    pub minimum_recurrence_met: bool,
    pub times_validated: u32,
    pub answer_preservation_pass_rate: f64,
    pub phi_non_increasing_pass_rate: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub struct NodeFailure {
    pub label_excerpt: String,
    pub failure_modes: Vec<String>,
    pub begemot_origin: Option<String>,
}

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub struct ConstraintRule {
    pub text: String,
    pub source_system: SourceSystem,
    pub created_at: DateTime<Utc>,
}

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub struct TopologyStats {
    pub topology_signature: String,
    pub graph_topology: String,
    pub avg_purity: Option<f64>,
}

/// ------------------------------
/// failure_observation
/// Raw evidence
/// ------------------------------

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub struct FailureObservation {
    pub record_type: RecordType, // must be FailureObservation
    pub observation_id: String,

    pub domain: Domain,
    pub subdomain: String,

    pub failure_class: String,
    pub failure_code: String,

    pub run_id: Option<String>,
    pub fingerprint: Option<String>,
    pub node_id: Option<String>,

    pub label_excerpt: Option<String>,
    pub failure_modes: Vec<String>,

    pub severity: u8,
    pub confidence: f64,

    pub source_system: SourceSystem,
    pub verdict: Verdict,

    pub total_nodes: Option<u32>,
    pub total_failures: Option<u32>,

    pub topology: Option<TopologyStats>,

    pub constraint: Option<ConstraintRule>,

    /// node_id -> node failure
    pub node_failures: Option<BTreeMap<String, NodeFailure>>,

    pub created_at: DateTime<Utc>,
}

/// ------------------------------
/// motif_cluster
/// Aggregated recurrence
/// ------------------------------

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub struct MotifCluster {
    pub record_type: RecordType, // must be MotifCluster
    pub motif_id: String,

    pub domain: Domain,
    pub subdomain: String,

    pub failure_class: String,
    pub failure_code: String,
    pub display_name: String,

    pub topology_signature: String,
    pub graph_topology: String,

    pub times_seen: u32,
    pub distinct_runs: u32,
    pub distinct_traces: u32,

    pub avg_severity: f64,
    pub max_severity: u8,
    pub avg_purity: Option<f64>,

    pub dominant_failure_mode: Option<String>,
    pub failure_mode_distribution: BTreeMap<String, u32>,

    pub example_node_labels: BTreeMap<String, String>,
    pub example_observation_ids: Vec<String>,

    pub source_systems: Vec<SourceSystem>,
    pub status: Status,

    pub first_seen_at: DateTime<Utc>,
    pub last_seen_at: DateTime<Utc>,
}

/// ------------------------------
/// anti_morphism_class
/// Normalized defect class
/// ------------------------------

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub struct AntiMorphismClass {
    pub record_type: RecordType, // must be AntiMorphismClass
    pub anti_morphism_id: String,

    pub display_name: String,
    pub domain: Domain,
    pub subdomain: String,

    pub failure_class: String,
    pub failure_code: String,
    pub description: String,

    pub times_seen: u32,
    pub distinct_runs: u32,
    pub distinct_traces: u32,

    pub first_seen_at: DateTime<Utc>,
    pub last_seen_at: DateTime<Utc>,

    pub severity_summary: SeveritySummary,
    pub score: f64,

    pub topology_signatures: Vec<String>,
    pub dominant_failure_modes: Vec<String>,

    pub evidence_observation_ids: Vec<String>,
    pub source_systems: Vec<SourceSystem>,

    pub recognition_rule: RecognitionRule,

    pub minimum_recurrence_required: u32,
    pub evidence_strength: EvidenceStrength,

    pub operatorizability: Operatorizability,
    pub candidate_operator_ids: Vec<String>,
    pub runtime_action: RuntimeAction,
    pub pharmacy_status: PharmacyStatus,

    pub notes: Option<String>,

    pub created_at: DateTime<Utc>,
    pub updated_at: DateTime<Utc>,
}

/// ------------------------------
/// operator_registry_entry
/// Deployable operator
/// ------------------------------

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema)]
#[serde(rename_all = "snake_case")]
pub struct OperatorRegistryEntry {
    pub record_type: RecordType, // must be OperatorRegistryEntry
    pub operator_id: String,

    pub display_name: String,
    pub operator_type: OperatorType,

    pub domain_scope: Vec<Domain>,
    pub targets_anti_morphism_ids: Vec<String>,

    pub preconditions: Vec<String>,
    pub postconditions: Vec<String>,

    pub idempotent: bool,
    pub deterministic: bool,
    pub runtime_admitted: bool,

    pub pharmacy_status: PharmacyStatus,
    pub admission_basis: AdmissionBasis,

    pub created_at: DateTime<Utc>,
}

// Validation Logic

impl FailureObservation {
    pub fn validate(&self) -> Result<(), String> {
        if self.record_type != RecordType::FailureObservation {
            return Err("failure_observation has wrong record_type".into());
        }
        if self.severity > 5 {
            return Err("severity must be in 0..=5".into());
        }
        if !(0.0..=1.0).contains(&self.confidence) {
            return Err("confidence must be in 0.0..=1.0".into());
        }
        Ok(())
    }
}

impl MotifCluster {
    pub fn validate(&self) -> Result<(), String> {
        if self.record_type != RecordType::MotifCluster {
            return Err("motif_cluster has wrong record_type".into());
        }
        if self.times_seen < self.distinct_runs {
            return Err("times_seen must be >= distinct_runs".into());
        }
        if self.times_seen < self.distinct_traces {
            return Err("times_seen must be >= distinct_traces".into());
        }
        Ok(())
    }
}

impl AntiMorphismClass {
    pub fn validate(&self) -> Result<(), String> {
        if self.record_type != RecordType::AntiMorphismClass {
            return Err("anti_morphism_class has wrong record_type".into());
        }
        if self.times_seen < self.minimum_recurrence_required
            && self.pharmacy_status == PharmacyStatus::Admitted
        {
            return Err("cannot admit anti-morphism before minimum recurrence".into());
        }
        Ok(())
    }
}

impl OperatorRegistryEntry {
    pub fn validate(&self) -> Result<(), String> {
        if self.record_type != RecordType::OperatorRegistryEntry {
            return Err("operator_registry_entry has wrong record_type".into());
        }
        if self.runtime_admitted && self.pharmacy_status != PharmacyStatus::Admitted {
            return Err("runtime_admitted operator must be pharmacy_status=admitted".into());
        }
        Ok(())
    }
}
