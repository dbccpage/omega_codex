use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use crate::obstruction_engine::types::epistemic_sieve::TrapDetector;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum EscapeStrategy {
    ReframeDomain,
    ConstraintInjection,
    FormalismShift,
    AntiTextbookMode,
    DimensionalGrounding,
    Silence,
    OrthonormalRotation { orthogonal_vector: Vec<f64> },
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AntiMorphism {
    pub id: String,
    pub derived_from: String,
    pub trap_signature: Vec<TrapDetector>,
    pub attractor_label: String,
    pub forbidden_patterns: HashSet<String>,
    pub mandatory_reframes: HashSet<String>,
    pub escape_strategy: EscapeStrategy,
    #[serde(default)]
    pub attractor_clusters: Vec<Vec<f64>>,
    #[serde(default)]
    pub projection_matrix: Option<Vec<Vec<f64>>>,
    pub immune_strength: f64,
    pub activation_count: u64,
    pub last_activated_timestamp: f64,
    pub decay_rate: f64,
    // Note: Aho-Corasick automaton, runtime PAC limit, and ConfigurationVolumeMeasure 
    // are stripped out of this base datatype to satisfy topological purity invariants.
}
