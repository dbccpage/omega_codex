use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

// ═══════════════════════════════════════════════════════════════════
// TraceStep contract — witness and violation types
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceStepValidityWitness {
    pub index: usize,
    pub score_is_finite: bool,
}

impl ValidationWitness for TraceStepValidityWitness {
    fn property(&self) -> &'static str {
        "trace_step_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum TraceStepValidityViolation {
    NonFiniteScore { index: usize },
}

impl ValidationViolation for TraceStepValidityViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::NonFiniteScore { .. } => "NON_FINITE_SCORE",
        }
    }
}

// ═══════════════════════════════════════════════════════════════════
// TraceDependency contract — witness and violation types
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TraceDependencyValidityWitness {
    pub from: usize,
    pub to: usize,
    pub weight_is_valid: bool,
}

impl ValidationWitness for TraceDependencyValidityWitness {
    fn property(&self) -> &'static str {
        "trace_dependency_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum TraceDependencyValidityViolation {
    NonFiniteWeight { from: usize, to: usize },
    NonPositiveWeight { from: usize, to: usize },
}

impl ValidationViolation for TraceDependencyValidityViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::NonFiniteWeight { .. } => "NON_FINITE_WEIGHT",
            Self::NonPositiveWeight { .. } => "NON_POSITIVE_WEIGHT",
        }
    }
}
