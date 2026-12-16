use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use serde::{Deserialize, Serialize};

// ═══════════════════════════════════════════════════════════════════
// TraceStep — a single step in a chain-of-thought trace.
//
// Data-only. No solver logic. No execution behavior.
// Fields: index (position), score (f64 value), content_hash (dedup).
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum TraceStepError {
    #[error("non-finite score at step {index}: {value}")]
    NonFiniteScore { index: usize, value: String },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TraceStep {
    index: usize,
    score: f64,
    content_hash: u64,
}

impl Sealed for TraceStep {}
impl BaseType for TraceStep {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl TraceStep {
    pub fn new_validated(
        index: usize,
        score: f64,
        content_hash: u64,
    ) -> Result<Self, TraceStepError> {
        match score.is_finite() {
            true => Ok(Self {
                index,
                score,
                content_hash,
            }),
            false => Err(TraceStepError::NonFiniteScore {
                index,
                value: format!("{}", score),
            }),
        }
    }

    pub fn index(&self) -> usize {
        self.index
    }
    pub fn score(&self) -> f64 {
        self.score
    }
    pub fn content_hash(&self) -> u64 {
        self.content_hash
    }
}

// ═══════════════════════════════════════════════════════════════════
// TraceDependency — a directed edge between two trace steps.
//
// Data-only. No solver logic. No execution behavior.
// Fields: from (source index), to (target index), weight (strength).
// ═══════════════════════════════════════════════════════════════════

#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum TraceDependencyError {
    #[error("non-finite weight from {from} to {to}: {weight}")]
    NonFiniteWeight {
        from: usize,
        to: usize,
        weight: String,
    },
    #[error("non-positive weight from {from} to {to}: {weight}")]
    NonPositiveWeight {
        from: usize,
        to: usize,
        weight: String,
    },
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TraceDependency {
    from: usize,
    to: usize,
    weight: f64,
}

impl Sealed for TraceDependency {}
impl BaseType for TraceDependency {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl TraceDependency {
    pub fn new_validated(
        from: usize,
        to: usize,
        weight: f64,
    ) -> Result<Self, TraceDependencyError> {
        match weight.is_finite() {
            true => match weight > 0.0 {
                true => Ok(Self { from, to, weight }),
                false => Err(TraceDependencyError::NonPositiveWeight {
                    from,
                    to,
                    weight: format!("{}", weight),
                }),
            },
            false => Err(TraceDependencyError::NonFiniteWeight {
                from,
                to,
                weight: format!("{}", weight),
            }),
        }
    }

    pub fn from_index(&self) -> usize {
        self.from
    }
    pub fn to_index(&self) -> usize {
        self.to
    }
    pub fn weight(&self) -> f64 {
        self.weight
    }
}
