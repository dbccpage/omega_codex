use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;
use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SectionPosetCompatibilityWitness {
    pub section_entry_count: usize,
    pub poset_node_count: usize,
}

impl ValidationWitness for SectionPosetCompatibilityWitness {
    fn property(&self) -> &'static str {
        "section_poset_compatibility"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum SectionPosetCompatibilityViolation {
    NodeCountMismatch { section_len: usize, poset_nodes: usize },
    MissingSectionValue { missing_node: String },
}

impl ValidationViolation for SectionPosetCompatibilityViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::NodeCountMismatch { .. } => "NODE_COUNT_MISMATCH",
            Self::MissingSectionValue { .. } => "MISSING_SECTION_VALUE",
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SectionValidityWitness {
    pub num_values: usize,
}

impl ValidationWitness for SectionValidityWitness {
    fn property(&self) -> &'static str {
        "section_validity"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum SectionValidityViolation {
    NonFiniteValue { node: String },
}

impl ValidationViolation for SectionValidityViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::NonFiniteValue { .. } => "NON_FINITE_VALUE",
        }
    }
}
