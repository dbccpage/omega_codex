use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;
use serde::{Deserialize, Serialize};

pub const PROPERTY_LATTICE_REGION_VALIDITY: &str = "lattice_region_validity";

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LatticeRegionWitness;

impl ValidationWitness for LatticeRegionWitness {
    fn property(&self) -> &'static str {
        PROPERTY_LATTICE_REGION_VALIDITY
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum LatticeRegionViolation {
    InvalidRange,
}

impl LatticeRegionViolation {
    pub fn all_codes() -> &'static [&'static str] {
        &["INVALID_RANGE"]
    }
}

impl ValidationViolation for LatticeRegionViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::InvalidRange => "INVALID_RANGE",
        }
    }
}
