use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;
use crate::obstruction_engine::types::operator_signature::MorphismType;

use core::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegionCategory {
    General,
    MathSeries,
    Discrete,
    MlControl,
}

impl fmt::Display for RegionCategory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::General => write!(f, "General"),
            Self::MathSeries => write!(f, "Math.Series"),
            Self::Discrete => write!(f, "Discrete"),
            Self::MlControl => write!(f, "ML.Control"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LatticeRegion {
    id_range: (usize, usize),
    tier: usize,
    category: RegionCategory,
    morphism_type: MorphismType,
}

impl Sealed for LatticeRegion {}
impl BaseType for LatticeRegion {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl LatticeRegion {
    pub fn new(
        id_range: (usize, usize),
        tier: usize,
        category: RegionCategory,
        morphism_type: MorphismType,
    ) -> Result<Self, String> {
        Ok(Self {
            id_range,
            tier,
            category,
            morphism_type,
        })
    }

    pub fn id_range(&self) -> (usize, usize) {
        self.id_range
    }
    pub fn tier(&self) -> usize {
        self.tier
    }
    pub fn category(&self) -> RegionCategory {
        self.category
    }
    pub fn morphism_type(&self) -> MorphismType {
        self.morphism_type.clone()
    }
}

#[derive(Hash, Eq, PartialEq, Clone, Copy, Debug)]
pub struct RegionId(pub usize);
