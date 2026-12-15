use crate::obstruction_engine::contracts::base_contracts::kinds::BaseType;
use crate::obstruction_engine::contracts::base_contracts::sealed::Sealed;

pub const FEAT_LINEAR: u64 = 1 << 0;
pub const FEAT_MULTIPLICATIVE: u64 = 1 << 1;
pub const FEAT_DIGIT: u64 = 1 << 2;
pub const FEAT_NONLINEAR: u64 = 1 << 3;
pub const FEAT_SIGN_SENSITIVE: u64 = 1 << 4;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MorphismType {
    Compute,
    Algebraic,
}

#[derive(Debug, Clone)]
pub struct OperatorSignature {
    arity: usize,
    complexity: usize,
    phi_profile: Vec<f64>,
    feature_flags: u64,
}

impl Sealed for OperatorSignature {}
impl BaseType for OperatorSignature {
    fn schema() -> &'static crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef {
        static STUB_SCHEMA: crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef = crate::obstruction_engine::contracts::base_contracts::kinds::SchemaRef("STUB_SCHEMA");
        &STUB_SCHEMA
    }
    fn validate(&self) -> Result<crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness, crate::obstruction_engine::contracts::base_contracts::kinds::ValidationViolation> {
        Ok(crate::obstruction_engine::contracts::base_contracts::kinds::ValidationWitness { validation_id: "default_stub" })
    }
}

impl OperatorSignature {
    pub fn new(
        arity: usize,
        complexity: usize,
        phi_profile: Vec<f64>,
        feature_flags: u64,
    ) -> Result<Self, String> {
        if arity == 0 {
            return Err("operator signature arity must be positive".into());
        }
        if complexity == 0 {
            return Err("operator signature complexity must be positive".into());
        }
        if phi_profile.iter().any(|value| !value.is_finite()) {
            return Err("operator signature phi profile must be finite".into());
        }
        let _ = feature_flags;

        Ok(Self {
            arity,
            complexity,
            phi_profile,
            feature_flags,
        })
    }

    pub fn arity(&self) -> usize {
        self.arity
    }
    pub fn complexity(&self) -> usize {
        self.complexity
    }
    pub fn phi_profile(&self) -> &[f64] {
        &self.phi_profile
    }
    pub fn feature_flags(&self) -> u64 {
        self.feature_flags
    }
}
