// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_chain.rs bytes=2767 sha256=5f97687ff6642df78ef7b81c75a5219dd67c5fe6d4de6be15774bcb410882478
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;

use crate::obstruction_engine::contracts::types::contract_chain::{
    ChainValidityViolation, ChainValidityWitness,
};
use crate::obstruction_engine::algebra::homological::chain0::Chain0;
use crate::obstruction_engine::algebra::homological::chain1::Chain1;
use crate::obstruction_engine::algebra::homological::chain2::Chain2;

macro_rules! impl_chain_validator {
    ($validator:ident, $type:ident, $id:expr) => {
        pub struct $validator;
        impl Validator<$type> for $validator {
            type Witness = ChainValidityWitness;
            type Violation = ChainValidityViolation;

            const VALIDATOR_ID: &'static str = $id;
            const SUBJECT_TYPE: &'static str = stringify!($type);
            const PROPERTY: &'static str = "chain_validity";

            fn validate(chain: &$type) -> ValidationArtifact<Self::Witness, Self::Violation> {
                let mut violations = Vec::new();

                for (i, &v) in chain.coefficients().iter().enumerate() {
                    if !v.is_finite() {
                        violations.push(ChainValidityViolation::NonFiniteCoefficient { index: i });
                    }
                }

                if violations.is_empty() {
                    ValidationArtifact {
                        validator_id: Self::VALIDATOR_ID,
                        subject_type: Self::SUBJECT_TYPE,
                        property: Self::PROPERTY,
                        decision: ValidationDecision::Valid,
                        payload: ValidationWitnessOrViolationSet::Witness(ChainValidityWitness {
                            dimension: chain.dimension(),
                        }),
                    }
                } else {
                    ValidationArtifact {
                        validator_id: Self::VALIDATOR_ID,
                        subject_type: Self::SUBJECT_TYPE,
                        property: Self::PROPERTY,
                        decision: ValidationDecision::Invalid,
                        payload: ValidationWitnessOrViolationSet::Violations(violations),
                    }
                }
            }
        }
        crate::submit_validator!($validator, $type);
    };
}

impl_chain_validator!(Chain0Validator, Chain0, "V_CHAIN_VALIDITY_000");
impl_chain_validator!(Chain1Validator, Chain1, "V_CHAIN_VALIDITY_001");
impl_chain_validator!(Chain2Validator, Chain2, "V_CHAIN_VALIDITY_002");
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_chain.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_chain.rs bytes=2627 sha256=9a2d3340cdff9edf9d0f27a73550ca15423bd9f5aed4c23c32b5c3405a12d2cb
use crate::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;

use crate::contracts::types::contract_chain::{
    ChainValidityViolation, ChainValidityWitness,
};
use crate::algebra::homological::chain0::Chain0;
use crate::algebra::homological::chain1::Chain1;
use crate::algebra::homological::chain2::Chain2;

macro_rules! impl_chain_validator {
    ($validator:ident, $type:ident, $id:expr) => {
        pub struct $validator;
        impl Validator<$type> for $validator {
            type Witness = ChainValidityWitness;
            type Violation = ChainValidityViolation;

            const VALIDATOR_ID: &'static str = $id;
            const SUBJECT_TYPE: &'static str = stringify!($type);
            const PROPERTY: &'static str = "chain_validity";

            fn validate(chain: &$type) -> ValidationArtifact<Self::Witness, Self::Violation> {
                let mut violations = Vec::new();

                for (i, &v) in chain.coefficients().iter().enumerate() {
                    if !v.is_finite() {
                        violations.push(ChainValidityViolation::NonFiniteCoefficient { index: i });
                    }
                }

                if violations.is_empty() {
                    ValidationArtifact {
                        validator_id: Self::VALIDATOR_ID,
                        subject_type: Self::SUBJECT_TYPE,
                        property: Self::PROPERTY,
                        decision: ValidationDecision::Valid,
                        payload: ValidationWitnessOrViolationSet::Witness(ChainValidityWitness {
                            dimension: chain.dimension(),
                        }),
                    }
                } else {
                    ValidationArtifact {
                        validator_id: Self::VALIDATOR_ID,
                        subject_type: Self::SUBJECT_TYPE,
                        property: Self::PROPERTY,
                        decision: ValidationDecision::Invalid,
                        payload: ValidationWitnessOrViolationSet::Violations(violations),
                    }
                }
            }
        }
        crate::submit_validator!($validator, $type);
    };
}

impl_chain_validator!(Chain0Validator, Chain0, "V_CHAIN_VALIDITY_000");
impl_chain_validator!(Chain1Validator, Chain1, "V_CHAIN_VALIDITY_001");
impl_chain_validator!(Chain2Validator, Chain2, "V_CHAIN_VALIDITY_002");
// --- end source: omega_engine_v0.0.1__validation__types__validation_chain.rs
