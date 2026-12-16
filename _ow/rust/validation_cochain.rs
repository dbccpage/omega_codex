// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_cochain.rs bytes=2715 sha256=ac28ef26dc2b3b65bed04117351d3e1490aad236819d39fb732d4458989ac86f
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;

use crate::obstruction_engine::contracts::types::contract_cochain::{
    CochainValidityViolation, CochainValidityWitness,
};
use crate::obstruction_engine::types::cochain::{Cochain0, Cochain1, Cochain2};

macro_rules! impl_cochain_validator {
    ($validator:ident, $type:ident, $id:expr) => {
        pub struct $validator;
        impl Validator<$type> for $validator {
            type Witness = CochainValidityWitness;
            type Violation = CochainValidityViolation;

            const VALIDATOR_ID: &'static str = $id;
            const SUBJECT_TYPE: &'static str = stringify!($type);
            const PROPERTY: &'static str = "cochain_validity";

            fn validate(cochain: &$type) -> ValidationArtifact<Self::Witness, Self::Violation> {
                let mut violations = Vec::new();

                for (i, &v) in cochain.coefficients().iter().enumerate() {
                    if !v.is_finite() {
                        violations
                            .push(CochainValidityViolation::NonFiniteCoefficient { index: i });
                    }
                }

                if violations.is_empty() {
                    ValidationArtifact {
                        validator_id: Self::VALIDATOR_ID,
                        subject_type: Self::SUBJECT_TYPE,
                        property: Self::PROPERTY,
                        decision: ValidationDecision::Valid,
                        payload: ValidationWitnessOrViolationSet::Witness(CochainValidityWitness {
                            dimension: cochain.dimension(),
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

impl_cochain_validator!(Cochain0Validator, Cochain0, "V_COCHAIN_VALIDITY_000");
impl_cochain_validator!(Cochain1Validator, Cochain1, "V_COCHAIN_VALIDITY_001");
impl_cochain_validator!(Cochain2Validator, Cochain2, "V_COCHAIN_VALIDITY_002");
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_cochain.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_cochain.rs bytes=2597 sha256=8f150341122228bc380fee2ae11099788ff53628306cef24f21623594842c409
use crate::contracts::validation::artifact::{ValidationArtifact, ValidationWitnessOrViolationSet};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;

use crate::contracts::types::contract_cochain::{CochainValidityViolation, CochainValidityWitness};
use crate::types::cochain::{Cochain0, Cochain1, Cochain2};

macro_rules! impl_cochain_validator {
    ($validator:ident, $type:ident, $id:expr) => {
        pub struct $validator;
        impl Validator<$type> for $validator {
            type Witness = CochainValidityWitness;
            type Violation = CochainValidityViolation;

            const VALIDATOR_ID: &'static str = $id;
            const SUBJECT_TYPE: &'static str = stringify!($type);
            const PROPERTY: &'static str = "cochain_validity";

            fn validate(cochain: &$type) -> ValidationArtifact<Self::Witness, Self::Violation> {
                let mut violations = Vec::new();

                for (i, &v) in cochain.coefficients().iter().enumerate() {
                    if !v.is_finite() {
                        violations
                            .push(CochainValidityViolation::NonFiniteCoefficient { index: i });
                    }
                }

                if violations.is_empty() {
                    ValidationArtifact {
                        validator_id: Self::VALIDATOR_ID,
                        subject_type: Self::SUBJECT_TYPE,
                        property: Self::PROPERTY,
                        decision: ValidationDecision::Valid,
                        payload: ValidationWitnessOrViolationSet::Witness(CochainValidityWitness {
                            dimension: cochain.dimension(),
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

impl_cochain_validator!(Cochain0Validator, Cochain0, "V_COCHAIN_VALIDITY_000");
impl_cochain_validator!(Cochain1Validator, Cochain1, "V_COCHAIN_VALIDITY_001");
impl_cochain_validator!(Cochain2Validator, Cochain2, "V_COCHAIN_VALIDITY_002");
// --- end source: omega_engine_v0.0.1__validation__types__validation_cochain.rs
