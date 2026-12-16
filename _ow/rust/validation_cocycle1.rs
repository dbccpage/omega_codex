// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_cocycle1.rs bytes=2145 sha256=1f4573e7548376b92b1f3bde8c46396e3469649d6b86058140adc9b787ae3019
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;

use crate::obstruction_engine::contracts::types::contract_cocycle1::{
    Cocycle1ValidityViolation, Cocycle1ValidityWitness,
};
use crate::obstruction_engine::types::cocycle::Cocycle1;

pub struct Cocycle1Validator;

impl Validator<Cocycle1> for Cocycle1Validator {
    type Witness = Cocycle1ValidityWitness;
    type Violation = Cocycle1ValidityViolation;

    const VALIDATOR_ID: &'static str = "V_COCYCLE1_VALIDITY_001";
    const SUBJECT_TYPE: &'static str = "Cocycle1";
    const PROPERTY: &'static str = "cocycle1_validity";

    fn validate(cocycle: &Cocycle1) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut violations = Vec::new();

        for (_i, &v) in cocycle.coefficients().iter().enumerate() {
            if !v.is_finite() {
                violations.push(Cocycle1ValidityViolation::InvalidInnerCochain);
                break;
            }
        }

        if violations.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(Cocycle1ValidityWitness {
                    dimension: cocycle.dimension(),
                    l1_norm: cocycle.l1_norm(),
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

crate::submit_validator!(Cocycle1Validator, Cocycle1);
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_cocycle1.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_cocycle1.rs bytes=2018 sha256=bbd9ef528c9022d054221f82fe066f0eb927ed8cd4a566b53fa8716f2619577e
use crate::contracts::validation::artifact::{ValidationArtifact, ValidationWitnessOrViolationSet};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;

use crate::contracts::types::contract_cocycle1::{
    Cocycle1ValidityViolation, Cocycle1ValidityWitness,
};
use crate::types::cocycle::Cocycle1;

pub struct Cocycle1Validator;

impl Validator<Cocycle1> for Cocycle1Validator {
    type Witness = Cocycle1ValidityWitness;
    type Violation = Cocycle1ValidityViolation;

    const VALIDATOR_ID: &'static str = "V_COCYCLE1_VALIDITY_001";
    const SUBJECT_TYPE: &'static str = "Cocycle1";
    const PROPERTY: &'static str = "cocycle1_validity";

    fn validate(cocycle: &Cocycle1) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut violations = Vec::new();

        for &v in cocycle.coefficients().iter() {
            if !v.is_finite() {
                violations.push(Cocycle1ValidityViolation::InvalidInnerCochain);
                break;
            }
        }

        if violations.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(Cocycle1ValidityWitness {
                    dimension: cocycle.dimension(),
                    l1_norm: cocycle.l1_norm(),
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

crate::submit_validator!(Cocycle1Validator, Cocycle1);
// --- end source: omega_engine_v0.0.1__validation__types__validation_cocycle1.rs
