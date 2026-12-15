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
