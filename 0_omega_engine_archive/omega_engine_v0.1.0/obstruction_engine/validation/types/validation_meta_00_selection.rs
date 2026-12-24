use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;

use crate::obstruction_engine::contracts::types::contract_meta_00_selection::{
    Meta00SelectionValidityViolation, Meta00SelectionValidityWitness,
};
use crate::obstruction_engine::types::meta_00_selection::Meta00Selection;

pub struct Meta00SelectionValidator;

impl Validator<Meta00Selection> for Meta00SelectionValidator {
    type Witness = Meta00SelectionValidityWitness;
    type Violation = Meta00SelectionValidityViolation;
    const VALIDATOR_ID: &'static str = "V_META00_SELECTION_001";
    const SUBJECT_TYPE: &'static str = "Meta00Selection";
    const PROPERTY: &'static str = "meta_00_selection_validity";

    fn validate(subject: &Meta00Selection) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut v = Vec::new();

        if !subject.phi_before().is_finite() {
            v.push(Meta00SelectionValidityViolation::NonFinitePhiBefore);
        }
        if !subject.phi_after().is_finite() {
            v.push(Meta00SelectionValidityViolation::NonFinitePhiAfter);
        }
        let delta = subject.phi_before() - subject.phi_after();
        if !delta.is_finite() || delta <= 0.0 {
            v.push(Meta00SelectionValidityViolation::InvalidPhiDelta);
        }

        if v.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(Meta00SelectionValidityWitness),
            }
        } else {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Invalid,
                payload: ValidationWitnessOrViolationSet::Violations(v),
            }
        }
    }
}
crate::submit_validator!(Meta00SelectionValidator, Meta00Selection);
