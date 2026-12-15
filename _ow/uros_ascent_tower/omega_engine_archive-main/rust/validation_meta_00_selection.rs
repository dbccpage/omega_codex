// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_meta_00_selection.rs bytes=2338 sha256=2f3ab44838977092dddadffdd0fec29104ceaba443d694855d481703a96e5a07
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_meta_00_selection.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_meta_00_selection.rs bytes=2229 sha256=40ef027ae82eccaff3fdeb65dc5aa0878647851b1491188bbb0c472c2d28296c
use crate::contracts::validation::artifact::{ValidationArtifact, ValidationWitnessOrViolationSet};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;

use crate::contracts::types::contract_meta_00_selection::{
    Meta00SelectionValidityViolation, Meta00SelectionValidityWitness,
};
use crate::types::meta_00_selection::Meta00Selection;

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
// --- end source: omega_engine_v0.0.1__validation__types__validation_meta_00_selection.rs
