// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_meta_00_greedy_phi_selector.rs bytes=2100 sha256=129214a7198c334cb41a9512c9163940472ba2c22c920e4f21562b450ede2caf
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;

use crate::obstruction_engine::contracts::types::contract_meta_00_greedy_phi_selector::{
    Meta00SelectorValidityViolation, Meta00SelectorValidityWitness,
};
use crate::obstruction_engine::meta::meta_00_greedy_phi_selector::Meta00GreedyPhiSelector;

pub struct Meta00GreedyPhiSelectorValidator;

impl Validator<Meta00GreedyPhiSelector> for Meta00GreedyPhiSelectorValidator {
    type Witness = Meta00SelectorValidityWitness;
    type Violation = Meta00SelectorValidityViolation;
    const VALIDATOR_ID: &'static str = "V_META00_SELECTOR_001";
    const SUBJECT_TYPE: &'static str = "Meta00GreedyPhiSelector";
    const PROPERTY: &'static str = "meta_00_selector_validity";

    fn validate(
        subject: &Meta00GreedyPhiSelector,
    ) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut v = Vec::new();

        if !subject.threshold().is_finite() {
            v.push(Meta00SelectorValidityViolation::NonFiniteThreshold);
        }

        if v.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(Meta00SelectorValidityWitness),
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
crate::submit_validator!(Meta00GreedyPhiSelectorValidator, Meta00GreedyPhiSelector);
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_meta_00_greedy_phi_selector.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_meta_00_greedy_phi_selector.rs bytes=1991 sha256=10f82505fbf1c83a8bbae9e1c6b041f64082fc5936f797d45504681bb81dadf5
use crate::contracts::validation::artifact::{ValidationArtifact, ValidationWitnessOrViolationSet};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;

use crate::contracts::types::contract_meta_00_greedy_phi_selector::{
    Meta00SelectorValidityViolation, Meta00SelectorValidityWitness,
};
use crate::meta::meta_00_greedy_phi_selector::Meta00GreedyPhiSelector;

pub struct Meta00GreedyPhiSelectorValidator;

impl Validator<Meta00GreedyPhiSelector> for Meta00GreedyPhiSelectorValidator {
    type Witness = Meta00SelectorValidityWitness;
    type Violation = Meta00SelectorValidityViolation;
    const VALIDATOR_ID: &'static str = "V_META00_SELECTOR_001";
    const SUBJECT_TYPE: &'static str = "Meta00GreedyPhiSelector";
    const PROPERTY: &'static str = "meta_00_selector_validity";

    fn validate(
        subject: &Meta00GreedyPhiSelector,
    ) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut v = Vec::new();

        if !subject.threshold().is_finite() {
            v.push(Meta00SelectorValidityViolation::NonFiniteThreshold);
        }

        if v.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(Meta00SelectorValidityWitness),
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
crate::submit_validator!(Meta00GreedyPhiSelectorValidator, Meta00GreedyPhiSelector);
// --- end source: omega_engine_v0.0.1__validation__types__validation_meta_00_greedy_phi_selector.rs
