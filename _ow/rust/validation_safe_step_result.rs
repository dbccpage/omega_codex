// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_safe_step_result.rs bytes=2417 sha256=e574db6e698beeaf2118a514ff7927cfb9340855e5dbd36a9d48b608ba50712f
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;

use crate::obstruction_engine::contracts::types::contract_safe_step_result::{
    SafeStepResultViolation, SafeStepResultWitness,
};
use crate::obstruction_engine::types::safe_step_result::SafeStepResult;

pub struct SafeStepResultValidator;
impl Validator<SafeStepResult> for SafeStepResultValidator {
    type Witness = SafeStepResultWitness;
    type Violation = SafeStepResultViolation;
    const VALIDATOR_ID: &'static str = "V_SAFE_STEP_RESULT_001";
    const SUBJECT_TYPE: &'static str = "SafeStepResult";
    const PROPERTY: &'static str = "safe_step_result_validity";

    fn validate(subject: &SafeStepResult) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut v = Vec::new();

        if !subject.step.is_finite() {
            v.push(SafeStepResultViolation::NonFiniteStep);
        } else if subject.step <= 0.0 || subject.step > 1.0 {
            v.push(SafeStepResultViolation::StepOutOfRange);
        }

        if !subject.max_sv.is_finite() {
            v.push(SafeStepResultViolation::NonFiniteMaxSv);
        } else if subject.max_sv < 0.0 {
            v.push(SafeStepResultViolation::NegativeMaxSv);
        }

        if subject.dimensions.0 == 0 || subject.dimensions.1 == 0 {
            v.push(SafeStepResultViolation::ZeroDimension);
        }

        if v.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(SafeStepResultWitness),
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
crate::submit_validator!(SafeStepResultValidator, SafeStepResult);
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_safe_step_result.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_safe_step_result.rs bytes=2308 sha256=f0845c608ca1457ee6ee452842b2ee7b1664af4f357a9d9995525107fd12d3ba
use crate::contracts::validation::artifact::{ValidationArtifact, ValidationWitnessOrViolationSet};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;

use crate::contracts::types::contract_safe_step_result::{
    SafeStepResultViolation, SafeStepResultWitness,
};
use crate::types::safe_step_result::SafeStepResult;

pub struct SafeStepResultValidator;
impl Validator<SafeStepResult> for SafeStepResultValidator {
    type Witness = SafeStepResultWitness;
    type Violation = SafeStepResultViolation;
    const VALIDATOR_ID: &'static str = "V_SAFE_STEP_RESULT_001";
    const SUBJECT_TYPE: &'static str = "SafeStepResult";
    const PROPERTY: &'static str = "safe_step_result_validity";

    fn validate(subject: &SafeStepResult) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut v = Vec::new();

        if !subject.step.is_finite() {
            v.push(SafeStepResultViolation::NonFiniteStep);
        } else if subject.step <= 0.0 || subject.step > 1.0 {
            v.push(SafeStepResultViolation::StepOutOfRange);
        }

        if !subject.max_sv.is_finite() {
            v.push(SafeStepResultViolation::NonFiniteMaxSv);
        } else if subject.max_sv < 0.0 {
            v.push(SafeStepResultViolation::NegativeMaxSv);
        }

        if subject.dimensions.0 == 0 || subject.dimensions.1 == 0 {
            v.push(SafeStepResultViolation::ZeroDimension);
        }

        if v.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(SafeStepResultWitness),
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
crate::submit_validator!(SafeStepResultValidator, SafeStepResult);
// --- end source: omega_engine_v0.0.1__validation__types__validation_safe_step_result.rs
