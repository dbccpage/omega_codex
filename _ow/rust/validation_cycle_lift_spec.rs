// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_cycle_lift_spec.rs bytes=2097 sha256=493681eaf6f6965202bd45a332824aa7f12752ef154664cedff48f41bd75e15f
use crate::obstruction_engine::contracts::types::contract_cycle_lift_spec::{
    CycleLiftSpecValidityViolation, CycleLiftSpecValidityWitness,
};
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;
use crate::obstruction_engine::types::cycle_lift_spec::CycleLiftSpec;

pub struct CycleLiftSpecValidator;

impl Validator<CycleLiftSpec> for CycleLiftSpecValidator {
    type Witness = CycleLiftSpecValidityWitness;
    type Violation = CycleLiftSpecValidityViolation;
    const VALIDATOR_ID: &'static str = "V_CYCLE_LIFT_SPEC_001";
    const SUBJECT_TYPE: &'static str = "CycleLiftSpec";
    const PROPERTY: &'static str = "structural_validity";

    fn validate(subject: &CycleLiftSpec) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut v = Vec::new();
        if subject.cycle_node_indices().len() < 3 {
            v.push(CycleLiftSpecValidityViolation::CycleTooShort);
        }
        if !subject.lift_scale().is_finite() {
            v.push(CycleLiftSpecValidityViolation::NonFiniteLiftScale);
        }

        if v.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(CycleLiftSpecValidityWitness),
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
crate::submit_validator!(CycleLiftSpecValidator, CycleLiftSpec);
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_cycle_lift_spec.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_cycle_lift_spec.rs bytes=1988 sha256=9389cbe51c6945798e64baa576c7364e40bbadf39860732ba5b4b7df423440b2
use crate::contracts::types::contract_cycle_lift_spec::{
    CycleLiftSpecValidityViolation, CycleLiftSpecValidityWitness,
};
use crate::contracts::validation::artifact::{ValidationArtifact, ValidationWitnessOrViolationSet};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;
use crate::types::cycle_lift_spec::CycleLiftSpec;

pub struct CycleLiftSpecValidator;

impl Validator<CycleLiftSpec> for CycleLiftSpecValidator {
    type Witness = CycleLiftSpecValidityWitness;
    type Violation = CycleLiftSpecValidityViolation;
    const VALIDATOR_ID: &'static str = "V_CYCLE_LIFT_SPEC_001";
    const SUBJECT_TYPE: &'static str = "CycleLiftSpec";
    const PROPERTY: &'static str = "structural_validity";

    fn validate(subject: &CycleLiftSpec) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut v = Vec::new();
        if subject.cycle_node_indices().len() < 3 {
            v.push(CycleLiftSpecValidityViolation::CycleTooShort);
        }
        if !subject.lift_scale().is_finite() {
            v.push(CycleLiftSpecValidityViolation::NonFiniteLiftScale);
        }

        if v.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(CycleLiftSpecValidityWitness),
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
crate::submit_validator!(CycleLiftSpecValidator, CycleLiftSpec);
// --- end source: omega_engine_v0.0.1__validation__types__validation_cycle_lift_spec.rs
