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
