use crate::obstruction_engine::contracts::types::contract_cycle_lift_result::{
    CycleLiftResultValidityViolation, CycleLiftResultValidityWitness,
};
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;
use crate::obstruction_engine::types::cycle_lift_result::CycleLiftResult;

pub struct CycleLiftResultValidator;

impl Validator<CycleLiftResult> for CycleLiftResultValidator {
    type Witness = CycleLiftResultValidityWitness;
    type Violation = CycleLiftResultValidityViolation;
    const VALIDATOR_ID: &'static str = "V_CYCLE_LIFT_RESULT_001";
    const SUBJECT_TYPE: &'static str = "CycleLiftResult";
    const PROPERTY: &'static str = "structural_validity";

    fn validate(subject: &CycleLiftResult) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut v = Vec::new();
        if subject.added_nodes() == 0 {
            v.push(CycleLiftResultValidityViolation::ZeroAddedNodes);
        }
        if subject.added_edges() == 0 {
            v.push(CycleLiftResultValidityViolation::ZeroAddedEdges);
        }
        if subject.created_node_names().len() != subject.added_nodes() {
            v.push(CycleLiftResultValidityViolation::CreatedNodeNamesLengthMismatch);
        }

        if v.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(CycleLiftResultValidityWitness),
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
crate::submit_validator!(CycleLiftResultValidator, CycleLiftResult);
