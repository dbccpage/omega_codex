use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;
use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::types::Loop;

// Note: dimension data extraction has been decoupled into obstruction_engine::analysis::string_topology_analysis

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LoopClosureWitness {
    pub points_checked: usize,
}

impl ValidationWitness for LoopClosureWitness {
    fn property(&self) -> &'static str {
        "loop_closedness"
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum LoopClosureViolation {
    InsufficientPoints { point_count: usize },
    EndpointsNotEqual,
}

impl ValidationViolation for LoopClosureViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::InsufficientPoints { .. } => "INSUFFICIENT_POINTS",
            Self::EndpointsNotEqual => "ENDPOINTS_NOT_EQUAL",
        }
    }
}

pub struct LoopClosureValidator;

impl Validator<Loop> for LoopClosureValidator {
    type Witness = LoopClosureWitness;
    type Violation = LoopClosureViolation;

    const VALIDATOR_ID: &'static str = "V_LOOP_CLOSURE_001";
    const SUBJECT_TYPE: &'static str = "Loop";
    const PROPERTY: &'static str = "loop_closedness";

    fn validate(subject: &Loop) -> ValidationArtifact<Self::Witness, Self::Violation> {
        if subject.points().len() < 2 {
            return ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Invalid,
                payload: ValidationWitnessOrViolationSet::Violations(vec![
                    LoopClosureViolation::InsufficientPoints {
                        point_count: subject.points().len(),
                    },
                ]),
            };
        }

        if subject.points().first() == subject.points().last() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(LoopClosureWitness {
                    points_checked: subject.points().len(),
                }),
            }
        } else {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Invalid,
                payload: ValidationWitnessOrViolationSet::Violations(vec![
                    LoopClosureViolation::EndpointsNotEqual,
                ]),
            }
        }
    }
}

crate::submit_validator!(LoopClosureValidator, Loop);

#[cfg(test)]
mod tests {
    use crate::obstruction_engine::contracts::validation::validator::Validator;

    fn assert_is_validator<V, S>()
    where
        V: Validator<S>,
    {}

    #[test]
    fn string_topology_validators_trait_checks() {
        use super::*;
        use crate::obstruction_engine::types::Loop;
        assert_is_validator::<LoopClosureValidator, Loop>();
    }
}
