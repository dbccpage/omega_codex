use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;

use crate::obstruction_engine::types::obstruction::Obstruction;
use crate::obstruction_engine::types::Topology;
use crate::obstruction_engine::contracts::types::contract_obstruction::{
    ObstructionWitness, ObstructionViolation, PROPERTY_OBSTRUCTION_VALIDITY,
};

pub struct ObstructionValidator;

impl Validator<Obstruction> for ObstructionValidator {
    type Witness = ObstructionWitness;
    type Violation = ObstructionViolation;

    const VALIDATOR_ID: &'static str = "V_OBSTRUCTION_001";
    const SUBJECT_TYPE: &'static str = "Obstruction";
    const PROPERTY: &'static str = PROPERTY_OBSTRUCTION_VALIDITY;

    fn validate(obstruction: &Obstruction) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut violations = Vec::new();

        let expected_dim = match obstruction.topology() {
            Topology::Independent { edge_count } => *edge_count,
            Topology::Graph(graph) => graph.num_edges(),
        };

        if obstruction.dimension() != expected_dim {
            violations.push(ObstructionViolation::DimensionMismatch {
                expected: expected_dim,
                got: obstruction.dimension(),
            });
        }

        for &val in obstruction.delta() {
            if !val.is_finite() {
                violations.push(ObstructionViolation::NonFiniteDeltaValue);
                break;
            }
        }

        if violations.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(ObstructionWitness),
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

crate::submit_validator!(ObstructionValidator, Obstruction);
