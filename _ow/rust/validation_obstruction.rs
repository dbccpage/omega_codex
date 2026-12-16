// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_obstruction.rs bytes=2527 sha256=520d2256929f76a08ca55e5754bc6a31fc71419a50f39f9a6179bc2b967a85af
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
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_obstruction.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_obstruction.rs bytes=2407 sha256=0a4e5204638b12c859f8c1d13677188b239f04816d7339d416c296e735ff553f
use crate::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;

use crate::types::obstruction::Obstruction;
use crate::types::Topology;
use crate::contracts::types::contract_obstruction::{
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
// --- end source: omega_engine_v0.0.1__validation__types__validation_obstruction.rs
