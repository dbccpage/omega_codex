// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_cycle1.rs bytes=2396 sha256=7d505e6a6fa64b93f07898719b289d40daec9039a3570648dee6484884667f22
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;

use crate::obstruction_engine::contracts::types::contract_cycle1::{
    Cycle1ValidityViolation, Cycle1ValidityWitness,
};
use crate::obstruction_engine::types::cycle::Cycle1;

pub struct Cycle1Validator;

impl Validator<Cycle1> for Cycle1Validator {
    type Witness = Cycle1ValidityWitness;
    type Violation = Cycle1ValidityViolation;

    const VALIDATOR_ID: &'static str = "V_CYCLE1_VALIDITY_001";
    const SUBJECT_TYPE: &'static str = "Cycle1";
    const PROPERTY: &'static str = "cycle1_validity";

    fn validate(cycle: &Cycle1) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut violations = Vec::new();

        // Cycle1 is a proof-guarded wrapper over Chain1. The topological invariant
        // boundary=0 is enforced internally by the builder engine before construction.
        // Statically, we only need to assure the underlying chain is structurally finite.
        for (_i, &v) in cycle.coefficients().iter().enumerate() {
            if !v.is_finite() {
                violations.push(Cycle1ValidityViolation::InvalidInnerChain);
                break; // Only need one to invalidate
            }
        }

        if violations.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(Cycle1ValidityWitness {
                    dimension: cycle.dimension(),
                    l1_norm: cycle.l1_norm(),
                }),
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

crate::submit_validator!(Cycle1Validator, Cycle1);
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_cycle1.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_cycle1.rs bytes=2296 sha256=1f6e97c38a7992b6815ebe96dc73eefcebd92130f721ce168bbe33cfac714a97
use crate::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;

use crate::contracts::types::contract_cycle1::{
    Cycle1ValidityViolation, Cycle1ValidityWitness,
};
use crate::types::cycle::Cycle1;

pub struct Cycle1Validator;

impl Validator<Cycle1> for Cycle1Validator {
    type Witness = Cycle1ValidityWitness;
    type Violation = Cycle1ValidityViolation;

    const VALIDATOR_ID: &'static str = "V_CYCLE1_VALIDITY_001";
    const SUBJECT_TYPE: &'static str = "Cycle1";
    const PROPERTY: &'static str = "cycle1_validity";

    fn validate(cycle: &Cycle1) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut violations = Vec::new();

        // Cycle1 is a proof-guarded wrapper over Chain1. The topological invariant
        // boundary=0 is enforced internally by the builder engine before construction.
        // Statically, we only need to assure the underlying chain is structurally finite.
        for (_i, &v) in cycle.coefficients().iter().enumerate() {
            if !v.is_finite() {
                violations.push(Cycle1ValidityViolation::InvalidInnerChain);
                break; // Only need one to invalidate
            }
        }

        if violations.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(Cycle1ValidityWitness {
                    dimension: cycle.dimension(),
                    l1_norm: cycle.l1_norm(),
                }),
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

crate::submit_validator!(Cycle1Validator, Cycle1);
// --- end source: omega_engine_v0.0.1__validation__types__validation_cycle1.rs
