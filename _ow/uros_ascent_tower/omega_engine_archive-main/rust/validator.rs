use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::artifact::ValidationArtifact;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

pub trait Validator<S> {
    type Witness: ValidationWitness;
    type Violation: ValidationViolation;

    const VALIDATOR_ID: &'static str;
    const SUBJECT_TYPE: &'static str;
    const PROPERTY: &'static str;

    fn validate(subject: &S) -> ValidationArtifact<Self::Witness, Self::Violation>;
}
