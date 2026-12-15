use serde::{Deserialize, Serialize};

use crate::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;
use crate::types::trace_step::{TraceStep, TraceDependency};
use crate::contracts::types::contract_trace_step::{
    TraceStepValidityWitness, TraceStepValidityViolation,
    TraceDependencyValidityWitness, TraceDependencyValidityViolation,
};

// â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
// TraceStepValidator
// â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•

pub struct TraceStepValidator;

impl Validator<TraceStep> for TraceStepValidator {
    type Witness = TraceStepValidityWitness;
    type Violation = TraceStepValidityViolation;

    const VALIDATOR_ID: &'static str = "V_TRACE_STEP_001";
    const SUBJECT_TYPE: &'static str = "TraceStep";
    const PROPERTY: &'static str = "trace_step_validity";

    fn validate(subject: &TraceStep) -> ValidationArtifact<Self::Witness, Self::Violation> {
        match subject.score().is_finite() {
            true => ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(TraceStepValidityWitness {
                    index: subject.index(),
                    score_is_finite: true,
                }),
            },
            false => ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Invalid,
                payload: ValidationWitnessOrViolationSet::Violations(vec![
                    TraceStepValidityViolation::NonFiniteScore { index: subject.index() },
                ]),
            },
        }
    }
}

crate::submit_validator!(TraceStepValidator, TraceStep);

// â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•
// TraceDependencyValidator
// â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•â•

pub struct TraceDependencyValidator;

impl Validator<TraceDependency> for TraceDependencyValidator {
    type Witness = TraceDependencyValidityWitness;
    type Violation = TraceDependencyValidityViolation;

    const VALIDATOR_ID: &'static str = "V_TRACE_DEPENDENCY_001";
    const SUBJECT_TYPE: &'static str = "TraceDependency";
    const PROPERTY: &'static str = "trace_dependency_validity";

    fn validate(subject: &TraceDependency) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let weight = subject.weight();

        match weight.is_finite() && weight > 0.0 {
            true => ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(TraceDependencyValidityWitness {
                    from: subject.from_index(),
                    to: subject.to_index(),
                    weight_is_valid: true,
                }),
            },
            false => {
                let violation = match weight.is_finite() {
                    true => TraceDependencyValidityViolation::NonPositiveWeight {
                        from: subject.from_index(),
                        to: subject.to_index(),
                    },
                    false => TraceDependencyValidityViolation::NonFiniteWeight {
                        from: subject.from_index(),
                        to: subject.to_index(),
                    },
                };
                ValidationArtifact {
                    validator_id: Self::VALIDATOR_ID,
                    subject_type: Self::SUBJECT_TYPE,
                    property: Self::PROPERTY,
                    decision: ValidationDecision::Invalid,
                    payload: ValidationWitnessOrViolationSet::Violations(vec![violation]),
                }
            },
        }
    }
}

crate::submit_validator!(TraceDependencyValidator, TraceDependency);
