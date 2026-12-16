// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_trace_artifact_id.rs bytes=2197 sha256=0085bd0f05d57870be1c1d5766f3085c9990b1a78e7de05e960c2a9a36647471
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;

use crate::obstruction_engine::contracts::types::contract_trace_artifact_id::{
    TraceArtifactIdViolation, TraceArtifactIdWitness,
};
use crate::obstruction_engine::types::trace_artifact_id::TraceArtifactId;

pub struct TraceArtifactIdValidator;
impl Validator<TraceArtifactId> for TraceArtifactIdValidator {
    type Witness = TraceArtifactIdWitness;
    type Violation = TraceArtifactIdViolation;
    const VALIDATOR_ID: &'static str = "V_TRACE_ARTIFACT_ID_001";
    const SUBJECT_TYPE: &'static str = "TraceArtifactId";
    const PROPERTY: &'static str = "trace_artifact_id_validity";

    fn validate(id: &TraceArtifactId) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut v = Vec::new();
        if id.test_name().is_empty() {
            v.push(TraceArtifactIdViolation::EmptyTestName);
        }
        if id.run_id_short().is_empty() {
            v.push(TraceArtifactIdViolation::EmptyRunId);
        }
        if id.verdict() != "satisfied" && id.verdict() != "failed" {
            v.push(TraceArtifactIdViolation::InvalidVerdict);
        }

        if v.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(TraceArtifactIdWitness),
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
crate::submit_validator!(TraceArtifactIdValidator, TraceArtifactId);
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__types__validation_trace_artifact_id.rs
// --- begin source: omega_engine_v0.0.1__validation__types__validation_trace_artifact_id.rs bytes=2088 sha256=3aa6098a7b001bcb84d63aeb331fa10036db72cad27fbc789c6101a080e465c7
use crate::contracts::validation::artifact::{ValidationArtifact, ValidationWitnessOrViolationSet};
use crate::contracts::validation::decision::ValidationDecision;
use crate::contracts::validation::validator::Validator;

use crate::contracts::types::contract_trace_artifact_id::{
    TraceArtifactIdViolation, TraceArtifactIdWitness,
};
use crate::types::trace_artifact_id::TraceArtifactId;

pub struct TraceArtifactIdValidator;
impl Validator<TraceArtifactId> for TraceArtifactIdValidator {
    type Witness = TraceArtifactIdWitness;
    type Violation = TraceArtifactIdViolation;
    const VALIDATOR_ID: &'static str = "V_TRACE_ARTIFACT_ID_001";
    const SUBJECT_TYPE: &'static str = "TraceArtifactId";
    const PROPERTY: &'static str = "trace_artifact_id_validity";

    fn validate(id: &TraceArtifactId) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut v = Vec::new();
        if id.test_name().is_empty() {
            v.push(TraceArtifactIdViolation::EmptyTestName);
        }
        if id.run_id_short().is_empty() {
            v.push(TraceArtifactIdViolation::EmptyRunId);
        }
        if id.verdict() != "satisfied" && id.verdict() != "failed" {
            v.push(TraceArtifactIdViolation::InvalidVerdict);
        }

        if v.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(TraceArtifactIdWitness),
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
crate::submit_validator!(TraceArtifactIdValidator, TraceArtifactId);
// --- end source: omega_engine_v0.0.1__validation__types__validation_trace_artifact_id.rs
