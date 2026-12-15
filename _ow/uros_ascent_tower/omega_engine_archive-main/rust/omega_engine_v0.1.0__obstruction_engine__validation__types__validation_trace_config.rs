use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;

use crate::obstruction_engine::contracts::types::contract_trace_config::{
    TraceConfigViolation, TraceConfigWitness,
};
use crate::obstruction_engine::types::trace_config::TraceConfig;

pub struct TraceConfigValidator;
impl Validator<TraceConfig> for TraceConfigValidator {
    type Witness = TraceConfigWitness;
    type Violation = TraceConfigViolation;
    const VALIDATOR_ID: &'static str = "V_TRACE_CONFIG_001";
    const SUBJECT_TYPE: &'static str = "TraceConfig";
    const PROPERTY: &'static str = "trace_config_validity";

    fn validate(config: &TraceConfig) -> ValidationArtifact<Self::Witness, Self::Violation> {
        let mut v = Vec::new();
        if config.target_base_dir().as_os_str().is_empty() {
            v.push(TraceConfigViolation::EmptyBaseDir);
        }
        if !config.trace_enabled() && !config.narrative_enabled() {
            v.push(TraceConfigViolation::NoOutputsEnabled);
        }

        if v.is_empty() {
            ValidationArtifact {
                validator_id: Self::VALIDATOR_ID,
                subject_type: Self::SUBJECT_TYPE,
                property: Self::PROPERTY,
                decision: ValidationDecision::Valid,
                payload: ValidationWitnessOrViolationSet::Witness(TraceConfigWitness),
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
crate::submit_validator!(TraceConfigValidator, TraceConfig);
