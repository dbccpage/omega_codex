//! Guard application through workflow-owned ports; no immune domain import.
use crate::{
    immune_ports::{
        DetectorIdentity, DetectorMatch, HostDangerObservation, ImmuneScreenPort, SensorReading,
    },
    planar::{substitute, OperadOperation},
    policy::DangerSignalPolicy,
    workflow::{python_text, WorkflowReport},
    Refusal,
};
use serde_json::Value;

pub struct DangerScreenRequest<'a> {
    pub detector: &'a DetectorIdentity,
    pub matches: &'a [DetectorMatch],
    pub danger: Option<&'a HostDangerObservation>,
}

pub fn immune_guarded_substitute(
    theta: &OperadOperation,
    index: &Value,
    phi: &OperadOperation,
    immune: &mut dyn ImmuneScreenPort,
    evidence: DangerScreenRequest<'_>,
) -> Result<OperadOperation, Refusal> {
    let verdict = immune.danger_verdict(evidence.matches, evidence.danger, evidence.detector)?;
    if *verdict.blocks() {
        return Err(Refusal::new(
            "DANGER_GATE_SUPPRESSION",
            format!(
                "Substitution of {} into {} slot {} suppressed: {}",
                phi.name(),
                theta.name(),
                python_text(index),
                verdict.rationale()
            ),
        ));
    }
    substitute(theta, index, phi)
}

pub fn allosteric_consensus_substitute(
    theta: &OperadOperation,
    index: &Value,
    phi: &OperadOperation,
    readings: &[SensorReading],
    immune: &mut dyn ImmuneScreenPort,
) -> Result<OperadOperation, Refusal> {
    let verdict = immune.quorum_verdict(readings)?;
    if *verdict.blocks() {
        return Err(Refusal::new(
            "ALLOSTERIC_QUORUM_NOT_MET",
            format!(
                "Substitution of {} into {} slot {} refused: {}",
                phi.name(),
                theta.name(),
                python_text(index),
                verdict.rationale()
            ),
        ));
    }
    substitute(theta, index, phi)
}

pub fn validate_workflow_immune_guard(
    report: &WorkflowReport,
    policy: &DangerSignalPolicy,
    immune: &mut dyn ImmuneScreenPort,
    evidence: DangerScreenRequest<'_>,
) -> Result<WorkflowReport, Refusal> {
    if !policy.enforce_danger_gate() {
        return Ok(report.clone());
    }
    match immune.danger_verdict(evidence.matches, evidence.danger, evidence.detector) {
        Ok(verdict) if !*verdict.blocks() => Ok(report.clone()),
        Ok(verdict) => Ok(report.with_guard_finding(
            "DANGER_GATE_SUPPRESSION".into(),
            verdict.rationale().clone(),
        )),
        Err(error) => {
            let prefix = format!("{}: ", error.code);
            let detail = error
                .message
                .strip_prefix(&prefix)
                .unwrap_or(&error.message)
                .to_owned();
            Ok(report.with_guard_finding(error.code, detail))
        }
    }
}

// Origin: code/rust/src/protocol/operads/src/immune_guards.rs
// Claim: urn:omega:crates_rs:omega-operads:immune-guards:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
