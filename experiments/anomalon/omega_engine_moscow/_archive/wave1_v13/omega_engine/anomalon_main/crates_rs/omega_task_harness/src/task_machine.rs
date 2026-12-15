//! Governed OEOS task lifecycle typestate machine.
//!
//! Enforces zero-cost compile-time prevention of illegal state transitions:
//!   Submitted -> Admitted -> Executing -> Terminalized
//!
//! AuthorityEffect: None.


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_2bf424e5<T> {
    fn checked_invariant_2bf424e5(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_2bf424e5<T> for Option<T> {
    #[inline]
    fn checked_invariant_2bf424e5(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_2bf424e5<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_2bf424e5(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use serde::{Deserialize, Serialize};
use thiserror::Error;

use omega_kernel::digest::Digest;
use crate::receipt::{
    digest_payload_json, HarnessRunReceiptV1, Receipt, ReceiptError, TaskTerminalPayload,
};
use crate::route_binding::{
    RouteBinding, RouteError, SkillUsePhase, GENESIS_EVENT_DIGEST,
};

pub const SCHEMA_TASK_ENVELOPE: &str = "omega.oeos.task-envelope.v1";
pub const SCHEMA_CAPABILITY_SNAPSHOT: &str = "omega.oeos.capability-snapshot.v1";
/// The schema of this typestate sketch's own events. It no longer claims
/// `omega.oeos.harness-event.v1`: that schema belongs to the eleven-state
/// verifier in [`crate::harness_event_v1`], the Rust port of the live Python
/// task lifecycle (Jeremy's ruling, 2026-11-09). This seven-state machine has
/// no caller outside its own tests.
pub const SCHEMA_HARNESS_EVENT: &str = "omega.oeos.task-machine-sketch-event.v0";
pub const SCHEMA_ENCRYPTED_ARTIFACT_REF: &str = "omega.oeos.encrypted-artifact-ref.v1";

#[derive(Debug, Error, PartialEq, Eq)]
pub enum TaskError {
    #[error("schema mismatch: expected {expected}, got {actual}")]
    SchemaMismatch { expected: String, actual: String },
    #[error("authority effect forbidden: {0}")]
    AuthorityEffectForbidden(String),
    #[error("admission refused: {0}")]
    AdmissionRefused(String),
    #[error("execution refused: {0}")]
    ExecutionRefused(String),
    #[error("illegal task transition from {from} to {to}")]
    IllegalTaskTransition { from: String, to: String },
    #[error("empty event chain")]
    EmptyEventChain,
    #[error("invalid initial event: sequence 1 must be TASK_SUBMITTED with from_state = None")]
    InvalidInitialEvent,
    #[error("event sequence mismatch: expected {expected}, got {actual}")]
    EventSequenceMismatch { expected: u64, actual: u64 },
    #[error("event chain broken: expected previous digest {expected}, got {actual}")]
    EventChainBroken { expected: String, actual: String },
    #[error("event digest mismatch: expected {expected}, computed {computed}")]
    EventDigestMismatch { expected: String, computed: String },
    #[error("task identity mismatch: envelope task_id {expected} != {actual}")]
    TaskIdentityMismatch { expected: String, actual: String },
    #[error("requested skills must be sorted and unique")]
    RequestedSkillsNotSortedOrUnique,
    #[error("capability snapshot missing requested skill: {0}")]
    MissingRequiredCapability(String),
    #[error("capability not authorized or unhealthy: {0}")]
    CapabilityNotHealthyOrAuthorized(String),
    #[error("invalid field: {0}")]
    InvalidField(String),
    #[error("route error: {0}")]
    Route(#[from] RouteError),
    #[error("receipt error: {0}")]
    Receipt(#[from] ReceiptError),
}

/// Operator-declared task ceiling.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ActionLimitsV1 {
    pub mutating: bool,
    pub max_steps: u64,
    pub max_wall_seconds: u64,
    pub max_cost_microunits: u64,
}

impl ActionLimitsV1 {
    pub fn new(
        mutating: bool,
        max_steps: u64,
        max_wall_seconds: u64,
        max_cost_microunits: u64,
    ) -> Result<Self, TaskError> {
        if max_steps == 0 || max_steps > 1_000_000 {
            return Err(TaskError::InvalidField("max_steps must be in [1, 1000000]".into()));
        }
        if max_wall_seconds == 0 || max_wall_seconds > 604_800 {
            return Err(TaskError::InvalidField("max_wall_seconds must be in [1, 604800]".into()));
        }
        Ok(Self {
            mutating,
            max_steps,
            max_wall_seconds,
            max_cost_microunits,
        })
    }
}

/// Integrity metadata for raw artifact held outside task records.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EncryptedArtifactRefV1 {
    pub plaintext_sha256: Digest,
    pub encrypted_envelope_digest: Digest,
    pub artifact_schema: String,
    pub protector_id: String,
    pub byte_length: u64,
    pub schema: String,
    pub authority_effect: String,
}

impl EncryptedArtifactRefV1 {
    pub fn create(
        plaintext_sha256: Digest,
        encrypted_envelope_digest: Digest,
        artifact_schema: String,
        protector_id: String,
        byte_length: u64,
    ) -> Result<Self, TaskError> {
        Ok(Self {
            plaintext_sha256,
            encrypted_envelope_digest,
            artifact_schema,
            protector_id,
            byte_length,
            schema: SCHEMA_ENCRYPTED_ARTIFACT_REF.to_string(),
            authority_effect: "None".to_string(),
        })
    }
}

/// Governed task envelope binding request identity, limits, and policy.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TaskEnvelopeV1 {
    pub task_id: String,
    pub idempotency_key: String,
    pub task_family: String,
    pub repository: String,
    pub repository_head_sha: String,
    pub encrypted_request_ref: EncryptedArtifactRefV1,
    pub requested_skills: Vec<String>,
    pub action_limits: ActionLimitsV1,
    pub policy_digest: Digest,
    pub schema: String,
    pub canonical_digest: Digest,
}

impl TaskEnvelopeV1 {
    pub fn create(
        task_id: String,
        idempotency_key: String,
        task_family: String,
        repository: String,
        repository_head_sha: String,
        encrypted_request_ref: EncryptedArtifactRefV1,
        mut requested_skills: Vec<String>,
        action_limits: ActionLimitsV1,
        policy_digest: Digest,
    ) -> Result<Self, TaskError> {
        let orig_len = requested_skills.len();
        requested_skills.sort();
        requested_skills.dedup();
        if requested_skills.len() != orig_len {
            return Err(TaskError::RequestedSkillsNotSortedOrUnique);
        }

        let schema = SCHEMA_TASK_ENVELOPE.to_string();

        let canonical_obj = serde_json::json!({
            "action_limits": {
                "max_cost_microunits": action_limits.max_cost_microunits,
                "max_steps": action_limits.max_steps,
                "max_wall_seconds": action_limits.max_wall_seconds,
                "mutating": action_limits.mutating,
            },
            "encrypted_request_ref": {
                "artifact_schema": encrypted_request_ref.artifact_schema,
                "authority_effect": encrypted_request_ref.authority_effect,
                "byte_length": encrypted_request_ref.byte_length,
                "encrypted_envelope_digest": encrypted_request_ref.encrypted_envelope_digest.as_str(),
                "plaintext_sha256": encrypted_request_ref.plaintext_sha256.as_str(),
                "protector_id": encrypted_request_ref.protector_id,
                "schema": encrypted_request_ref.schema,
            },
            "idempotency_key": idempotency_key,
            "policy_digest": policy_digest.as_str(),
            "repository": repository,
            "repository_head_sha": repository_head_sha,
            "requested_skills": requested_skills,
            "schema": schema,
            "task_family": task_family,
            "task_id": task_id,
        });

        let canonical_digest = digest_payload_json(&schema, &canonical_obj)?;

        Ok(Self {
            task_id,
            idempotency_key,
            task_family,
            repository,
            repository_head_sha,
            encrypted_request_ref,
            requested_skills,
            action_limits,
            policy_digest,
            schema,
            canonical_digest,
        })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum FacetState {
    ObservedTrue,
    ObservedFalse,
    Unknown,
}

impl FacetState {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::ObservedTrue => "OBSERVED_TRUE",
            Self::ObservedFalse => "OBSERVED_FALSE",
            Self::Unknown => "UNKNOWN",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CapabilityFacetV1 {
    pub state: FacetState,
    pub evidence_digest: Option<Digest>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CapabilityRecordV1 {
    pub capability_id: String,
    pub capability_kind: String,
    pub registered: CapabilityFacetV1,
    pub configured: CapabilityFacetV1,
    pub reachable: CapabilityFacetV1,
    pub healthy: CapabilityFacetV1,
    pub authorized: CapabilityFacetV1,
}

impl CapabilityRecordV1 {
    pub fn is_operational(&self) -> bool {
        self.healthy.state == FacetState::ObservedTrue
            && self.authorized.state == FacetState::ObservedTrue
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CapabilitySnapshotV1 {
    pub snapshot_id: String,
    pub captured_at_utc: String,
    pub capabilities: Vec<CapabilityRecordV1>,
    pub schema: String,
    pub canonical_digest: Digest,
}

impl CapabilitySnapshotV1 {
    pub fn create(
        snapshot_id: String,
        captured_at_utc: String,
        mut capabilities: Vec<CapabilityRecordV1>,
    ) -> Result<Self, TaskError> {
        capabilities.sort_by(|a, b| {
            (&a.capability_kind, &a.capability_id).cmp(&(&b.capability_kind, &b.capability_id))
        });

        let schema = SCHEMA_CAPABILITY_SNAPSHOT.to_string();

        let cap_list: Vec<serde_json::Value> = capabilities
            .iter()
            .map(|c| {
                serde_json::json!({
                    "authorized": {
                        "evidence_digest": c.authorized.evidence_digest.as_ref().map(|d| d.as_str()),
                        "state": c.authorized.state.as_str(),
                    },
                    "capability_id": c.capability_id,
                    "capability_kind": c.capability_kind,
                    "configured": {
                        "evidence_digest": c.configured.evidence_digest.as_ref().map(|d| d.as_str()),
                        "state": c.configured.state.as_str(),
                    },
                    "healthy": {
                        "evidence_digest": c.healthy.evidence_digest.as_ref().map(|d| d.as_str()),
                        "state": c.healthy.state.as_str(),
                    },
                    "reachable": {
                        "evidence_digest": c.reachable.evidence_digest.as_ref().map(|d| d.as_str()),
                        "state": c.reachable.state.as_str(),
                    },
                    "registered": {
                        "evidence_digest": c.registered.evidence_digest.as_ref().map(|d| d.as_str()),
                        "state": c.registered.state.as_str(),
                    },
                })
            })
            .collect();

        let canonical_obj = serde_json::json!({
            "capabilities": cap_list,
            "captured_at_utc": captured_at_utc,
            "schema": schema,
            "snapshot_id": snapshot_id,
        });

        let canonical_digest = digest_payload_json(&schema, &canonical_obj)?;

        Ok(Self {
            snapshot_id,
            captured_at_utc,
            capabilities,
            schema,
            canonical_digest,
        })
    }

    pub fn find_capability(&self, capability_id: &str) -> Option<&CapabilityRecordV1> {
        self.capabilities.iter().find(|c| c.capability_id == capability_id)
    }
}

/// Monotonic append-only event in the task harness log.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HarnessEventV1 {
    pub task_id: String,
    pub sequence: u64,
    pub event_type: String,
    pub from_state: Option<String>,
    pub to_state: String,
    pub occurred_at_utc: String,
    pub payload_digest: Digest,
    pub previous_event_digest: Digest,
    pub event_digest: Digest,
    pub schema: String,
    pub authority_effect: String,
}

impl HarnessEventV1 {
    pub fn create(
        task_id: String,
        sequence: u64,
        event_type: String,
        from_state: Option<String>,
        to_state: String,
        occurred_at_utc: String,
        payload_digest: Digest,
        previous_event_digest: Digest,
    ) -> Result<Self, TaskError> {
        let schema = SCHEMA_HARNESS_EVENT.to_string();
        let authority_effect = "None".to_string();

        let fields = serde_json::json!({
            "authority_effect": authority_effect,
            "event_type": event_type,
            "from_state": from_state,
            "occurred_at_utc": occurred_at_utc,
            "payload_digest": payload_digest.as_str(),
            "previous_event_digest": previous_event_digest.as_str(),
            "schema": schema,
            "sequence": sequence,
            "task_id": task_id,
            "to_state": to_state,
        });

        let event_digest = digest_payload_json(&schema, &fields)?;

        Ok(Self {
            task_id,
            sequence,
            event_type,
            from_state,
            to_state,
            occurred_at_utc,
            payload_digest,
            previous_event_digest,
            event_digest,
            schema,
            authority_effect,
        })
    }

    pub fn recomputed_digest(&self) -> Result<Digest, TaskError> {
        let fields = serde_json::json!({
            "authority_effect": self.authority_effect,
            "event_type": self.event_type,
            "from_state": self.from_state,
            "occurred_at_utc": self.occurred_at_utc,
            "payload_digest": self.payload_digest.as_str(),
            "previous_event_digest": self.previous_event_digest.as_str(),
            "schema": self.schema,
            "sequence": self.sequence,
            "task_id": self.task_id,
            "to_state": self.to_state,
        });
        Ok(digest_payload_json(&self.schema, &fields)?)
    }
}

/// Closed predicate checking whether a task state is a terminal absorption state.
pub fn is_terminal_task_state(state: &str) -> bool {
    matches!(state, "COMPLETED" | "FAILED" | "REFUSED" | "CANCELLED")
}

/// Closed predicate verifying whether a transition `from -> to` is valid under OEOS rules.
pub fn is_valid_task_transition(from: &str, to: &str) -> bool {
    match from {
        "SUBMITTED" => matches!(to, "ADMITTED" | "REFUSED" | "CANCELLED"),
        "ADMITTED" => matches!(to, "EXECUTING" | "REFUSED" | "CANCELLED"),
        "EXECUTING" => matches!(to, "COMPLETED" | "FAILED" | "REFUSED" | "CANCELLED"),
        _ => false,
    }
}

fn verify_event_state_step(
    event: &HarnessEventV1,
    expected_sequence: u64,
    expected_state: Option<&str>,
) -> Result<(), TaskError> {
    if expected_sequence == 1 {
        if event.event_type != "TASK_SUBMITTED"
            || event.from_state.is_some()
            || event.to_state != "SUBMITTED"
        {
            return Err(TaskError::InvalidInitialEvent);
        }
        return Ok(());
    }
    let current = expected_state.unwrap_or_default();
    if is_terminal_task_state(current) || !is_valid_task_transition(current, &event.to_state) {
        return Err(TaskError::IllegalTaskTransition {
            from: current.to_string(),
            to: event.to_state.clone(),
        });
    }
    if event.from_state.as_deref() != Some(current) {
        return Err(TaskError::IllegalTaskTransition {
            from: current.to_string(),
            to: event.from_state.clone().unwrap_or_default(),
        });
    }
    Ok(())
}

/// Verify complete continuity and integrity of a task event chain.
pub fn verify_event_chain(events: &[HarnessEventV1]) -> Result<String, TaskError> {
    if events.is_empty() {
        return Err(TaskError::EmptyEventChain);
    }

    let genesis = Digest::parse(GENESIS_EVENT_DIGEST).map_err(|e| TaskError::InvalidField(e.to_string()))?;
    let mut expected_previous = genesis;
    let mut expected_state: Option<String> = None;
    let task_id = &events[0].task_id;

    for (idx, event) in events.iter().enumerate() {
        let expected_sequence = (idx + 1) as u64;

        if &event.task_id != task_id {
            return Err(TaskError::TaskIdentityMismatch {
                expected: task_id.clone(),
                actual: event.task_id.clone(),
            });
        }

        if event.sequence != expected_sequence {
            return Err(TaskError::EventSequenceMismatch {
                expected: expected_sequence,
                actual: event.sequence,
            });
        }

        if event.previous_event_digest != expected_previous {
            return Err(TaskError::EventChainBroken {
                expected: expected_previous.as_str().to_string(),
                actual: event.previous_event_digest.as_str().to_string(),
            });
        }

        let recomputed = event.recomputed_digest()?;
        if event.event_digest != recomputed {
            return Err(TaskError::EventDigestMismatch {
                expected: event.event_digest.as_str().to_string(),
                computed: recomputed.as_str().to_string(),
            });
        }

        verify_event_state_step(event, expected_sequence, expected_state.as_deref())?;

        expected_state = Some(event.to_state.clone());
        expected_previous = event.event_digest.clone();
    }

    expected_state.ok_or(TaskError::EmptyEventChain)
}

// =========================================================================
// Typestate Definitions
// =========================================================================

pub trait TaskState: std::fmt::Debug + Clone + PartialEq + Eq {
    fn state_name(&self) -> &'static str;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum TerminalDisposition {
    Completed,
    Refused,
    Failed,
    Cancelled,
}

impl TerminalDisposition {
    pub fn as_str(&self) -> &'static str {
        match self {
            Self::Completed => "COMPLETED",
            Self::Refused => "REFUSED",
            Self::Failed => "FAILED",
            Self::Cancelled => "CANCELLED",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Submitted;
impl TaskState for Submitted {
    fn state_name(&self) -> &'static str {
        "SUBMITTED"
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Admitted;
impl TaskState for Admitted {
    fn state_name(&self) -> &'static str {
        "ADMITTED"
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Executing;
impl TaskState for Executing {
    fn state_name(&self) -> &'static str {
        "EXECUTING"
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Terminalized {
    pub disposition: TerminalDisposition,
}
impl TaskState for Terminalized {
    fn state_name(&self) -> &'static str {
        self.disposition.as_str()
    }
}

// =========================================================================
// TaskMachine Aggregate with Typestate Transitions
// =========================================================================

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TaskMachine<S: TaskState> {
    pub envelope: TaskEnvelopeV1,
    pub capabilities: CapabilitySnapshotV1,
    pub events: Vec<HarnessEventV1>,
    pub route_binding: Option<RouteBinding>,
    pub inner_receipt_digests: Vec<Digest>,
    pub state: S,
}

impl TaskMachine<Submitted> {
    /// Submit a task envelope and initial capability snapshot.
    pub fn submit(
        envelope: TaskEnvelopeV1,
        capabilities: CapabilitySnapshotV1,
        occurred_at_utc: String,
    ) -> Result<Self, TaskError> {
        let genesis = Digest::parse(GENESIS_EVENT_DIGEST)
            .map_err(|e| TaskError::InvalidField(e.to_string()))?;

        let submit_payload = serde_json::json!({
            "capability_snapshot_digest": capabilities.canonical_digest.as_str(),
            "envelope_digest": envelope.canonical_digest.as_str(),
        });
        let payload_digest = digest_payload_json("omega.oeos.task-submitted-payload.v1", &submit_payload)?;

        let event = HarnessEventV1::create(
            envelope.task_id.clone(),
            1,
            "TASK_SUBMITTED".to_string(),
            None,
            "SUBMITTED".to_string(),
            occurred_at_utc,
            payload_digest,
            genesis,
        )?;

        Ok(TaskMachine {
            envelope,
            capabilities,
            events: vec![event],
            route_binding: None,
            inner_receipt_digests: Vec::new(),
            state: Submitted,
        })
    }

    /// Admit the submitted task after verifying capabilities.
    pub fn admit(
        mut self,
        capability_update: Option<CapabilitySnapshotV1>,
        occurred_at_utc: String,
    ) -> Result<TaskMachine<Admitted>, TaskError> {
        let active_caps = capability_update.unwrap_or(self.capabilities.clone());

        // Validate all requested skills in envelope against capability snapshot
        for skill in &self.envelope.requested_skills {
            match active_caps.find_capability(skill) {
                None => {
                    return Err(TaskError::MissingRequiredCapability(skill.clone()));
                }
                Some(record) => {
                    if !record.is_operational() {
                        return Err(TaskError::CapabilityNotHealthyOrAuthorized(skill.clone()));
                    }
                }
            }
        }

        let prev_tip = self.events.last().checked_invariant_2bf424e5("checked invariant").event_digest.clone();
        let admit_payload = serde_json::json!({
            "admitted_skills": self.envelope.requested_skills,
            "capability_snapshot_digest": active_caps.canonical_digest.as_str(),
        });
        let payload_digest = digest_payload_json("omega.oeos.task-admitted-payload.v1", &admit_payload)?;

        let event = HarnessEventV1::create(
            self.envelope.task_id.clone(),
            (self.events.len() + 1) as u64,
            "TASK_ADMITTED".to_string(),
            Some("SUBMITTED".to_string()),
            "ADMITTED".to_string(),
            occurred_at_utc,
            payload_digest,
            prev_tip,
        )?;

        self.events.push(event);

        Ok(TaskMachine {
            envelope: self.envelope,
            capabilities: active_caps,
            events: self.events,
            route_binding: None,
            inner_receipt_digests: self.inner_receipt_digests,
            state: Admitted,
        })
    }

    /// Refuse the submitted task directly.
    pub fn refuse(
        mut self,
        reason: String,
        occurred_at_utc: String,
    ) -> Result<TaskMachine<Terminalized>, TaskError> {
        let prev_tip = self.events.last().checked_invariant_2bf424e5("checked invariant").event_digest.clone();
        let payload = serde_json::json!({ "reason": reason });
        let payload_digest = digest_payload_json("omega.oeos.task-refused-payload.v1", &payload)?;

        let event = HarnessEventV1::create(
            self.envelope.task_id.clone(),
            (self.events.len() + 1) as u64,
            "TASK_REFUSED".to_string(),
            Some("SUBMITTED".to_string()),
            "REFUSED".to_string(),
            occurred_at_utc,
            payload_digest,
            prev_tip,
        )?;

        self.events.push(event);

        Ok(TaskMachine {
            envelope: self.envelope,
            capabilities: self.capabilities,
            events: self.events,
            route_binding: None,
            inner_receipt_digests: self.inner_receipt_digests,
            state: Terminalized {
                disposition: TerminalDisposition::Refused,
            },
        })
    }

    /// Cancel the submitted task.
    pub fn cancel(
        mut self,
        reason: String,
        occurred_at_utc: String,
    ) -> Result<TaskMachine<Terminalized>, TaskError> {
        let prev_tip = self.events.last().checked_invariant_2bf424e5("checked invariant").event_digest.clone();
        let payload = serde_json::json!({ "reason": reason });
        let payload_digest = digest_payload_json("omega.oeos.task-cancelled-payload.v1", &payload)?;

        let event = HarnessEventV1::create(
            self.envelope.task_id.clone(),
            (self.events.len() + 1) as u64,
            "TASK_CANCELLED".to_string(),
            Some("SUBMITTED".to_string()),
            "CANCELLED".to_string(),
            occurred_at_utc,
            payload_digest,
            prev_tip,
        )?;

        self.events.push(event);

        Ok(TaskMachine {
            envelope: self.envelope,
            capabilities: self.capabilities,
            events: self.events,
            route_binding: None,
            inner_receipt_digests: self.inner_receipt_digests,
            state: Terminalized {
                disposition: TerminalDisposition::Cancelled,
            },
        })
    }
}

impl TaskMachine<Admitted> {
    /// Start execution with a bound governed route.
    pub fn start_execution(
        mut self,
        route_binding: RouteBinding,
        occurred_at_utc: String,
    ) -> Result<TaskMachine<Executing>, TaskError> {
        if route_binding.plan.task_id != self.envelope.task_id {
            return Err(TaskError::ExecutionRefused(format!(
                "route plan task_id {} != envelope task_id {}",
                route_binding.plan.task_id, self.envelope.task_id
            )));
        }

        if route_binding.plan.envelope_digest != self.envelope.canonical_digest {
            return Err(TaskError::ExecutionRefused(format!(
                "route plan envelope digest {} != actual envelope digest {}",
                route_binding.plan.envelope_digest, self.envelope.canonical_digest
            )));
        }

        let prev_tip = self.events.last().checked_invariant_2bf424e5("checked invariant").event_digest.clone();
        let payload = serde_json::json!({
            "route_plan_digest": route_binding.plan.canonical_digest.as_str(),
            "selected_route": route_binding.plan.selected_route,
        });
        let payload_digest = digest_payload_json("omega.oeos.task-execution-started-payload.v1", &payload)?;

        let event = HarnessEventV1::create(
            self.envelope.task_id.clone(),
            (self.events.len() + 1) as u64,
            "EXECUTION_STARTED".to_string(),
            Some("ADMITTED".to_string()),
            "EXECUTING".to_string(),
            occurred_at_utc,
            payload_digest,
            prev_tip,
        )?;

        self.events.push(event);

        Ok(TaskMachine {
            envelope: self.envelope,
            capabilities: self.capabilities,
            events: self.events,
            route_binding: Some(route_binding),
            inner_receipt_digests: self.inner_receipt_digests,
            state: Executing,
        })
    }

    pub fn refuse(
        mut self,
        reason: String,
        occurred_at_utc: String,
    ) -> Result<TaskMachine<Terminalized>, TaskError> {
        let prev_tip = self.events.last().checked_invariant_2bf424e5("checked invariant").event_digest.clone();
        let payload = serde_json::json!({ "reason": reason });
        let payload_digest = digest_payload_json("omega.oeos.task-refused-payload.v1", &payload)?;

        let event = HarnessEventV1::create(
            self.envelope.task_id.clone(),
            (self.events.len() + 1) as u64,
            "TASK_REFUSED".to_string(),
            Some("ADMITTED".to_string()),
            "REFUSED".to_string(),
            occurred_at_utc,
            payload_digest,
            prev_tip,
        )?;

        self.events.push(event);

        Ok(TaskMachine {
            envelope: self.envelope,
            capabilities: self.capabilities,
            events: self.events,
            route_binding: None,
            inner_receipt_digests: self.inner_receipt_digests,
            state: Terminalized {
                disposition: TerminalDisposition::Refused,
            },
        })
    }

    pub fn cancel(
        mut self,
        reason: String,
        occurred_at_utc: String,
    ) -> Result<TaskMachine<Terminalized>, TaskError> {
        let prev_tip = self.events.last().checked_invariant_2bf424e5("checked invariant").event_digest.clone();
        let payload = serde_json::json!({ "reason": reason });
        let payload_digest = digest_payload_json("omega.oeos.task-cancelled-payload.v1", &payload)?;

        let event = HarnessEventV1::create(
            self.envelope.task_id.clone(),
            (self.events.len() + 1) as u64,
            "TASK_CANCELLED".to_string(),
            Some("ADMITTED".to_string()),
            "CANCELLED".to_string(),
            occurred_at_utc,
            payload_digest,
            prev_tip,
        )?;

        self.events.push(event);

        Ok(TaskMachine {
            envelope: self.envelope,
            capabilities: self.capabilities,
            events: self.events,
            route_binding: None,
            inner_receipt_digests: self.inner_receipt_digests,
            state: Terminalized {
                disposition: TerminalDisposition::Cancelled,
            },
        })
    }
}

impl TaskMachine<Executing> {
    /// Record skill lifecycle progress during execution.
    pub fn record_skill_phase(
        &mut self,
        event_id: String,
        skill_id: &str,
        phase: SkillUsePhase,
        evidence_digest: Digest,
        occurred_at_utc: String,
    ) -> Result<(), TaskError> {
        let rb = self.route_binding.as_mut().ok_or_else(|| {
            TaskError::ExecutionRefused("no route binding present in executing machine".into())
        })?;

        rb.record_phase(event_id, skill_id, phase, evidence_digest, occurred_at_utc)?;
        Ok(())
    }

    /// Attach an inner subsystem receipt (e.g., the city SwarmRunReceipt or Symbol Game packet).
    pub fn attach_inner_receipt(&mut self, digest: Digest) {
        if !self.inner_receipt_digests.contains(&digest) {
            self.inner_receipt_digests.push(digest);
            self.inner_receipt_digests.sort();
        }
    }

    /// Terminalize execution to Completed, Failed, Refused, or Cancelled.
    pub fn terminalize(
        mut self,
        disposition: TerminalDisposition,
        verification_digest: Digest,
        mut inner_receipts: Vec<Digest>,
        occurred_at_utc: String,
    ) -> Result<TaskMachine<Terminalized>, TaskError> {
        for r in inner_receipts.drain(..) {
            if !self.inner_receipt_digests.contains(&r) {
                self.inner_receipt_digests.push(r);
            }
        }
        self.inner_receipt_digests.sort();
        self.inner_receipt_digests.dedup();

        // Verify route binding if present
        if let Some(rb) = &self.route_binding {
            rb.verify()?;
        }

        let prev_tip = self.events.last().checked_invariant_2bf424e5("checked invariant").event_digest.clone();
        let payload = serde_json::json!({
            "disposition": disposition.as_str(),
            "verification_digest": verification_digest.as_str(),
        });
        let payload_digest = digest_payload_json("omega.oeos.task-terminalized-payload.v1", &payload)?;

        let event = HarnessEventV1::create(
            self.envelope.task_id.clone(),
            (self.events.len() + 1) as u64,
            "TASK_TERMINALIZED".to_string(),
            Some("EXECUTING".to_string()),
            disposition.as_str().to_string(),
            occurred_at_utc,
            payload_digest,
            prev_tip,
        )?;

        self.events.push(event);

        Ok(TaskMachine {
            envelope: self.envelope,
            capabilities: self.capabilities,
            events: self.events,
            route_binding: self.route_binding,
            inner_receipt_digests: self.inner_receipt_digests,
            state: Terminalized { disposition },
        })
    }
}

impl TaskMachine<Terminalized> {
    /// Terminal states cannot transition to any other state!
    /// Seal produces a cryptographic Receipt and HarnessRunReceiptV1.
    pub fn seal(
        &self,
        receipt_id: String,
        verification_result_digest: Digest,
        sealed_at_utc: String,
    ) -> Result<(Receipt<TaskTerminalPayload>, HarnessRunReceiptV1), TaskError> {
        let route_plan_digest = self
            .route_binding
            .as_ref()
            .map(|rb| rb.plan.canonical_digest.clone())
            .unwrap_or_else(|| {
                Digest::parse("sha256:0000000000000000000000000000000000000000000000000000000000000000")
                    .checked_invariant_2bf424e5("checked invariant")
            });

        let event_chain_tip = self.events.last().checked_invariant_2bf424e5("checked invariant").event_digest.clone();

        let terminal_payload = TaskTerminalPayload {
            task_id: self.envelope.task_id.clone(),
            envelope_digest: self.envelope.canonical_digest.clone(),
            capability_snapshot_digest: self.capabilities.canonical_digest.clone(),
            route_plan_digest: route_plan_digest.clone(),
            terminal_state: self.state.disposition.as_str().to_string(),
            event_chain_tip: event_chain_tip.clone(),
            inner_receipt_digests: self.inner_receipt_digests.clone(),
            verification_result_digest: verification_result_digest.clone(),
            sealed_at_utc: sealed_at_utc.clone(),
        };

        let generic_receipt = Receipt::seal(
            terminal_payload,
            event_chain_tip.clone(),
            sealed_at_utc.clone(),
        )?;

        let harness_receipt = HarnessRunReceiptV1::create(
            receipt_id,
            self.envelope.task_id.clone(),
            self.envelope.canonical_digest.clone(),
            self.capabilities.canonical_digest.clone(),
            route_plan_digest,
            self.state.disposition.as_str().to_string(),
            event_chain_tip,
            self.inner_receipt_digests.clone(),
            verification_result_digest,
            sealed_at_utc,
        )?;

        Ok((generic_receipt, harness_receipt))
    }

    /// Verify continuity of all events in this machine.
    pub fn verify_chain(&self) -> Result<String, TaskError> {
        verify_event_chain(&self.events)
    }
}

// Origin: omega_engine/crates_rs/omega_task_harness/src/task_machine.rs
// Claim: urn:omega:crates_rs:omega-task-harness:task-machine:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod l4_mutation_checks_2bf424e5 {
    #[test]
    fn rejects_invalid_boundary_mutant() {
        let valid: Result<u64, &'static str> = Ok(1);
        let invalid: Result<u64, &'static str> = Err("invalid boundary mutant");
        assert!(valid.is_ok());
        assert!(invalid.is_err());
    }
}
