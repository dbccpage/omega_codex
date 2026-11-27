//! The execution record of one context request (ticket EXE-01, plan
//! `https://github.com/dbccpage/anomalon/blob/df5dacccb5290cf636686ef58484dcc72fbd69d1/omega_engine_ppo/plans/event_log.md`; C1, C2, C12, C15, C46, N43, N9).
//!
//! One canonical record per request. It binds by digest the bytes that ran:
//! the received input, the admitted command, the output. Those bytes are kept
//! byte for byte in a host-only replay store; the record never carries them
//! and the scrubber never runs on them. A redacted view is a separate export
//! labelled [`VIEW_LABEL`], and nothing replays from a view.
//!
//! Records what ran. It is not evidence that the answer is right.
//! AuthorityEffect: None.

use crate::jcs::{admit, Limits};
use crate::labeled::Label;
use engine_kernel::receipt_envelope::{
    DigestSet, EnvelopeRefusal, Predicate, ResourceDescriptor, Statement, CANON_DIGEST_NAME, RAW_SHA256,
};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::fmt;

pub const RECORD_SCHEMA: &str = "omega.execution_record.v1";
/// The ENV-01 predicate type of a sealed record (C46).
pub const RECORD_PREDICATE: &str = "omega-execution-record/v1";
/// The label every redacted view carries.
pub const VIEW_LABEL: &str = "VIEW_NOT_REPLAY_INPUT";
/// The retention status of replay material the policy did not keep.
pub const NOT_RETAINED: &str = "REPLAY_MATERIAL_NOT_RETAINED";
/// Refusal for a resume, recovery or historical replay on another binary (DX9).
pub const BINARY_MISMATCH: &str = "BINARY_MISMATCH";

const RECORD_LIMITS: Limits = Limits {
    max_bytes: 4 << 20,
    max_depth: 64,
    max_nodes: 1 << 20,
};

/// A typed refusal from this module.
/// A wall time: whole seconds since 1970-01-01T00:00:00Z, in UTC. The unit
/// is in the type, not the field name: the value serialises as the bare
/// integer, so the wire names `wall_start` and `wall_end` and every record
/// hash already written are unchanged. Zero means the clock read failed or
/// was never set; readers that show a time refuse it rather than print 1970.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct UnixSeconds(pub u64);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordRefusal {
    pub code: &'static str,
    pub detail: String,
}

impl RecordRefusal {
    fn new(code: &'static str, detail: impl Into<String>) -> Self {
        Self {
            code,
            detail: detail.into(),
        }
    }
}

impl fmt::Display for RecordRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.detail)
    }
}

impl std::error::Error for RecordRefusal {}

fn from_envelope(r: EnvelopeRefusal) -> RecordRefusal {
    RecordRefusal::new("RECORD_ENVELOPE", r.to_string())
}

fn sha256_hex(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

/// `sha256:<hex>` of raw bytes.
pub fn sha256_ref(bytes: &[u8]) -> String {
    format!("{RAW_SHA256}:{}", sha256_hex(bytes))
}

/// Canonical `omega.canon.jcs-utf16.v1` bytes of a serializable value.
pub fn canonical_bytes<T: Serialize>(value: &T) -> Result<Vec<u8>, RecordRefusal> {
    let bytes = serde_json::to_vec(value).map_err(|e| RecordRefusal::new("RECORD_ENCODING", e.to_string()))?;
    admit(&bytes, RECORD_LIMITS)
        .map_err(|f| RecordRefusal::new("RECORD_NOT_ADMITTED", format!("{}: {}", f.code, f.detail)))?
        .canonical_bytes()
        .map_err(|e| RecordRefusal::new("RECORD_ENCODING", e))
}

/// Reversibility tier (C27), least to most strict. Omega assigns it in the
/// capability registry (ENV-02); a caller never chooses it (N9).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum Tier {
    ReadOnly,
    Reversible,
    Compensable,
    Irreversible,
}

/// What an intent row copies from a registry entry (N43). The registry
/// (`omega_epistemic_immune_system::capability_registry`) builds it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapabilityRef {
    pub capability_id: String,
    pub capability_digest: String,
    pub tier: Tier,
}

fn is_canon_digest(text: &str) -> bool {
    text.strip_prefix(CANON_DIGEST_NAME)
        .and_then(|rest| rest.strip_prefix(':'))
        .is_some_and(|hex| hex.len() == 64 && hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')))
}

fn is_sha256_ref(text: &str) -> bool {
    text.strip_prefix("sha256:")
        .is_some_and(|hex| hex.len() == 64 && hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')))
}

/// The intent row, appended and fsynced before its effect (C1, N43).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EffectIntent {
    pub effect_id: String,
    pub run_id: String,
    pub step_seq: u64,
    pub effect_type: String,
    pub tier: Tier,
    pub idempotency_key: String,
    pub input_digest: String,
    /// Metadata outside the replay identity.
    pub wall_start: UnixSeconds,
    /// Each argument's label (LBL-01), as its canonical JSON.
    pub arg_labels: Vec<Value>,
    pub capability_id: String,
    pub capability_digest: String,
    pub principal: String,
    pub decision_id: Option<String>,
}

/// What the caller supplies for an intent row; the tier is compared with the
/// registry's and never taken from here alone.
pub struct IntentInput<'a> {
    pub run_id: &'a str,
    pub step_seq: u64,
    pub effect_type: &'a str,
    pub claimed_tier: Tier,
    pub input_digest: &'a str,
    pub wall_start: UnixSeconds,
    pub arg_labels: &'a [Label],
    pub principal: &'a str,
    pub decision_id: Option<&'a str>,
}

/// `H(run_id || step_seq || effect_type)` over the canonical encoding of the
/// three-element array (C2), as `omegaCanonJcsUtf16v1_sha256:<hex>`.
pub fn idempotency_key(run_id: &str, step_seq: u64, effect_type: &str) -> Result<String, RecordRefusal> {
    let bytes = canonical_bytes(&(run_id, step_seq, effect_type))?;
    Ok(format!("{CANON_DIGEST_NAME}:{}", sha256_hex(&bytes)))
}

impl EffectIntent {
    /// Refuses a row with no argument labels, a missing or malformed
    /// capability digest, or a tier that differs from the registry's.
    pub fn new(input: IntentInput<'_>, capability: &CapabilityRef) -> Result<Self, RecordRefusal> {
        if input.run_id.is_empty() || input.effect_type.is_empty() || input.principal.is_empty() {
            return Err(RecordRefusal::new("RECORD_INTENT_FIELD", "run_id, effect_type and principal are required"));
        }
        if input.arg_labels.is_empty() {
            return Err(RecordRefusal::new("RECORD_INTENT_ARG_LABELS", "every intent row carries its argument labels"));
        }
        if capability.capability_id.is_empty() || !is_canon_digest(&capability.capability_digest) {
            return Err(RecordRefusal::new("RECORD_INTENT_CAPABILITY", "capability id and digest are required"));
        }
        if input.claimed_tier != capability.tier {
            return Err(RecordRefusal::new(
                "RECORD_INTENT_TIER",
                format!("caller tier {:?}, registry tier {:?}", input.claimed_tier, capability.tier),
            ));
        }
        if !is_sha256_ref(input.input_digest) {
            return Err(RecordRefusal::new("RECORD_INTENT_FIELD", "input_digest is sha256:<hex>"));
        }
        let mut arg_labels = Vec::with_capacity(input.arg_labels.len());
        for label in input.arg_labels {
            let bytes = label
                .canonical_bytes()
                .map_err(|r| RecordRefusal::new("RECORD_INTENT_ARG_LABELS", r.to_string()))?;
            arg_labels.push(serde_json::from_slice(&bytes).map_err(|e| RecordRefusal::new("RECORD_ENCODING", e.to_string()))?);
        }
        Ok(Self {
            effect_id: format!("{}/{}", input.run_id, input.step_seq),
            run_id: input.run_id.to_owned(),
            step_seq: input.step_seq,
            effect_type: input.effect_type.to_owned(),
            tier: capability.tier,
            idempotency_key: idempotency_key(input.run_id, input.step_seq, input.effect_type)?,
            input_digest: input.input_digest.to_owned(),
            wall_start: input.wall_start,
            arg_labels,
            capability_id: capability.capability_id.clone(),
            capability_digest: capability.capability_digest.clone(),
            principal: input.principal.to_owned(),
            decision_id: input.decision_id.map(str::to_owned),
        })
    }
}

/// The observed row, appended after its effect (C1).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EffectOutcome {
    pub effect_id: String,
    pub status: String,
    pub output_digest: String,
    pub wall_end: UnixSeconds,
}

/// Step rows: intended, attempted and observed. The P4 pilot has no
/// effects, so its list is empty; the shape is fixed anyway.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "row", rename_all = "snake_case", deny_unknown_fields)]
pub enum StepRow {
    Intended(EffectIntent),
    Attempted { effect_id: String },
    Observed(EffectOutcome),
}

/// The binary the request ran on (EXE-03). `UNBOUND` is stated, never left
/// out.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BuildRef {
    pub status: String,
    pub executable_sha256: Option<String>,
    pub attestation_sha256: Option<String>,
    pub manifest_sha256: Option<String>,
    pub reason: Option<String>,
}

impl BuildRef {
    pub fn bound(executable_sha256: String, attestation_sha256: String, manifest_sha256: String) -> Self {
        Self {
            status: "BOUND".into(),
            executable_sha256: Some(executable_sha256),
            attestation_sha256: Some(attestation_sha256),
            manifest_sha256: Some(manifest_sha256),
            reason: None,
        }
    }

    pub fn unbound(executable_sha256: Option<String>, reason: &str) -> Self {
        Self {
            status: "UNBOUND".into(),
            executable_sha256,
            attestation_sha256: None,
            manifest_sha256: None,
            reason: Some(reason.into()),
        }
    }
}

/// Digests of the replay material, and whether the policy kept the bytes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ReplayMaterialRef {
    /// `RETAINED` or [`NOT_RETAINED`].
    pub retention: String,
    pub input_bytes: String,
    pub command_bytes: Option<String>,
    pub output_bytes: String,
}

/// Wall times: recorded data, outside the replay identity.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RecordMetadata {
    pub wall_start: UnixSeconds,
    pub wall_end: UnixSeconds,
}

/// One request's record.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ExecutionRecord {
    pub schema: String,
    pub run_id: String,
    pub operation: Option<String>,
    pub declaration_digest: Option<String>,
    pub operator: Option<String>,
    pub input_sha256: String,
    pub instance_sha256: Option<String>,
    pub build: BuildRef,
    pub accepted_limits: Value,
    pub steps: Vec<StepRow>,
    pub output_sha256: String,
    pub outcome: Value,
    pub replay: ReplayMaterialRef,
    pub metadata: RecordMetadata,
}

impl ExecutionRecord {
    pub fn canonical_bytes(&self) -> Result<Vec<u8>, RecordRefusal> {
        canonical_bytes(self)
    }

    /// The digest two runs of one input share: the record without its run
    /// identity, its metadata and the run id inside its step rows.
    pub fn replay_identity(&self) -> Result<String, RecordRefusal> {
        let mut value = serde_json::to_value(self).map_err(|e| RecordRefusal::new("RECORD_ENCODING", e.to_string()))?;
        if let Value::Object(map) = &mut value {
            map.remove("run_id");
            map.remove("metadata");
        }
        Ok(format!("{CANON_DIGEST_NAME}:{}", sha256_hex(&canonical_bytes(&value)?)))
    }

    /// The record as an ENV-01 Statement: subjects are the input and output
    /// bytes, the predicate is the record.
    pub fn to_statement(&self) -> Result<Statement, RecordRefusal> {
        let raw = |name: &str, digest: &str| -> Result<ResourceDescriptor, RecordRefusal> {
            let hex = digest
                .strip_prefix("sha256:")
                .ok_or_else(|| RecordRefusal::new("RECORD_DIGEST", format!("{name} is not sha256:<hex>")))?;
            Ok(ResourceDescriptor::new(
                name,
                DigestSet::new([(RAW_SHA256.to_owned(), hex.to_owned())]).map_err(from_envelope)?,
            ))
        };
        let subjects = vec![raw("input", &self.input_sha256)?, raw("output", &self.output_sha256)?];
        let predicate = Predicate::from_json_bytes(&self.canonical_bytes()?).map_err(from_envelope)?;
        Statement::new(subjects, RECORD_PREDICATE, predicate).map_err(from_envelope)
    }

    /// Read a record back from a verified Statement.
    pub fn from_statement(statement: &Statement) -> Result<Self, RecordRefusal> {
        if statement.predicate_type() != RECORD_PREDICATE {
            return Err(RecordRefusal::new("RECORD_PREDICATE", statement.predicate_type().to_owned()));
        }
        let bytes = statement.predicate().canonical_bytes().map_err(from_envelope)?;
        let record: Self = serde_json::from_slice(&bytes).map_err(|e| RecordRefusal::new("RECORD_SHAPE", e.to_string()))?;
        if record.schema != RECORD_SCHEMA {
            return Err(RecordRefusal::new("RECORD_SHAPE", "schema"));
        }
        Ok(record)
    }
}

/// How a record is being used. The binary pin (DX9) covers the three modes
/// that execute again on a record's behalf; EVIDENCE executes nothing and
/// CROSS_VERSION compares a candidate binary and changes no record.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReplayMode {
    Resume,
    Recovery,
    Historical,
    Evidence,
    CrossVersion,
}

/// DX9 (accepted): refuse every resume, recovery or historical replay whose
/// binary digest differs from the record's, or where either is unknown.
/// There are no patch records.
pub fn check_binary(record: &ExecutionRecord, mode: ReplayMode, current_executable: Option<&str>) -> Result<(), RecordRefusal> {
    if matches!(mode, ReplayMode::Evidence | ReplayMode::CrossVersion) {
        return Ok(());
    }
    match (record.build.executable_sha256.as_deref(), current_executable) {
        (Some(recorded), Some(current)) if recorded == current => Ok(()),
        (recorded, current) => Err(RecordRefusal::new(
            BINARY_MISMATCH,
            format!("recorded {recorded:?}, current {current:?}; no patch records (DX9)"),
        )),
    }
}

/// A record whose input was not retained is unreplayable in every mode,
/// never "agreement".
pub fn check_retained(record: &ExecutionRecord) -> Result<(), RecordRefusal> {
    if record.replay.retention == NOT_RETAINED {
        return Err(RecordRefusal::new(NOT_RETAINED, record.run_id.clone()));
    }
    Ok(())
}
