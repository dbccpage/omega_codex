//! Immutable Prompt Genome, Protected Spans, and Derived Views.
//!
//! Enforces:
//! - F-GENOME-01: The genome is immutable; the view is derived at a declared revision.
//! - F-GENOME-02: Re-execution creates an occurrence, not a genome.
//! - F-GENOME-03: Derived fields are rederived; mismatch returns DERIVED_FIELD_MISMATCH / PROTECTED_BOUNDARY_UNRESOLVED.
//!
//! AuthorityEffect: None.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::cmp::max;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum CustodyTier {
    Wild,
    Candidate,
    Reviewed,
    Admitted,
    Suspended,
    Revoked,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum RetrievalEligibility {
    Active,
    Dormant,
    Shelved,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum PromptMaturity {
    Unmeasured,
    Maturing,
    Evaluated,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PacketRefV1 {
    pub packet_id: String,
    pub sha256: String,
    pub packet_kind: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ParentLinkV1 {
    pub parent_id: String,
    pub relationship: String,
    pub witness_receipt_digest: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProtectedSpanV1 {
    pub name: String,
    pub start_byte: usize,
    pub end_byte: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ExecutionOccurrenceV1 {
    pub occurrence_id: String,
    pub prompt_id: String,
    pub session_id: String,
    pub input_packet_id: String,
    pub output_packet_id: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PromptGenomeV1 {
    pub prompt_id: String,
    pub source_packet_refs: Vec<PacketRefV1>,
    pub domain_model: serde_json::Value,
    pub parents: Vec<ParentLinkV1>,
    pub generation: u64,
    pub birth_custody: CustodyTier,
    pub protected_spans: Vec<ProtectedSpanV1>,
    pub authority_effect: String,
}

impl PromptGenomeV1 {
    pub fn compute_id(
        source_packet_refs: &[PacketRefV1],
        domain_model: &serde_json::Value,
        parents: &[ParentLinkV1],
        birth_custody: CustodyTier,
        protected_spans: &[ProtectedSpanV1],
    ) -> String {
        let mut hasher = Sha256::new();
        hasher.update(b"omega-prompt-genome-v1:");
        let mut tuple_val = serde_json::json!([
            source_packet_refs,
            domain_model,
            parents,
            birth_custody,
            protected_spans
        ]);
        crate::prompt_family::sort_keys(&mut tuple_val);
        let serialized = serde_json::to_vec(&tuple_val).unwrap_or_default();
        hasher.update(&serialized);
        format!("genome_{}", hex::encode(hasher.finalize()))
    }

    pub fn new(
        source_packet_refs: Vec<PacketRefV1>,
        domain_model: serde_json::Value,
        parents: Vec<ParentLinkV1>,
        generation: u64,
        protected_spans: Vec<ProtectedSpanV1>,
    ) -> Self {
        let birth_custody = CustodyTier::Wild;
        let prompt_id = Self::compute_id(
            &source_packet_refs,
            &domain_model,
            &parents,
            birth_custody,
            &protected_spans,
        );
        Self {
            prompt_id,
            source_packet_refs,
            domain_model,
            parents,
            generation,
            birth_custody,
            protected_spans,
            authority_effect: "None".to_string(),
        }
    }

    pub fn create_verified(
        source_packet_refs: Vec<PacketRefV1>,
        domain_model: serde_json::Value,
        parents: Vec<ParentLinkV1>,
        parent_generations: &[u64],
        declared_generation: u64,
        allowed_boundary_names: &[&str],
        declared_spans: Vec<ProtectedSpanV1>,
    ) -> Result<Self, String> {
        let computed_gen = if parent_generations.is_empty() {
            0
        } else {
            1 + parent_generations.iter().copied().fold(0, max)
        };
        if declared_generation != computed_gen {
            return Err(format!(
                "DERIVED_FIELD_MISMATCH: declared generation {} != recomputed {}",
                declared_generation, computed_gen
            ));
        }

        for span in &declared_spans {
            if !allowed_boundary_names.contains(&span.name.as_str()) {
                return Err(format!(
                    "PROTECTED_BOUNDARY_UNRESOLVED: unknown boundary '{}'",
                    span.name
                ));
            }
        }

        Ok(Self::new(
            source_packet_refs,
            domain_model,
            parents,
            computed_gen,
            declared_spans,
        ))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PromptViewV1 {
    pub prompt_id: String,
    pub current_custody: CustodyTier,
    pub retrieval_eligibility: RetrievalEligibility,
    pub maturity: PromptMaturity,
    pub armed_repertoire: Vec<String>,
    pub ledger_revision: u64,
    pub authority_effect: String,
}

// Origin: omega_engine/crates_rs/omega_prompt_civilization/src/record.rs
// Claim: urn:omega:crates_rs:omega-prompt-civilization:record:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordf12df652 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordf12df652` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorf12df652 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrorf12df652 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorf12df652 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorf12df652 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordf12df652 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorf12df652> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorf12df652::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorf12df652::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorf12df652::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

pub const GENESIS_PREV_SHA256: &str =
    "0000000000000000000000000000000000000000000000000000000000000000";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProjectionCorruptionCode {
    #[serde(rename = "HASH_CHAIN_MISMATCH")]
    HashChainMismatch,
    #[serde(rename = "EVENT_DIGEST_TAMPERED")]
    EventDigestTampered,
    #[serde(rename = "SEQUENCE_GAP")]
    SequenceGap,
    #[serde(rename = "TRUNCATED_JSON_RECORD")]
    TruncatedJsonRecord,
    #[serde(rename = "DUPLICATE_JSON_KEY")]
    DuplicateJsonKey,
    #[serde(rename = "TAIL_TRUNCATED")]
    TailTruncated,
    #[serde(rename = "HEAD_ANCHOR_MISMATCH")]
    HeadAnchorMismatch,
}

/// Head of a verified journal: last sequence number and its event digest.
///
/// A hash chain alone cannot show that final records were deleted. The caller keeps
/// this anchor where the journal writer cannot rewrite it and passes it back later.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct JournalHeadAnchorV1 {
    pub seq: u64,
    pub event_sha256: String,
}

/// Anchor for the last record of an already chain-verified journal; `None` if empty.
pub fn head_anchor_of(records: &[VerifiedEventRecordV1]) -> Option<JournalHeadAnchorV1> {
    records.last().map(|record| JournalHeadAnchorV1 {
        seq: record.seq,
        event_sha256: record.event_sha256.clone(),
    })
}

/// Refuse a chain-verified journal that no longer reaches `anchor`.
///
/// Records appended after the anchor are allowed. Scope: detects deletion or
/// replacement at or before the anchored position only.
pub fn verify_head_anchor(
    records: &[VerifiedEventRecordV1],
    anchor: &JournalHeadAnchorV1,
) -> Option<(ProjectionCorruptionCode, String)> {
    let index = usize::try_from(anchor.seq).ok()?;
    match records.get(index) {
        None => Some((
            ProjectionCorruptionCode::TailTruncated,
            format!(
                "journal has {} records but the anchor expects at least {}",
                records.len(),
                anchor.seq.saturating_add(1)
            ),
        )),
        Some(record) if record.seq != anchor.seq || record.event_sha256 != anchor.event_sha256 => {
            Some((
                ProjectionCorruptionCode::HeadAnchorMismatch,
                format!(
                    "record at seq={} does not match the anchored digest",
                    anchor.seq
                ),
            ))
        }
        Some(_) => None,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VerifiedEventRecordV1 {
    pub seq: u64,
    pub prompt_id: String,
    pub kind: String,
    pub payload: serde_json::Value,
    pub prev_sha256: String,
    pub event_sha256: String,
}

pub fn compute_event_sha256(
    seq: u64,
    prompt_id: &str,
    kind: &str,
    payload: &serde_json::Value,
    prev_sha256: &str,
) -> String {
    let mut sorted_payload = payload.clone();
    crate::prompt_family::sort_keys(&mut sorted_payload);
    let tuple = serde_json::json!([seq, prompt_id, kind, sorted_payload, prev_sha256]);
    let canonical_bytes = serde_json::to_vec(&tuple).unwrap_or_default();
    let mut hasher = Sha256::new();
    hasher.update(&canonical_bytes);
    hex::encode(hasher.finalize())
}

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct ProjectedPromptStateV1 {
    pub prompt_id: String,
    pub pass_count: u64,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerifiedProjectionOutcomeV1 {
    pub is_consistent: bool,
    pub corruption_code: Option<ProjectionCorruptionCode>,
    pub verified_event_count: usize,
    pub corruption_detail: Option<String>,
    pub projections: BTreeMap<String, ProjectedPromptStateV1>,
}

struct UniqueJsonKeys;

impl<'de> serde::de::Deserialize<'de> for UniqueJsonKeys {
    fn deserialize<D: serde::de::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        deserializer.deserialize_any(Self)
    }
}

impl<'de> serde::de::Visitor<'de> for UniqueJsonKeys {
    type Value = Self;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("JSON with unique decoded object keys")
    }

    fn visit_bool<E>(self, _value: bool) -> Result<Self, E> {
        Ok(Self)
    }
    fn visit_i64<E>(self, _value: i64) -> Result<Self, E> {
        Ok(Self)
    }
    fn visit_u64<E>(self, _value: u64) -> Result<Self, E> {
        Ok(Self)
    }
    fn visit_str<E>(self, _value: &str) -> Result<Self, E> {
        Ok(Self)
    }
    fn visit_unit<E>(self) -> Result<Self, E> {
        Ok(Self)
    }

    fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut sequence: A) -> Result<Self, A::Error> {
        while sequence.next_element::<Self>()?.is_some() {}
        Ok(Self)
    }

    fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<Self, A::Error> {
        let mut keys = BTreeSet::new();
        while let Some(key) = map.next_key::<String>()? {
            if !keys.insert(key.clone()) {
                return Err(serde::de::Error::custom(format!(
                    "duplicate JSON key {key:?}"
                )));
            }
            map.next_value::<Self>()?;
        }
        Ok(Self)
    }
}

pub fn verify_event_records(records: &[VerifiedEventRecordV1]) -> VerifiedProjectionOutcomeV1 {
    let mut projections = BTreeMap::new();
    let mut expected_prev = GENESIS_PREV_SHA256.to_string();

    for (idx, record) in records.iter().enumerate() {
        let expected_seq = idx as u64;
        if record.seq != expected_seq {
            return VerifiedProjectionOutcomeV1 {
                is_consistent: false,
                corruption_code: Some(ProjectionCorruptionCode::SequenceGap),
                verified_event_count: idx,
                corruption_detail: Some(format!(
                    "expected seq={}, observed seq={}",
                    expected_seq, record.seq
                )),
                projections: BTreeMap::new(),
            };
        }
        if record.prev_sha256 != expected_prev {
            return VerifiedProjectionOutcomeV1 {
                is_consistent: false,
                corruption_code: Some(ProjectionCorruptionCode::HashChainMismatch),
                verified_event_count: idx,
                corruption_detail: Some(format!(
                    "at seq={}, expected prev_sha256={}, got {}",
                    expected_seq, expected_prev, record.prev_sha256
                )),
                projections: BTreeMap::new(),
            };
        }
        if !record.payload.is_object() {
            return VerifiedProjectionOutcomeV1 {
                is_consistent: false,
                corruption_code: Some(ProjectionCorruptionCode::TruncatedJsonRecord),
                verified_event_count: idx,
                corruption_detail: Some(format!(
                    "payload at seq={} must be a JSON object",
                    expected_seq
                )),
                projections: BTreeMap::new(),
            };
        }
        let recomputed = compute_event_sha256(
            record.seq,
            &record.prompt_id,
            &record.kind,
            &record.payload,
            &record.prev_sha256,
        );
        if recomputed != record.event_sha256 {
            return VerifiedProjectionOutcomeV1 {
                is_consistent: false,
                corruption_code: Some(ProjectionCorruptionCode::EventDigestTampered),
                verified_event_count: idx,
                corruption_detail: Some(format!(
                    "at seq={}, recomputed digest {} != stored {}",
                    expected_seq, recomputed, record.event_sha256
                )),
                projections: BTreeMap::new(),
            };
        }
        expected_prev = record.event_sha256.clone();
        let state = projections
            .entry(record.prompt_id.clone())
            .or_insert_with(|| ProjectedPromptStateV1 {
                prompt_id: record.prompt_id.clone(),
                pass_count: 0,
            });
        if record.kind == "ExecutionPass" {
            state.pass_count += 1;
        }
    }

    VerifiedProjectionOutcomeV1 {
        is_consistent: true,
        corruption_code: None,
        verified_event_count: records.len(),
        corruption_detail: None,
        projections,
    }
}

pub fn verify_event_jsonl_lines(lines: &[&str]) -> VerifiedProjectionOutcomeV1 {
    let mut records = Vec::new();
    for (idx, line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            return VerifiedProjectionOutcomeV1 {
                is_consistent: false,
                corruption_code: Some(ProjectionCorruptionCode::TruncatedJsonRecord),
                verified_event_count: idx,
                corruption_detail: Some(format!("blank or truncated record at line {}", idx)),
                projections: BTreeMap::new(),
            };
        }
        let mut de = serde_json::Deserializer::from_str(trimmed);
        if let Err(e) = UniqueJsonKeys::deserialize(&mut de) {
            let err_str = e.to_string();
            let code = if err_str.contains("duplicate JSON key") {
                ProjectionCorruptionCode::DuplicateJsonKey
            } else {
                ProjectionCorruptionCode::TruncatedJsonRecord
            };
            return VerifiedProjectionOutcomeV1 {
                is_consistent: false,
                corruption_code: Some(code),
                verified_event_count: idx,
                corruption_detail: Some(format!("malformed JSON at line {}: {}", idx, e)),
                projections: BTreeMap::new(),
            };
        }
        let record: VerifiedEventRecordV1 = match serde_json::from_str(trimmed) {
            Ok(r) => r,
            Err(e) => {
                let err_str = e.to_string();
                let code = if err_str.contains("unknown field") {
                    ProjectionCorruptionCode::EventDigestTampered
                } else {
                    ProjectionCorruptionCode::TruncatedJsonRecord
                };
                return VerifiedProjectionOutcomeV1 {
                    is_consistent: false,
                    corruption_code: Some(code),
                    verified_event_count: idx,
                    corruption_detail: Some(format!(
                        "failed to parse record at line {}: {}",
                        idx, e
                    )),
                    projections: BTreeMap::new(),
                };
            }
        };
        records.push(record);
    }
    verify_event_records(&records)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn genome_identity_is_stable_under_nested_key_reordering() {
        fn domain_model(reverse: bool) -> serde_json::Value {
            let mut inner = serde_json::Map::new();
            let pairs = if reverse {
                [("z", 1), ("a", 2)]
            } else {
                [("a", 2), ("z", 1)]
            };
            for (key, value) in pairs {
                inner.insert(key.into(), serde_json::json!(value));
            }
            let mut outer = serde_json::Map::new();
            outer.insert("z".into(), serde_json::json!(0));
            outer.insert(
                "a".into(),
                serde_json::Value::Array(vec![
                    serde_json::Value::Object(inner),
                    serde_json::json!(9),
                ]),
            );
            serde_json::Value::Object(outer)
        }
        let id = |model: &serde_json::Value| {
            PromptGenomeV1::compute_id(&[], model, &[], CustodyTier::Wild, &[])
        };
        let first = domain_model(true);
        let second = domain_model(false);
        assert_eq!(first, second);
        assert_eq!(id(&first), id(&second));
        // SHA-256 of the existing compact, sorted Rust identity envelope:
        // [[],{"a":[{"a":2,"z":1},9],"z":0},[],"Wild",[]]
        assert_eq!(
            id(&first),
            "genome_0a7c69d37eb984e67f2359188154aa50f9ee2470f8a003d5d4abfa3b50ca78d2"
        );
        assert_ne!(
            id(&serde_json::json!([1, 2])),
            id(&serde_json::json!([2, 1]))
        );
    }

    #[test]
    fn test_f_genome_01_different_parents_produce_different_ids() {
        let refs = vec![PacketRefV1 {
            packet_id: "p1".into(),
            sha256: "d1".into(),
            packet_kind: "prompt-artifact".into(),
        }];
        let dm = serde_json::json!({"domain": "math"});
        let p_a = vec![ParentLinkV1 {
            parent_id: "A".into(),
            relationship: "DirectMutation".into(),
            witness_receipt_digest: "w1".into(),
        }];
        let p_b = vec![ParentLinkV1 {
            parent_id: "B".into(),
            relationship: "DirectMutation".into(),
            witness_receipt_digest: "w2".into(),
        }];

        let g1 = PromptGenomeV1::new(refs.clone(), dm.clone(), p_a, 1, vec![]);
        let g2 = PromptGenomeV1::new(refs, dm, p_b, 1, vec![]);
        assert_ne!(g1.prompt_id, g2.prompt_id);
    }

    #[test]
    fn test_f_genome_02_occurrence_does_not_create_genome() {
        let occ1 = ExecutionOccurrenceV1 {
            occurrence_id: "occ-1".into(),
            prompt_id: "genome_xyz".into(),
            session_id: "s1".into(),
            input_packet_id: "in1".into(),
            output_packet_id: "out1".into(),
        };
        let occ2 = ExecutionOccurrenceV1 {
            occurrence_id: "occ-2".into(),
            prompt_id: "genome_xyz".into(),
            session_id: "s1".into(),
            input_packet_id: "in1".into(),
            output_packet_id: "out2".into(),
        };
        assert_eq!(occ1.prompt_id, occ2.prompt_id);
        assert_ne!(occ1.occurrence_id, occ2.occurrence_id);
    }

    #[test]
    fn test_f_genome_03_derived_field_checks() {
        let refs = vec![];
        let dm = serde_json::json!({});
        let parents = vec![];
        let res = PromptGenomeV1::create_verified(
            refs,
            dm,
            parents,
            &[],
            1, // Wrong generation: root must be 0
            &["core"],
            vec![],
        );
        assert!(res.is_err());
        assert!(res.unwrap_err().contains("DERIVED_FIELD_MISMATCH"));

        let res2 = PromptGenomeV1::create_verified(
            vec![],
            serde_json::json!({}),
            vec![],
            &[],
            0,
            &["core"],
            vec![ProtectedSpanV1 {
                name: "unknown-boundary".into(),
                start_byte: 0,
                end_byte: 1,
            }],
        );
        assert!(res2.is_err());
        assert!(res2.unwrap_err().contains("PROTECTED_BOUNDARY_UNRESOLVED"));
    }

    #[test]
    fn test_compute_event_sha256_golden_cross_language_parity() {
        let digest = compute_event_sha256(
            0,
            "p_alpha",
            "ExecutionPass",
            &serde_json::json!({"trial": 1}),
            GENESIS_PREV_SHA256,
        );
        assert_eq!(
            digest,
            "a1dae38fd8103051a8dea7b650b131ece1787b4bf74d10fd0cc6b21174afcce5"
        );
    }

    #[test]
    fn test_verify_event_records_valid_chain() {
        let digest0 = compute_event_sha256(
            0,
            "p1",
            "ExecutionPass",
            &serde_json::json!({"run": 1}),
            GENESIS_PREV_SHA256,
        );
        let digest1 = compute_event_sha256(
            1,
            "p1",
            "ExecutionPass",
            &serde_json::json!({"run": 2}),
            &digest0,
        );
        let records = vec![
            VerifiedEventRecordV1 {
                seq: 0,
                prompt_id: "p1".into(),
                kind: "ExecutionPass".into(),
                payload: serde_json::json!({"run": 1}),
                prev_sha256: GENESIS_PREV_SHA256.into(),
                event_sha256: digest0.clone(),
            },
            VerifiedEventRecordV1 {
                seq: 1,
                prompt_id: "p1".into(),
                kind: "ExecutionPass".into(),
                payload: serde_json::json!({"run": 2}),
                prev_sha256: digest0,
                event_sha256: digest1,
            },
        ];
        let outcome = verify_event_records(&records);
        assert!(outcome.is_consistent);
        assert_eq!(outcome.verified_event_count, 2);
        assert_eq!(outcome.projections.get("p1").unwrap().pass_count, 2);
    }

    #[test]
    fn test_verify_event_records_sequence_gap() {
        let digest0 = compute_event_sha256(
            0,
            "p1",
            "ExecutionPass",
            &serde_json::json!({}),
            GENESIS_PREV_SHA256,
        );
        let records = vec![VerifiedEventRecordV1 {
            seq: 1, // gap: should be 0
            prompt_id: "p1".into(),
            kind: "ExecutionPass".into(),
            payload: serde_json::json!({}),
            prev_sha256: GENESIS_PREV_SHA256.into(),
            event_sha256: digest0,
        }];
        let outcome = verify_event_records(&records);
        assert!(!outcome.is_consistent);
        assert_eq!(
            outcome.corruption_code,
            Some(ProjectionCorruptionCode::SequenceGap)
        );
    }

    #[test]
    fn test_verify_event_records_hash_chain_mismatch() {
        let digest0 = compute_event_sha256(
            0,
            "p1",
            "ExecutionPass",
            &serde_json::json!({}),
            GENESIS_PREV_SHA256,
        );
        let records = vec![VerifiedEventRecordV1 {
            seq: 0,
            prompt_id: "p1".into(),
            kind: "ExecutionPass".into(),
            payload: serde_json::json!({}),
            prev_sha256: "bad_prev_hash".into(),
            event_sha256: digest0,
        }];
        let outcome = verify_event_records(&records);
        assert!(!outcome.is_consistent);
        assert_eq!(
            outcome.corruption_code,
            Some(ProjectionCorruptionCode::HashChainMismatch)
        );
    }

    #[test]
    fn test_verify_event_records_digest_tampered() {
        let records = vec![VerifiedEventRecordV1 {
            seq: 0,
            prompt_id: "p1".into(),
            kind: "ExecutionPass".into(),
            payload: serde_json::json!({}),
            prev_sha256: GENESIS_PREV_SHA256.into(),
            event_sha256: "0000000000000000000000000000000000000000000000000000000000000000".into(),
        }];
        let outcome = verify_event_records(&records);
        assert!(!outcome.is_consistent);
        assert_eq!(
            outcome.corruption_code,
            Some(ProjectionCorruptionCode::EventDigestTampered)
        );
    }

    #[test]
    fn test_verify_event_jsonl_lines_duplicate_key() {
        let line = r#"{"seq":0,"prompt_id":"p1","kind":"ExecutionPass","kind":"DUPLICATE","payload":{},"prev_sha256":"0000000000000000000000000000000000000000000000000000000000000000","event_sha256":"a1dae38fd8103051a8dea7b650b131ece1787b4bf74d10fd0cc6b21174afcce5"}"#;
        let outcome = verify_event_jsonl_lines(&[line]);
        assert!(!outcome.is_consistent);
        assert_eq!(
            outcome.corruption_code,
            Some(ProjectionCorruptionCode::DuplicateJsonKey)
        );
    }
}

#[cfg(test)]
mod l4_boundary_tests_f12df652 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordf12df652::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordf12df652::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordf12df652::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordf12df652::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordf12df652::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(
            BoundaryErrorf12df652::EmptyAdmission.violated_invariant(),
            "admitted_items >= 1"
        );
        assert_eq!(
            BoundaryErrorf12df652::CapacityZero.violated_invariant(),
            "capacity_bound >= 1"
        );
    }
}

#[cfg(test)]
mod head_anchor_tests {
    use super::*;

    fn chain(n: u64) -> Vec<VerifiedEventRecordV1> {
        let mut out: Vec<VerifiedEventRecordV1> = Vec::new();
        for seq in 0..n {
            let prev = out
                .last()
                .map(|r| r.event_sha256.clone())
                .unwrap_or_else(|| GENESIS_PREV_SHA256.to_string());
            let payload = serde_json::json!({ "i": seq });
            let event_sha256 = compute_event_sha256(seq, "p1", "ExecutionPass", &payload, &prev);
            out.push(VerifiedEventRecordV1 {
                seq,
                prompt_id: "p1".to_string(),
                kind: "ExecutionPass".to_string(),
                payload,
                prev_sha256: prev,
                event_sha256,
            });
        }
        out
    }

    #[test]
    fn empty_journal_has_no_anchor() {
        assert_eq!(head_anchor_of(&[]), None);
    }

    #[test]
    fn intact_and_extended_journals_satisfy_the_anchor() {
        let records = chain(4);
        let anchor = head_anchor_of(&records).unwrap();
        assert_eq!(anchor.seq, 3);
        assert!(verify_event_records(&records).is_consistent);
        assert_eq!(verify_head_anchor(&records, &anchor), None);
        assert_eq!(verify_head_anchor(&chain(6), &anchor), None);
    }

    #[test]
    fn deleting_the_final_record_passes_the_chain_but_not_the_anchor() {
        let records = chain(4);
        let anchor = head_anchor_of(&records).unwrap();
        let shorter = &records[..3];
        assert!(verify_event_records(shorter).is_consistent);
        let refusal = verify_head_anchor(shorter, &anchor).unwrap();
        assert_eq!(refusal.0, ProjectionCorruptionCode::TailTruncated);
        let much_shorter = &records[..1];
        assert_eq!(
            verify_head_anchor(much_shorter, &anchor).unwrap().0,
            ProjectionCorruptionCode::TailTruncated
        );
    }

    #[test]
    fn replacing_the_anchored_record_is_refused() {
        let records = chain(4);
        let anchor = head_anchor_of(&records).unwrap();
        let mut swapped = records.clone();
        swapped[3].event_sha256 = "f".repeat(64);
        assert_eq!(
            verify_head_anchor(&swapped, &anchor).unwrap().0,
            ProjectionCorruptionCode::HeadAnchorMismatch
        );
        let early = JournalHeadAnchorV1 {
            seq: 0,
            event_sha256: swapped[0].event_sha256.clone(),
        };
        assert_eq!(verify_head_anchor(&swapped, &early), None);
    }
}
