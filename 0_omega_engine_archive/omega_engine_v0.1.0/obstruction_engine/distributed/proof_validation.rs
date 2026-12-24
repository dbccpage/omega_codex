//! Deterministic distributed proof-validation coordinator.
//!
//! Models proof-payload validation quorum. Workers validate proof payloads independently,
//! and the coordinator reports whether each task reaches quorum.

use std::collections::BTreeSet;

// Direct internal import instead of re-export to keep responsibilities decoupled.
use crate::obstruction_engine::distributed::identity::WorkerId;
use crate::obstruction_engine::distributed::identity::{validate_worker_ids, WorkerIdError};

// ─── Typed Errors ──────────────────────────────────────────────

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofValidationError {
    EmptyTaskId,
    NoWorkers,
    EmptyWorkerId,
    DuplicateWorkerId(String),
    InvalidApprovalThreshold,
    MalformedHash,
}

impl From<WorkerIdError> for ProofValidationError {
    fn from(err: WorkerIdError) -> Self {
        match err {
            WorkerIdError::Empty => ProofValidationError::EmptyWorkerId,
            WorkerIdError::Duplicate(id) => ProofValidationError::DuplicateWorkerId(id),
            WorkerIdError::NoWorkers => ProofValidationError::NoWorkers,
        }
    }
}

// ─── BLAKE3 Domain Separation ──────────────────────────────────

const PROOF_PAYLOAD_DOMAIN: &[u8] = b"OMEGA_PROOF_PAYLOAD_V1";

/// Domain-separated BLAKE3 hash for proof payloads.
///
/// Keeps proof-payload hashes distinct from replay hashes and state hashes.
pub fn hash_proof_payload(payload: &[u8]) -> Blake3Hex {
    let mut hasher = blake3::Hasher::new();
    hasher.update(PROOF_PAYLOAD_DOMAIN);
    hasher.update(payload);
    Blake3Hex(hasher.finalize().to_hex().to_string())
}

/// Validates that a string looks like a BLAKE3 hex digest (64 hex chars).
fn is_valid_blake3_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit())
}

// ─── Typed Identifiers ─────────────────────────────────────────

#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct TaskId(pub String);

impl TaskId {
    pub fn try_new(value: impl Into<String>) -> Result<Self, ProofValidationError> {
        let value = value.into();
        let trimmed = value.trim();

        if trimmed.is_empty() {
            return Err(ProofValidationError::EmptyTaskId);
        }

        Ok(Self(trimmed.to_string()))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, serde::Serialize, serde::Deserialize)]
pub struct Blake3Hex(pub String);

impl Blake3Hex {
    pub fn try_new(value: impl Into<String>) -> Result<Self, ProofValidationError> {
        let value = value.into();
        if is_valid_blake3_hex(&value) {
            Ok(Self(value))
        } else {
            Err(ProofValidationError::MalformedHash)
        }
    }

    pub fn is_valid(&self) -> bool {
        is_valid_blake3_hex(&self.0)
    }
}

// ─── Proof Validation Types ────────────────────────────────────

/// Typed reason for validation outcome (not a raw String).
#[derive(Debug, Clone, Copy, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub enum ValidationReason {
    PayloadCommitmentMatches,
    PayloadCommitmentMismatch,
    MalformedExpectedHash,
    /// Backend proof verification passed semantically.
    SemanticProofVerified,
    /// Backend proof verification failed semantically (payload was intact).
    SemanticProofRejected,
    /// Payload could not be deserialized into the expected proof envelope.
    DeserializationFailed,
}

impl std::fmt::Display for ValidationReason {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::PayloadCommitmentMatches => write!(f, "payload commitment matches"),
            Self::PayloadCommitmentMismatch => write!(f, "payload commitment mismatch"),
            Self::MalformedExpectedHash => write!(f, "malformed expected hash"),
            Self::SemanticProofVerified => write!(f, "semantic proof verified"),
            Self::SemanticProofRejected => write!(f, "semantic proof rejected"),
            Self::DeserializationFailed => write!(f, "deserialization failed"),
        }
    }
}

/// Validation task sent to proof workers.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct ProofValidationTask {
    pub task_id: TaskId,
    pub payload: Vec<u8>,
    pub expected_blake3: Blake3Hex,
}

impl ProofValidationTask {
    pub fn try_new(task_id: impl Into<String>, payload: Vec<u8>) -> Result<Self, ProofValidationError> {
        let task_id = TaskId::try_new(task_id)?;
        let expected_blake3 = hash_proof_payload(&payload);
        Ok(Self {
            task_id,
            payload,
            expected_blake3,
        })
    }
}

/// Worker-level validation report.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct WorkerValidationReport {
    pub worker_id: WorkerId,
    pub task_id: TaskId,
    pub accepted: bool,
    pub observed_blake3: Blake3Hex,
    pub reason: ValidationReason,
    /// Optional backend-specific verification reason (e.g. "CommitmentMismatch").
    /// Present only when the report comes from a `ProofSystemValidator` adapter.
    /// Serialized as the `ProofVerificationReason` variant name for replay diagnostics.
    #[serde(skip_serializing_if = "Option::is_none", default)]
    pub backend_reason: Option<String>,
}

/// Consensus result for one task.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct TaskValidationConsensus {
    pub task_id: TaskId,
    pub reports: Vec<WorkerValidationReport>,
    pub approvals: usize,
    pub required_approvals: usize,
    pub accepted: bool,
}

// ─── Proof Validator Trait ─────────────────────────────────────

/// Stateless proof validator contract.
pub trait ProofValidator {
    fn validate(&self, worker_id: &WorkerId, task: &ProofValidationTask) -> WorkerValidationReport;
}

/// Basic validator that checks payload commitment integrity.
///
/// This validates that `BLAKE3(DOMAIN || payload) == expected_blake3`.
/// It does NOT validate proof semantics (SNARK/STARK/Z3).
#[derive(Debug, Clone, Copy, Default)]
pub struct Blake3CommitmentValidator;

impl ProofValidator for Blake3CommitmentValidator {
    fn validate(&self, worker_id: &WorkerId, task: &ProofValidationTask) -> WorkerValidationReport {
        // Gate: reject malformed expected hash before computing
        if !task.expected_blake3.is_valid() {
            return WorkerValidationReport {
                worker_id: worker_id.clone(),
                task_id: task.task_id.clone(),
                accepted: false,
                observed_blake3: Blake3Hex(String::new()),
                reason: ValidationReason::MalformedExpectedHash,
                backend_reason: None,
            };
        }

        let observed_blake3 = hash_proof_payload(&task.payload);
        let accepted = observed_blake3 == task.expected_blake3;

        WorkerValidationReport {
            worker_id: worker_id.clone(),
            task_id: task.task_id.clone(),
            accepted,
            observed_blake3,
            reason: if accepted {
                ValidationReason::PayloadCommitmentMatches
            } else {
                ValidationReason::PayloadCommitmentMismatch
            },
            backend_reason: None,
        }
    }
}

// ─── Coordinator ───────────────────────────────────────────────

/// Local deterministic coordinator for distributed proof validation.
#[derive(Debug, Clone, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct DistributedValidationCoordinator {
    pub worker_ids: BTreeSet<WorkerId>,
    pub required_approvals: usize,
}

impl DistributedValidationCoordinator {
    pub fn new(worker_ids_vec: Vec<WorkerId>, required_approvals: usize) -> Result<Self, ProofValidationError> {
        validate_worker_ids(&worker_ids_vec)?;

        let worker_ids: BTreeSet<WorkerId> = worker_ids_vec
            .into_iter()
            .map(|id| WorkerId(id.0.trim().to_string()))
            .collect();

        if required_approvals == 0 || required_approvals > worker_ids.len() {
            return Err(ProofValidationError::InvalidApprovalThreshold);
        }

        Ok(Self {
            worker_ids,
            required_approvals,
        })
    }

    pub fn validate_task<V: ProofValidator>(
        &self,
        validator: &V,
        task: &ProofValidationTask,
    ) -> TaskValidationConsensus {
        let reports = self
            .worker_ids
            .iter()
            .map(|worker_id| validator.validate(worker_id, task))
            .collect::<Vec<_>>();

        // Only count unique approvals from known workers for the correct task
        let mut approving_workers = BTreeSet::new();

        for report in &reports {
            if report.accepted
                && report.task_id == task.task_id
                && self.worker_ids.contains(&report.worker_id)
            {
                approving_workers.insert(report.worker_id.clone());
            }
        }

        let approvals = approving_workers.len();

        TaskValidationConsensus {
            task_id: task.task_id.clone(),
            reports,
            approvals,
            required_approvals: self.required_approvals,
            accepted: approvals >= self.required_approvals,
        }
    }

    pub fn validate_tasks<V: ProofValidator>(
        &self,
        validator: &V,
        tasks: &[ProofValidationTask],
    ) -> Vec<TaskValidationConsensus> {
        tasks
            .iter()
            .map(|task| self.validate_task(validator, task))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn coordinator() -> DistributedValidationCoordinator {
        DistributedValidationCoordinator::new(
            vec![
                WorkerId::new_unchecked("w1"),
                WorkerId::new_unchecked("w2"),
                WorkerId::new_unchecked("w3"),
            ],
            2,
        )
        .unwrap()
    }

    // ─── Proof Validation Tests ──────────────────────────

    #[test]
    fn coordinator_accepts_task_when_hash_reaches_quorum() {
        let task = ProofValidationTask::try_new("task-a", b"proof bytes".to_vec()).unwrap();
        let consensus = coordinator().validate_task(&Blake3CommitmentValidator, &task);

        assert!(consensus.accepted);
        assert_eq!(consensus.approvals, 3);
        assert_eq!(consensus.required_approvals, 2);
    }

    #[test]
    fn coordinator_rejects_task_when_payload_commitment_is_wrong() {
        let mut task = ProofValidationTask::try_new("task-a", b"proof bytes".to_vec()).unwrap();
        task.expected_blake3 = hash_proof_payload(b"different proof");

        let consensus = coordinator().validate_task(&Blake3CommitmentValidator, &task);

        assert!(!consensus.accepted);
        assert_eq!(consensus.approvals, 0);
        assert!(consensus.reports.iter().all(|r| {
            r.reason == ValidationReason::PayloadCommitmentMismatch
        }));
    }

    #[test]
    fn duplicate_worker_ids_are_rejected() {
        let result = DistributedValidationCoordinator::new(
            vec![WorkerId::new_unchecked("w1"), WorkerId::new_unchecked("w1")],
            1,
        );
        assert!(result.is_err());
        assert!(matches!(result.unwrap_err(), ProofValidationError::DuplicateWorkerId(_)));
    }

    #[test]
    fn malformed_expected_hash_is_rejected() {
        let mut task = ProofValidationTask::try_new("task-a", b"proof bytes".to_vec()).unwrap();
        task.expected_blake3 = Blake3Hex("banana".to_string());

        let report = Blake3CommitmentValidator.validate(&WorkerId::new_unchecked("w1"), &task);

        assert!(!report.accepted);
        assert_eq!(report.reason, ValidationReason::MalformedExpectedHash);
    }

    #[test]
    fn valid_blake3_hex_passes() {
        assert!(is_valid_blake3_hex(
            "a1b2c3d4e5f6a1b2c3d4e5f6a1b2c3d4e5f6a1b2c3d4e5f6a1b2c3d4e5f6a1b2"
        ));
        assert!(!is_valid_blake3_hex("too_short"));
        assert!(!is_valid_blake3_hex("banana"));
        assert!(!is_valid_blake3_hex(
            "ZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZ"
        ));
    }

    #[test]
    fn domain_separated_hash_differs_from_raw() {
        let payload = b"test payload";
        let domain_hash = hash_proof_payload(payload);
        let raw_hash = blake3::hash(payload).to_hex().to_string();
        assert_ne!(domain_hash.0, raw_hash, "domain separation must change hash");
    }

    #[test]
    fn duplicate_approvals_do_not_inflate_quorum() {
        let coord = DistributedValidationCoordinator::new(
            vec![WorkerId::new_unchecked("w1"), WorkerId::new_unchecked("w2")],
            2,
        ).unwrap();

        struct DuplicatingValidator;
        impl ProofValidator for DuplicatingValidator {
            fn validate(&self, _worker_id: &WorkerId, task: &ProofValidationTask) -> WorkerValidationReport {
                WorkerValidationReport {
                    worker_id: WorkerId::new_unchecked("w1"), // Always reports as w1
                    task_id: task.task_id.clone(),
                    accepted: true,
                    observed_blake3: task.expected_blake3.clone(),
                    reason: ValidationReason::PayloadCommitmentMatches,
                    backend_reason: None,
                }
            }
        }

        let task = ProofValidationTask::try_new("task-a", b"proof".to_vec()).unwrap();
        let consensus = coord.validate_task(&DuplicatingValidator, &task);

        // Even though both workers produced an accepted report, both claimed to be w1.
        // BTreeSet deduplicates approvals by worker ID, so approvals should be 1.
        assert_eq!(consensus.approvals, 1);
        assert!(!consensus.accepted);
    }

    #[test]
    fn proof_validation_task_rejects_empty_task_id() {
        let result = ProofValidationTask::try_new("   ", b"proof".to_vec());
        assert!(result.is_err());
        assert!(matches!(result.unwrap_err(), ProofValidationError::EmptyTaskId));
    }
}
