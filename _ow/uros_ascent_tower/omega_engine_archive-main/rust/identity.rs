//! Shared distributed identity types.
//!
//! Contains `WorkerId` and worker-set validation logic used by both
//! proof-validation and candidate-evaluation coordinators.

use std::collections::BTreeSet;

// ─── Worker Identity ───────────────────────────────────────────

/// Typed worker identity for distributed coordination.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, serde::Serialize, serde::Deserialize)]
pub struct WorkerId(pub String);

/// Errors during worker ID validation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WorkerIdError {
    Empty,
    Duplicate(String),
    NoWorkers,
}

impl std::fmt::Display for WorkerIdError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Empty => write!(f, "worker ID must be nonempty"),
            Self::Duplicate(id) => write!(f, "duplicate worker ID: {id}"),
            Self::NoWorkers => write!(f, "at least one worker is required"),
        }
    }
}

impl std::error::Error for WorkerIdError {}

impl WorkerId {
    /// Constructs a `WorkerId`, canonicalizing whitespace and rejecting empty values.
    pub fn try_new(value: impl Into<String>) -> Result<Self, WorkerIdError> {
        let value = value.into();
        let trimmed = value.trim();

        if trimmed.is_empty() {
            return Err(WorkerIdError::Empty);
        }

        Ok(Self(trimmed.to_string()))
    }

    /// Creates a `WorkerId` without canonicalizing or validating. Intended for tests.
    pub fn new_unchecked(value: impl Into<String>) -> Self {
        Self(value.into())
    }
}

// ─── Worker Set Validation ─────────────────────────────────────

/// Validates a slice of worker IDs: nonempty set, no blanks, no duplicates.
///
/// Shared by `distributed::candidate_evaluation`,
/// `distributed::proof_validation`, and future distributed coordinators
/// to prevent logic drift.
pub fn validate_worker_ids(worker_ids: &[WorkerId]) -> Result<(), WorkerIdError> {
    if worker_ids.is_empty() {
        return Err(WorkerIdError::NoWorkers);
    }

    let mut seen = BTreeSet::new();

    for id in worker_ids {
        let trimmed = id.0.trim();

        if trimmed.is_empty() {
            return Err(WorkerIdError::Empty);
        }

        if !seen.insert(trimmed.to_string()) {
            return Err(WorkerIdError::Duplicate(trimmed.to_string()));
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn try_new_canonicalizes_whitespace() {
        let id = WorkerId::try_new("  w1  ").unwrap();
        assert_eq!(id, WorkerId("w1".to_string()));
    }

    #[test]
    fn validate_rejects_trim_equivalent_duplicates() {
        let ids = vec![WorkerId::new_unchecked("w1"), WorkerId::new_unchecked(" w1 ")];
        assert!(matches!(validate_worker_ids(&ids), Err(WorkerIdError::Duplicate(_))));
    }

    #[test]
    fn try_new_accepts_valid_id() {
        assert!(WorkerId::try_new("w1").is_ok());
    }

    #[test]
    fn try_new_rejects_empty_id() {
        assert!(WorkerId::try_new("").is_err());
        assert!(WorkerId::try_new("   ").is_err());
    }

    #[test]
    fn validate_rejects_empty_set() {
        assert!(validate_worker_ids(&[]).is_err());
    }

    #[test]
    fn validate_rejects_blank_id() {
        assert!(validate_worker_ids(&[WorkerId::new_unchecked("  ")]).is_err());
    }

    #[test]
    fn validate_rejects_duplicates() {
        let ids = vec![WorkerId::new_unchecked("w1"), WorkerId::new_unchecked("w1")];
        let err = validate_worker_ids(&ids).unwrap_err();
        assert!(matches!(err, WorkerIdError::Duplicate(_)));
    }

    #[test]
    fn validate_accepts_valid_set() {
        let ids = vec![WorkerId::new_unchecked("w1"), WorkerId::new_unchecked("w2")];
        assert!(validate_worker_ids(&ids).is_ok());
    }
}
