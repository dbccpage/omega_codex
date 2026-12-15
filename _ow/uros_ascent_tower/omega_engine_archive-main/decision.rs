use serde::{Deserialize, Serialize};

/// Deprecated: decision is now structurally encoded in `ValidationResult`.
///
/// This enum is retained only for backward compatibility with existing
/// validators that construct `ValidationArtifact` using the legacy
/// `decision` + `payload` struct literal pattern.
///
/// New validators should use `ValidationArtifact::pass()` / `::fail()` /
/// `::domain_error()` which make `ValidationDecision` unnecessary.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ValidationDecision {
    Valid,
    Invalid,
    DomainError,
}
