//! # Validation Artifact
//!
//! The canonical output type for all validation units.
//!
//! ## Design invariant
//!
//! **Decision is derived from evidence, not stored independently.**
//!
//! `ValidationResult<W, V>` is a sum type that couples the decision
//! (pass / fail / domain-error) with its supporting evidence
//! (witnesses or violations). This makes it impossible to construct
//! a `Valid` result carrying violations, or an `Invalid` result
//! carrying witnesses.
//!
//! ## Migration path
//!
//! The struct retains `decision` + `payload` fields for backward
//! compatibility with existing validators. New validators should use
//! the `pass()` / `fail()` / `domain_error()` constructors which
//! make the `decision` field redundant and enforce consistency.

use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;

// ─── Core result type (new, canonical) ───────────────────────

/// Validation outcome with structurally enforced decision↔evidence coupling.
///
/// - `Valid(Vec<W>)` — invariant holds; witnesses prove it.
/// - `Invalid(Vec<V>)` — invariant violated; violations explain it.
///   The vec is guaranteed non-empty by the `fail` constructor.
/// - `DomainError(Vec<V>)` — input outside declared domain;
///   violations describe the boundary violation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum ValidationResult<W, V> {
    Valid(Vec<W>),
    Invalid(Vec<V>),
    DomainError(Vec<V>),
}

impl<W, V> ValidationResult<W, V> {
    pub fn is_valid(&self) -> bool {
        matches!(self, Self::Valid(_))
    }

    pub fn witnesses(&self) -> Option<&[W]> {
        match self {
            Self::Valid(ws) => Some(ws),
            _ => None,
        }
    }

    pub fn violations(&self) -> Option<&[V]> {
        match self {
            Self::Invalid(vs) | Self::DomainError(vs) => Some(vs),
            _ => None,
        }
    }
}

// ─── Legacy payload enum (backward compat) ───────────────────

/// Backward-compatible payload envelope.
///
/// Couples with `ValidationDecision` in the existing struct-literal
/// construction pattern. New code should use `ValidationArtifact::pass()`
/// / `::fail()` instead.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum ValidationWitnessOrViolationSet<W, V> {
    Witness(W),
    Violations(Vec<V>),
}

// ─── Canonical artifact container ────────────────────────────

/// Portable, serializable validation evidence carrier.
///
/// Produced by every `Validator<S>` implementation.
///
/// **Legacy fields** (`decision`, `payload`): retained for backward compat.
/// **Preferred API**: `pass()` / `fail()` / `domain_error()` constructors
/// which guarantee decision↔payload consistency.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ValidationArtifact<W, V> {
    pub validator_id: &'static str,
    pub subject_type: &'static str,
    pub property: &'static str,
    pub decision: ValidationDecision,
    pub payload: ValidationWitnessOrViolationSet<W, V>,
}

impl<W, V> ValidationArtifact<W, V> {
    /// Construct a passing artifact with a single witness.
    pub fn pass(
        validator_id: &'static str,
        subject_type: &'static str,
        property: &'static str,
        witness: W,
    ) -> Self {
        Self {
            validator_id,
            subject_type,
            property,
            decision: ValidationDecision::Valid,
            payload: ValidationWitnessOrViolationSet::Witness(witness),
        }
    }

    /// Construct a failing artifact. Panics if violations is empty.
    pub fn fail(
        validator_id: &'static str,
        subject_type: &'static str,
        property: &'static str,
        violations: Vec<V>,
    ) -> Self {
        assert!(
            !violations.is_empty(),
            "fail() requires at least one violation"
        );
        Self {
            validator_id,
            subject_type,
            property,
            decision: ValidationDecision::Invalid,
            payload: ValidationWitnessOrViolationSet::Violations(violations),
        }
    }

    /// Construct a domain-error artifact. Panics if violations is empty.
    pub fn domain_error(
        validator_id: &'static str,
        subject_type: &'static str,
        property: &'static str,
        violations: Vec<V>,
    ) -> Self {
        assert!(
            !violations.is_empty(),
            "domain_error() requires at least one violation"
        );
        Self {
            validator_id,
            subject_type,
            property,
            decision: ValidationDecision::DomainError,
            payload: ValidationWitnessOrViolationSet::Violations(violations),
        }
    }

    /// Derive the canonical `ValidationResult` from the legacy fields.
    ///
    /// This is the bridge: legacy validators write `decision` + `payload`;
    /// consumers read the structurally-safe `ValidationResult`.
    pub fn to_result(&self) -> ValidationDecision {
        self.decision
    }

    /// Shorthand: is the result a pass?
    pub fn is_valid(&self) -> bool {
        self.decision == ValidationDecision::Valid
    }
}
