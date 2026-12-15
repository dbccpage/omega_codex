//! # Validation Testkit
//!
//! Assertion helpers for validating `ValidationArtifact` consistency
//! and validator contract compliance during tests.
//!
//! ## Functions
//!
//! * `assert_validation_artifact_contract` — checks artifact structural consistency
//! * `assert_validator_metadata` — checks validator metadata is non-empty
//! * `assert_validator_artifact_coherent` — runs metadata + artifact consistency + metadata↔artifact match
//! * `assert_validator_returns_valid` — asserts validator returns Valid for given subject
//! * `assert_validator_returns_failure` — asserts validator returns Invalid or DomainError

use std::fmt::Debug;

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::artifact::{
    ValidationArtifact, ValidationWitnessOrViolationSet,
};
use crate::obstruction_engine::contracts::validation::decision::ValidationDecision;
use crate::obstruction_engine::contracts::validation::validator::Validator;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

// ─── Internal helper: check violations ───────────────────────

fn assert_violations_valid<V: ValidationViolation + Debug>(vs: &[V], context: &str) {
    assert!(
        !vs.is_empty(),
        "{} decision must emit at least one violation",
        context
    );
    vs.iter().for_each(|v| {
        assert!(
            !v.code().is_empty(),
            "each violation must provide a non-empty code"
        );
    });
}

// ─── Artifact structural consistency ─────────────────────────

/// Asserts that a `ValidationArtifact` is internally consistent:
///
/// - metadata fields are non-empty
/// - decision↔payload alignment (Valid must carry Witness, Invalid/DomainError must carry Violations)
/// - witness property matches artifact property
/// - violations are non-empty and carry non-empty codes
pub fn assert_validation_artifact_contract<W, V>(artifact: &ValidationArtifact<W, V>)
where
    W: ValidationWitness + Debug,
    V: ValidationViolation + Debug,
{
    assert!(
        !artifact.validator_id.is_empty(),
        "validator_id must be non-empty"
    );
    assert!(
        !artifact.subject_type.is_empty(),
        "subject_type must be non-empty"
    );
    assert!(!artifact.property.is_empty(), "property must be non-empty");

    match (&artifact.decision, &artifact.payload) {
        (ValidationDecision::Valid, ValidationWitnessOrViolationSet::Witness(w)) => {
            assert_eq!(
                artifact.property,
                w.property(),
                "artifact.property must match witness.property()"
            );
        }
        (ValidationDecision::Invalid, ValidationWitnessOrViolationSet::Violations(vs)) => {
            assert_violations_valid(vs, "Invalid");
        }
        (ValidationDecision::DomainError, ValidationWitnessOrViolationSet::Violations(vs)) => {
            assert_violations_valid(vs, "DomainError");
        }
        (ValidationDecision::Valid, ValidationWitnessOrViolationSet::Violations(_)) => {
            panic!("Valid decision cannot carry violations");
        }
        (ValidationDecision::Invalid, ValidationWitnessOrViolationSet::Witness(_)) => {
            panic!("Invalid decision cannot carry witness");
        }
        (ValidationDecision::DomainError, ValidationWitnessOrViolationSet::Witness(_)) => {
            panic!("DomainError decision cannot carry witness");
        }
    }
}

// ─── Validator metadata ──────────────────────────────────────

/// Asserts that a validator declares non-empty metadata constants.
pub fn assert_validator_metadata<V, S>()
where
    V: Validator<S>,
{
    assert!(
        !V::VALIDATOR_ID.is_empty(),
        "VALIDATOR_ID must be non-empty"
    );
    assert!(
        !V::SUBJECT_TYPE.is_empty(),
        "SUBJECT_TYPE must be non-empty"
    );
    assert!(!V::PROPERTY.is_empty(), "PROPERTY must be non-empty");
}

// ─── Validator ↔ artifact coherence ──────────────────────────

/// Runs the full coherence suite:
///
/// 1. Validates validator metadata is non-empty
/// 2. Runs the validator against the subject
/// 3. Asserts artifact structural consistency
/// 4. Asserts artifact metadata matches the validator's declared constants
///
/// Renamed from `assert_validator_contract_valid_case` which was misleading —
/// this function checks structural coherence, not that the decision is Valid.
pub fn assert_validator_artifact_coherent<V, S>(subject: &S)
where
    V: Validator<S>,
    V::Witness: ValidationWitness + Debug,
    V::Violation: ValidationViolation + Debug,
{
    assert_validator_metadata::<V, S>();
    let artifact = V::validate(subject);
    assert_validation_artifact_contract(&artifact);

    // Metadata coherence: artifact metadata must match validator constants.
    assert_eq!(
        artifact.validator_id,
        V::VALIDATOR_ID,
        "artifact.validator_id must equal V::VALIDATOR_ID"
    );
    assert_eq!(
        artifact.subject_type,
        V::SUBJECT_TYPE,
        "artifact.subject_type must equal V::SUBJECT_TYPE"
    );
    assert_eq!(
        artifact.property,
        V::PROPERTY,
        "artifact.property must equal V::PROPERTY"
    );
}

/// Deprecated alias — use `assert_validator_artifact_coherent` instead.
#[deprecated(note = "renamed to assert_validator_artifact_coherent (old name was misleading)")]
pub fn assert_validator_contract_valid_case<V, S>(subject: &S)
where
    V: Validator<S>,
    V::Witness: ValidationWitness + Debug,
    V::Violation: ValidationViolation + Debug,
{
    assert_validator_artifact_coherent::<V, S>(subject);
}

// ─── Decision assertions ─────────────────────────────────────

/// Asserts that the validator returns `Valid` for the given subject.
pub fn assert_validator_returns_valid<V, S>(subject: &S)
where
    V: Validator<S>,
    V::Witness: ValidationWitness + Debug,
    V::Violation: ValidationViolation + Debug,
{
    let artifact = V::validate(subject);
    assert_validation_artifact_contract(&artifact);
    assert_eq!(
        artifact.decision,
        ValidationDecision::Valid,
        "expected validator to return Valid"
    );
}

/// Asserts that the validator returns `Invalid` or `DomainError` for the given subject.
///
/// These two failure classes are intentionally grouped:
/// - `Invalid` = invariant violated (logical failure)
/// - `DomainError` = input outside declared domain (boundary failure)
///
/// If you need to distinguish them, match on `artifact.decision` directly.
pub fn assert_validator_returns_failure<V, S>(subject: &S)
where
    V: Validator<S>,
    V::Witness: ValidationWitness + Debug,
    V::Violation: ValidationViolation + Debug,
{
    let artifact = V::validate(subject);
    assert_validation_artifact_contract(&artifact);
    assert!(
        matches!(
            artifact.decision,
            ValidationDecision::Invalid | ValidationDecision::DomainError
        ),
        "expected validator to return Invalid or DomainError"
    );
}

/// Deprecated alias — use `assert_validator_returns_failure` instead.
#[deprecated(note = "renamed to assert_validator_returns_failure (clearer about what it checks)")]
pub fn assert_validator_returns_invalid<V, S>(subject: &S)
where
    V: Validator<S>,
    V::Witness: ValidationWitness + Debug,
    V::Violation: ValidationViolation + Debug,
{
    assert_validator_returns_failure::<V, S>(subject);
}
