// --- begin source: omega_engine_v0.0.1__validation__algebra__dsl__validation_free_dsl.rs bytes=4358 sha256=d9b440376fcf681484a540f42aa95c832b1a0306b432cc1280b993997ad71dda
use crate::contracts::base_contracts::witness::ValidationWitness;
use crate::contracts::validation::violation::ValidationViolation;
use serde::{Deserialize, Serialize};

/// Represents verified checks matching category laws in the execution analyzer
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FreeDslComplianceReport {
    pub left_identity_verified_types: Vec<String>,
    pub right_identity_verified_types: Vec<String>,
    pub associativity_verified_types: Vec<String>,
}

impl ValidationWitness for FreeDslComplianceReport {
    fn property(&self) -> &'static str {
        "free_dsl_laws_proven"
    }
}

/// Violations resulting from broken FreeDsl invariants.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum FreeDslViolation {
    LeftIdentityFailed(String),
    RightIdentityFailed(String),
    AssociativityFailed(String),
    FunctorPreservationFailed(String),
}

impl ValidationViolation for FreeDslViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::LeftIdentityFailed(_) => "LEFT_IDENTITY_FAILED",
            Self::RightIdentityFailed(_) => "RIGHT_IDENTITY_FAILED",
            Self::AssociativityFailed(_) => "ASSOCIATIVITY_FAILED",
            Self::FunctorPreservationFailed(_) => "FUNCTOR_PRESERVATION_FAILED",
        }
    }
}

// â”€â”€â”€ Validator â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€â”€

/// Validates a FreeDsl compliance report.
/// Returns the first violation found, or Ok if all checks pass.
pub fn validate_free_dsl_compliance(
    report: &FreeDslComplianceReport,
) -> Result<(), FreeDslViolation> {
    if report.left_identity_verified_types.is_empty() {
        return Err(FreeDslViolation::LeftIdentityFailed(
            "no types verified for left identity".into(),
        ));
    }
    if report.right_identity_verified_types.is_empty() {
        return Err(FreeDslViolation::RightIdentityFailed(
            "no types verified for right identity".into(),
        ));
    }
    if report.associativity_verified_types.is_empty() {
        return Err(FreeDslViolation::AssociativityFailed(
            "no types verified for associativity".into(),
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_compliance_passes() {
        let report = FreeDslComplianceReport {
            left_identity_verified_types: vec!["ArithSig".into()],
            right_identity_verified_types: vec!["ArithSig".into()],
            associativity_verified_types: vec!["ArithSig".into()],
        };
        validate_free_dsl_compliance(&report).expect("should pass");
    }

    #[test]
    fn empty_left_identity_fails() {
        let report = FreeDslComplianceReport {
            left_identity_verified_types: vec![],
            right_identity_verified_types: vec!["ArithSig".into()],
            associativity_verified_types: vec!["ArithSig".into()],
        };
        let err = validate_free_dsl_compliance(&report).unwrap_err();
        assert_eq!(err.code(), "LEFT_IDENTITY_FAILED");
    }

    #[test]
    fn empty_right_identity_fails() {
        let report = FreeDslComplianceReport {
            left_identity_verified_types: vec!["ArithSig".into()],
            right_identity_verified_types: vec![],
            associativity_verified_types: vec!["ArithSig".into()],
        };
        let err = validate_free_dsl_compliance(&report).unwrap_err();
        assert_eq!(err.code(), "RIGHT_IDENTITY_FAILED");
    }

    #[test]
    fn empty_associativity_fails() {
        let report = FreeDslComplianceReport {
            left_identity_verified_types: vec!["ArithSig".into()],
            right_identity_verified_types: vec!["ArithSig".into()],
            associativity_verified_types: vec![],
        };
        let err = validate_free_dsl_compliance(&report).unwrap_err();
        assert_eq!(err.code(), "ASSOCIATIVITY_FAILED");
    }
}
// --- end source: omega_engine_v0.0.1__validation__algebra__dsl__validation_free_dsl.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__dsl__validation_free_dsl.rs bytes=4134 sha256=115b4dd4c71b393f060070936fd1a3fd0829a919b9a5f74d2ec55f7e62fbb4a2
use serde::{Deserialize, Serialize};
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;
use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;

/// Represents verified checks matching category laws in the execution analyzer
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FreeDslComplianceReport {
    pub left_identity_verified_types: Vec<String>,
    pub right_identity_verified_types: Vec<String>,
    pub associativity_verified_types: Vec<String>,
}

impl ValidationWitness for FreeDslComplianceReport {
    fn property(&self) -> &'static str { "free_dsl_laws_proven" }
}

/// Violations resulting from broken FreeDsl invariants.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum FreeDslViolation {
    LeftIdentityFailed(String),
    RightIdentityFailed(String),
    AssociativityFailed(String),
    FunctorPreservationFailed(String),
}

impl ValidationViolation for FreeDslViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::LeftIdentityFailed(_) => "LEFT_IDENTITY_FAILED",
            Self::RightIdentityFailed(_) => "RIGHT_IDENTITY_FAILED",
            Self::AssociativityFailed(_) => "ASSOCIATIVITY_FAILED",
            Self::FunctorPreservationFailed(_) => "FUNCTOR_PRESERVATION_FAILED",
        }
    }
}

// ─── Validator ───────────────────────────────────────────────

/// Validates a FreeDsl compliance report.
/// Returns the first violation found, or Ok if all checks pass.
pub fn validate_free_dsl_compliance(
    report: &FreeDslComplianceReport,
) -> Result<(), FreeDslViolation> {
    if report.left_identity_verified_types.is_empty() {
        return Err(FreeDslViolation::LeftIdentityFailed(
            "no types verified for left identity".into(),
        ));
    }
    if report.right_identity_verified_types.is_empty() {
        return Err(FreeDslViolation::RightIdentityFailed(
            "no types verified for right identity".into(),
        ));
    }
    if report.associativity_verified_types.is_empty() {
        return Err(FreeDslViolation::AssociativityFailed(
            "no types verified for associativity".into(),
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_compliance_passes() {
        let report = FreeDslComplianceReport {
            left_identity_verified_types: vec!["ArithSig".into()],
            right_identity_verified_types: vec!["ArithSig".into()],
            associativity_verified_types: vec!["ArithSig".into()],
        };
        validate_free_dsl_compliance(&report).expect("should pass");
    }

    #[test]
    fn empty_left_identity_fails() {
        let report = FreeDslComplianceReport {
            left_identity_verified_types: vec![],
            right_identity_verified_types: vec!["ArithSig".into()],
            associativity_verified_types: vec!["ArithSig".into()],
        };
        let err = validate_free_dsl_compliance(&report).unwrap_err();
        assert_eq!(err.code(), "LEFT_IDENTITY_FAILED");
    }

    #[test]
    fn empty_right_identity_fails() {
        let report = FreeDslComplianceReport {
            left_identity_verified_types: vec!["ArithSig".into()],
            right_identity_verified_types: vec![],
            associativity_verified_types: vec!["ArithSig".into()],
        };
        let err = validate_free_dsl_compliance(&report).unwrap_err();
        assert_eq!(err.code(), "RIGHT_IDENTITY_FAILED");
    }

    #[test]
    fn empty_associativity_fails() {
        let report = FreeDslComplianceReport {
            left_identity_verified_types: vec!["ArithSig".into()],
            right_identity_verified_types: vec!["ArithSig".into()],
            associativity_verified_types: vec![],
        };
        let err = validate_free_dsl_compliance(&report).unwrap_err();
        assert_eq!(err.code(), "ASSOCIATIVITY_FAILED");
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__algebra__dsl__validation_free_dsl.rs
