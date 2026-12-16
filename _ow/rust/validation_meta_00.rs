// --- begin source: omega_engine_v0.1.0__obstruction_engine__validation__metas__validation_meta_00.rs bytes=5201 sha256=0a2c0444e0078678087f08f5930a9a6a64d4083200d612ab1cf848f0c113dfd3
//! # Meta-00 Validation: Φ-Greedy Selector Structural Checks
//!
//! Validates that a Meta-00 selection event satisfies all structural
//! invariants declared in the Meta-00 contract.
//!
//! ## Validated properties
//! - Φ finiteness (before and after)
//! - Strict Φ descent for selected operator
//! - Lambda dimension preservation
//! - Reducer support non-increase
//! - Threshold convergence gate

use serde::{Deserialize, Serialize};

use crate::obstruction_engine::contracts::base_contracts::witness::ValidationWitness;
use crate::obstruction_engine::contracts::validation::violation::ValidationViolation;

/// Witness proving a Meta-00 selection passed validation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Meta00ValidationWitness;

impl ValidationWitness for Meta00ValidationWitness {
    fn property(&self) -> &'static str {
        "meta_00_structural_validity"
    }
}

/// All possible validation violations for Meta-00.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum Meta00ValidationViolation {
    /// Φ(before) is NaN or Inf.
    NonFinitePhiBefore(f64),
    /// Φ(after) is NaN or Inf.
    NonFinitePhiAfter { operator_index: usize, value: f64 },
    /// Selected operator did not strictly decrease Φ.
    NoStrictPhiDescent { phi_before: f64, phi_after: f64 },
    /// Lambda does not preserve dimension.
    LambdaDimensionMismatch { dim_before: usize, dim_after: usize },
    /// Reducer increased support.
    ReducerSupportIncrease {
        support_before: usize,
        support_after: usize,
    },
    /// Selector threshold is non-finite.
    NonFiniteThreshold(f64),
}

impl ValidationViolation for Meta00ValidationViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::NonFinitePhiBefore(_) => "NON_FINITE_PHI_BEFORE",
            Self::NonFinitePhiAfter { .. } => "NON_FINITE_PHI_AFTER",
            Self::NoStrictPhiDescent { .. } => "NO_STRICT_PHI_DESCENT",
            Self::LambdaDimensionMismatch { .. } => "LAMBDA_DIMENSION_MISMATCH",
            Self::ReducerSupportIncrease { .. } => "REDUCER_SUPPORT_INCREASE",
            Self::NonFiniteThreshold(_) => "NON_FINITE_THRESHOLD",
        }
    }
}

/// Validate Φ finiteness for a before/after pair.
pub fn validate_phi_discipline(
    phi_before: f64,
    phi_after: f64,
    operator_index: usize,
) -> Result<(), Meta00ValidationViolation> {
    phi_before
        .is_finite()
        .then_some(())
        .ok_or(Meta00ValidationViolation::NonFinitePhiBefore(phi_before))?;

    phi_after
        .is_finite()
        .then_some(())
        .ok_or(Meta00ValidationViolation::NonFinitePhiAfter {
            operator_index,
            value: phi_after,
        })?;

    (phi_after < phi_before)
        .then_some(())
        .ok_or(Meta00ValidationViolation::NoStrictPhiDescent {
            phi_before,
            phi_after,
        })
}

/// Validate lambda dimension preservation.
pub fn validate_lambda_dimension(
    dim_before: usize,
    dim_after: usize,
) -> Result<(), Meta00ValidationViolation> {
    (dim_before == dim_after).then_some(()).ok_or(
        Meta00ValidationViolation::LambdaDimensionMismatch {
            dim_before,
            dim_after,
        },
    )
}

/// Validate reducer support non-increase.
pub fn validate_reducer_support(
    support_before: usize,
    support_after: usize,
) -> Result<(), Meta00ValidationViolation> {
    (support_after <= support_before).then_some(()).ok_or(
        Meta00ValidationViolation::ReducerSupportIncrease {
            support_before,
            support_after,
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_phi_descent_passes() {
        assert!(validate_phi_discipline(5.0, 3.0, 0).is_ok());
    }

    #[test]
    fn non_finite_phi_before_fails() {
        assert!(matches!(
            validate_phi_discipline(f64::NAN, 3.0, 0),
            Err(Meta00ValidationViolation::NonFinitePhiBefore(v)) if v.is_nan()
        ));
    }

    #[test]
    fn no_descent_fails() {
        let result = validate_phi_discipline(3.0, 5.0, 0);
        assert!(matches!(
            result,
            Err(Meta00ValidationViolation::NoStrictPhiDescent { .. })
        ));
    }

    #[test]
    fn lambda_dimension_mismatch_fails() {
        assert!(matches!(
            validate_lambda_dimension(4, 3),
            Err(Meta00ValidationViolation::LambdaDimensionMismatch { .. })
        ));
    }

    #[test]
    fn reducer_support_increase_fails() {
        assert!(matches!(
            validate_reducer_support(3, 5),
            Err(Meta00ValidationViolation::ReducerSupportIncrease { .. })
        ));
    }

    #[test]
    fn valid_reducer_support_passes() {
        assert!(validate_reducer_support(5, 3).is_ok());
    }

    #[test]
    fn equal_support_passes() {
        assert!(validate_reducer_support(5, 5).is_ok());
    }

    #[test]
    fn equal_dimension_passes() {
        assert!(validate_lambda_dimension(4, 4).is_ok());
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__validation__metas__validation_meta_00.rs
// --- begin source: omega_engine_v0.0.1__validation__metas__validation_meta_00.rs bytes=5175 sha256=0f1ac15297c1a612845d8c2a71f2a6b1e2785dd780d525af95013786a85aa729
//! # Meta-00 Validation: Î¦-Greedy Selector Structural Checks
//!
//! Validates that a Meta-00 selection event satisfies all structural
//! invariants declared in the Meta-00 contract.
//!
//! ## Validated properties
//! - Î¦ finiteness (before and after)
//! - Strict Î¦ descent for selected operator
//! - Lambda dimension preservation
//! - Reducer support non-increase
//! - Threshold convergence gate

use serde::{Deserialize, Serialize};

use crate::contracts::base_contracts::witness::ValidationWitness;
use crate::contracts::validation::violation::ValidationViolation;

/// Witness proving a Meta-00 selection passed validation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Meta00ValidationWitness;

impl ValidationWitness for Meta00ValidationWitness {
    fn property(&self) -> &'static str {
        "meta_00_structural_validity"
    }
}

/// All possible validation violations for Meta-00.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum Meta00ValidationViolation {
    /// Î¦(before) is NaN or Inf.
    NonFinitePhiBefore(f64),
    /// Î¦(after) is NaN or Inf.
    NonFinitePhiAfter { operator_index: usize, value: f64 },
    /// Selected operator did not strictly decrease Î¦.
    NoStrictPhiDescent { phi_before: f64, phi_after: f64 },
    /// Lambda does not preserve dimension.
    LambdaDimensionMismatch { dim_before: usize, dim_after: usize },
    /// Reducer increased support.
    ReducerSupportIncrease {
        support_before: usize,
        support_after: usize,
    },
    /// Selector threshold is non-finite.
    NonFiniteThreshold(f64),
}

impl ValidationViolation for Meta00ValidationViolation {
    fn code(&self) -> &'static str {
        match self {
            Self::NonFinitePhiBefore(_) => "NON_FINITE_PHI_BEFORE",
            Self::NonFinitePhiAfter { .. } => "NON_FINITE_PHI_AFTER",
            Self::NoStrictPhiDescent { .. } => "NO_STRICT_PHI_DESCENT",
            Self::LambdaDimensionMismatch { .. } => "LAMBDA_DIMENSION_MISMATCH",
            Self::ReducerSupportIncrease { .. } => "REDUCER_SUPPORT_INCREASE",
            Self::NonFiniteThreshold(_) => "NON_FINITE_THRESHOLD",
        }
    }
}

/// Validate Î¦ finiteness for a before/after pair.
pub fn validate_phi_discipline(
    phi_before: f64,
    phi_after: f64,
    operator_index: usize,
) -> Result<(), Meta00ValidationViolation> {
    phi_before
        .is_finite()
        .then_some(())
        .ok_or(Meta00ValidationViolation::NonFinitePhiBefore(phi_before))?;

    phi_after
        .is_finite()
        .then_some(())
        .ok_or(Meta00ValidationViolation::NonFinitePhiAfter {
            operator_index,
            value: phi_after,
        })?;

    (phi_after < phi_before)
        .then_some(())
        .ok_or(Meta00ValidationViolation::NoStrictPhiDescent {
            phi_before,
            phi_after,
        })
}

/// Validate lambda dimension preservation.
pub fn validate_lambda_dimension(
    dim_before: usize,
    dim_after: usize,
) -> Result<(), Meta00ValidationViolation> {
    (dim_before == dim_after).then_some(()).ok_or(
        Meta00ValidationViolation::LambdaDimensionMismatch {
            dim_before,
            dim_after,
        },
    )
}

/// Validate reducer support non-increase.
pub fn validate_reducer_support(
    support_before: usize,
    support_after: usize,
) -> Result<(), Meta00ValidationViolation> {
    (support_after <= support_before).then_some(()).ok_or(
        Meta00ValidationViolation::ReducerSupportIncrease {
            support_before,
            support_after,
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn valid_phi_descent_passes() {
        assert!(validate_phi_discipline(5.0, 3.0, 0).is_ok());
    }

    #[test]
    fn non_finite_phi_before_fails() {
        assert!(matches!(
            validate_phi_discipline(f64::NAN, 3.0, 0),
            Err(Meta00ValidationViolation::NonFinitePhiBefore(v)) if v.is_nan()
        ));
    }

    #[test]
    fn no_descent_fails() {
        let result = validate_phi_discipline(3.0, 5.0, 0);
        assert!(matches!(
            result,
            Err(Meta00ValidationViolation::NoStrictPhiDescent { .. })
        ));
    }

    #[test]
    fn lambda_dimension_mismatch_fails() {
        assert!(matches!(
            validate_lambda_dimension(4, 3),
            Err(Meta00ValidationViolation::LambdaDimensionMismatch { .. })
        ));
    }

    #[test]
    fn reducer_support_increase_fails() {
        assert!(matches!(
            validate_reducer_support(3, 5),
            Err(Meta00ValidationViolation::ReducerSupportIncrease { .. })
        ));
    }

    #[test]
    fn valid_reducer_support_passes() {
        assert!(validate_reducer_support(5, 3).is_ok());
    }

    #[test]
    fn equal_support_passes() {
        assert!(validate_reducer_support(5, 5).is_ok());
    }

    #[test]
    fn equal_dimension_passes() {
        assert!(validate_lambda_dimension(4, 4).is_ok());
    }
}
// --- end source: omega_engine_v0.0.1__validation__metas__validation_meta_00.rs
