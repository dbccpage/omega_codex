//! `utility_function` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_b400a9e6;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_b400a9e6<T> = std::result::Result<T, BoundaryError_b400a9e6>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `utility_function` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct UtilityFunction {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl UtilityFunction {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = UtilityFunction::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(UtilityFunction::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Cobb–Douglas marginal rate of substitution `(alpha * y) / (beta * x)`.
/// `UtilityFunction::degree` is `alpha + beta`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CobbDouglasWitness {
    alpha: u64,
    beta: u64,
    good_x: u64,
    good_y: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CobbDouglasError {
    DegreeMismatch { degree: usize, returns_to_scale: u64 },
    ZeroExponent,
    ZeroQuantity,
    Overflow,
}

// Origin: code/rust/src/sciences/economics/src/utility_function.rs
// Claim: urn:omega:crates_rs:omega-economics:utility-function:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CobbDouglasError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CobbDouglasError {}



impl CobbDouglasWitness {
    pub fn try_for_utility(
        utility: &UtilityFunction,
        alpha: u64,
        beta: u64,
        good_x: u64,
        good_y: u64,
    ) -> Result<Self, CobbDouglasError> {
        if alpha == 0 || beta == 0 {
            return Err(CobbDouglasError::ZeroExponent);
        }
        if good_x == 0 || good_y == 0 {
            return Err(CobbDouglasError::ZeroQuantity);
        }
        let returns = alpha.checked_add(beta).ok_or(CobbDouglasError::Overflow)?;
        if returns as usize != utility.degree {
            return Err(CobbDouglasError::DegreeMismatch {
                degree: utility.degree,
                returns_to_scale: returns,
            });
        }
        Ok(Self { alpha, beta, good_x, good_y })
    }

    pub fn marginal_rate(&self) -> Result<(u64, u64), CobbDouglasError> {
        let numerator = self.alpha.checked_mul(self.good_y).ok_or(CobbDouglasError::Overflow)?;
        let denominator = self.beta.checked_mul(self.good_x).ok_or(CobbDouglasError::Overflow)?;
        let divisor = engine_number_theory::rational::gcd_u64(numerator, denominator).max(1);
        Ok((
            numerator.checked_div(divisor).ok_or(CobbDouglasError::Overflow)?,
            denominator.checked_div(divisor).ok_or(CobbDouglasError::Overflow)?,
        ))
    }
}

#[cfg(test)]
mod math_ownership_unsigned_gcd {
    use super::*;

    #[test]
    fn canonical_gcd_preserves_reduction_and_domain_guards() {
        let utility = UtilityFunction::new(3, "utility");
        assert_eq!(CobbDouglasWitness::try_for_utility(&utility, 2, 1, 6, 9).unwrap().marginal_rate(), Ok((3, 1)));
        assert_eq!(CobbDouglasWitness::try_for_utility(&utility, 2, 1, 1, u64::MAX).unwrap().marginal_rate(), Err(CobbDouglasError::Overflow));
        assert!(matches!(CobbDouglasWitness::try_for_utility(&utility, 0, 1, 1, 1), Err(CobbDouglasError::ZeroExponent)));
    }
}
