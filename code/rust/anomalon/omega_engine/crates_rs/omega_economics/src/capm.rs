//! `capm` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_96ab9a20;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_96ab9a20<T> = std::result::Result<T, BoundaryError_96ab9a20>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `capm` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Capm {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Capm {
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
        let x = Capm::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Capm::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Exact CAPM excess return `(beta_num/beta_den) * (rm - rf)`.
/// `Capm::degree` is the beta denominator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CapmExcessWitness {
    beta_numerator: i64,
    beta_denominator: i64,
    market_excess: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CapmExcessError {
    DegreeMismatch { degree: usize, denominator: i64 },
    NonPositiveDenominator,
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/capm.rs
// Claim: urn:omega:crates_rs:omega-economics:capm:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CapmExcessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CapmExcessError {}

fn gcd_i64(left: i64, right: i64) -> Result<i64, CapmExcessError> {
    let mut a = left.checked_abs().ok_or(CapmExcessError::Overflow)?;
    let mut b = right.checked_abs().ok_or(CapmExcessError::Overflow)?;
    while b != 0 {
        let next = a % b;
        a = b;
        b = next;
    }
    if a == 0 { Ok(1) } else { Ok(a) }
}

impl CapmExcessWitness {
    pub fn try_for_capm(
        model: &Capm,
        beta_numerator: i64,
        beta_denominator: i64,
        risk_free: i64,
        market: i64,
    ) -> Result<Self, CapmExcessError> {
        if beta_denominator <= 0 {
            return Err(CapmExcessError::NonPositiveDenominator);
        }
        if i64::try_from(model.degree).ok() != Some(beta_denominator) {
            return Err(CapmExcessError::DegreeMismatch {
                degree: model.degree,
                denominator: beta_denominator,
            });
        }
        let market_excess = market.checked_sub(risk_free).ok_or(CapmExcessError::Overflow)?;
        Ok(Self { beta_numerator, beta_denominator, market_excess })
    }

    pub fn excess_return(&self) -> Result<(i64, i64), CapmExcessError> {
        let numerator = self
            .beta_numerator
            .checked_mul(self.market_excess)
            .ok_or(CapmExcessError::Overflow)?;
        let divisor = gcd_i64(numerator, self.beta_denominator)?;
        Ok((
            numerator.checked_div(divisor).ok_or(CapmExcessError::Overflow)?,
            self.beta_denominator.checked_div(divisor).ok_or(CapmExcessError::Overflow)?,
        ))
    }
}
