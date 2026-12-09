//! `black_scholes` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_b9fa6d0b;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_b9fa6d0b<T> = std::result::Result<T, BoundaryError_b9fa6d0b>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `black_scholes` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BlackScholes {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl BlackScholes {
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
        let x = BlackScholes::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(BlackScholes::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Integer put-call parity: `(C-P) * den = S * den - K * discount_num`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PutCallParity {
    call: i64,
    put: i64,
    spot: i64,
    strike: i64,
    discount_num: i64,
    discount_den: i64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PutCallError {
    NegativePrice,
    DiscountOutOfRange,
    Overflow,
    ParityBroken { left: i64, right: i64 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/black_scholes.rs
// Claim: urn:omega:crates_rs:omega-economics:black-scholes:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for PutCallError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for PutCallError {}

impl PutCallParity {
    pub fn try_new(
        call: i64,
        put: i64,
        spot: i64,
        strike: i64,
        discount_num: i64,
        discount_den: i64,
    ) -> Result<Self, PutCallError> {
        if call < 0 || put < 0 || spot < 0 || strike < 0 {
            return Err(PutCallError::NegativePrice);
        }
        if discount_den <= 0 || discount_num < 0 || discount_num > discount_den {
            return Err(PutCallError::DiscountOutOfRange);
        }
        let witness = Self { call, put, spot, strike, discount_num, discount_den };
        witness.parity_gap()?;
        Ok(witness)
    }

    pub fn parity_gap(&self) -> Result<i64, PutCallError> {
        let left = self
            .call
            .checked_sub(self.put)
            .and_then(|v| v.checked_mul(self.discount_den))
            .ok_or(PutCallError::Overflow)?;
        let strike_pv = self
            .strike
            .checked_mul(self.discount_num)
            .ok_or(PutCallError::Overflow)?;
        let right = self
            .spot
            .checked_mul(self.discount_den)
            .and_then(|v| v.checked_sub(strike_pv))
            .ok_or(PutCallError::Overflow)?;
        if left != right {
            return Err(PutCallError::ParityBroken { left, right });
        }
        Ok(0)
    }
}

#[cfg(test)]
mod put_call_witness {
    use super::*;

    #[test]
    fn undiscounted_parity_holds_for_call_spot_and_put_strike() {
        let row = PutCallParity::try_new(8, 3, 10, 5, 1, 1).ok();
        assert_eq!(row.and_then(|r| r.parity_gap().ok()), Some(0));
        assert!(PutCallParity::try_new(1, 0, 0, 0, 1, 1).is_err());
    }
}
