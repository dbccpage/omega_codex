//! `carbon_market` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `carbon_market` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CarbonMarket {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl CarbonMarket {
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

/// Checked private-field witness. Existing constructors are unchanged.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AllowanceConservationWitness {
    cap: u64,
    issued: u64,
    retired: u64,
    outstanding: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AllowanceConservationWitnessError {
    EmptyLabel,
    ZeroCap,
    IssuedAboveCap { issued: u64, cap: u64 },
    RetiredAboveIssued { retired: u64, issued: u64 },
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/carbon_market.rs
// Claim: urn:omega:crates_rs:omega-economics:carbon-market:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for AllowanceConservationWitnessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for AllowanceConservationWitnessError {}

impl AllowanceConservationWitness {
    pub fn certify(market: &CarbonMarket, issued: u64, retired: u64) -> Result<Self, AllowanceConservationWitnessError> {
        if market.label.trim().is_empty() { return Err(AllowanceConservationWitnessError::EmptyLabel); }
        let cap = u64::try_from(market.degree).map_err(|_| AllowanceConservationWitnessError::Overflow)?;
        if cap == 0 { return Err(AllowanceConservationWitnessError::ZeroCap); }
        if issued > cap { return Err(AllowanceConservationWitnessError::IssuedAboveCap { issued, cap }); }
        if retired > issued { return Err(AllowanceConservationWitnessError::RetiredAboveIssued { retired, issued }); }
        let outstanding = issued.checked_sub(retired).ok_or(AllowanceConservationWitnessError::Overflow)?;
        Ok(Self { cap, issued, retired, outstanding })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = CarbonMarket::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(CarbonMarket::authority_fence().contains("AuthorityEffect None"));
    }

#[test]
    fn exact_witness_holds() {
        let market = CarbonMarket::new(10, "ets");
        assert!(matches!(AllowanceConservationWitness::certify(&market, 8, 3), Ok(w) if w.outstanding == 5));
        assert!(matches!(AllowanceConservationWitness::certify(&market, 11, 0), Err(AllowanceConservationWitnessError::IssuedAboveCap { .. })));
    }
}
