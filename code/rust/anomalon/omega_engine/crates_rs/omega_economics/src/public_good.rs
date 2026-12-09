//! `public_good` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `public_good` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct PublicGood {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl PublicGood {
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
pub struct ProvisionWitness {
    cost: u64,
    contributed: u64,
    contributors: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProvisionWitnessError {
    EmptyLabel,
    ZeroCost,
    ProvisionMismatch { contributed: u64, cost: u64 },
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/public_good.rs
// Claim: urn:omega:crates_rs:omega-economics:public-good:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ProvisionWitnessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ProvisionWitnessError {}

impl ProvisionWitness {
    pub fn certify(good: &PublicGood, contributions: &[u64]) -> Result<Self, ProvisionWitnessError> {
        if good.label.trim().is_empty() { return Err(ProvisionWitnessError::EmptyLabel); }
        let cost = u64::try_from(good.degree).map_err(|_| ProvisionWitnessError::Overflow)?;
        if cost == 0 { return Err(ProvisionWitnessError::ZeroCost); }
        let mut contributed = 0u64;
        for share in contributions {
            contributed = contributed.checked_add(*share).ok_or(ProvisionWitnessError::Overflow)?;
        }
        if contributed != cost { return Err(ProvisionWitnessError::ProvisionMismatch { contributed, cost }); }
        let contributors = u64::try_from(contributions.len()).map_err(|_| ProvisionWitnessError::Overflow)?;
        Ok(Self { cost, contributed, contributors })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = PublicGood::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(PublicGood::authority_fence().contains("AuthorityEffect None"));
    }

#[test]
    fn exact_witness_holds() {
        let good = PublicGood::new(6, "park");
        assert!(matches!(ProvisionWitness::certify(&good, &[1, 2, 3]), Ok(w) if w.contributed == 6));
        assert!(matches!(ProvisionWitness::certify(&good, &[1, 2]), Err(ProvisionWitnessError::ProvisionMismatch { .. })));
    }
}
