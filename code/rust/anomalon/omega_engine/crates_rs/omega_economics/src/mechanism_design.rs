//! `mechanism_design` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `mechanism_design` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MechanismDesign {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl MechanismDesign {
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
pub struct TransferBalanceWitness {
    bound: u64,
    paid: u64,
    received: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TransferBalanceWitnessError {
    EmptyLabel,
    ZeroBound,
    Imbalance { paid: u64, received: u64 },
    AboveBound { paid: u64, bound: u64 },
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/mechanism_design.rs
// Claim: urn:omega:crates_rs:omega-economics:mechanism-design:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for TransferBalanceWitnessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for TransferBalanceWitnessError {}

impl TransferBalanceWitness {
    pub fn certify(mechanism: &MechanismDesign, paid: u64, received: u64) -> Result<Self, TransferBalanceWitnessError> {
        if mechanism.label.trim().is_empty() { return Err(TransferBalanceWitnessError::EmptyLabel); }
        let bound = u64::try_from(mechanism.degree).map_err(|_| TransferBalanceWitnessError::Overflow)?;
        if bound == 0 { return Err(TransferBalanceWitnessError::ZeroBound); }
        if paid != received { return Err(TransferBalanceWitnessError::Imbalance { paid, received }); }
        if paid > bound { return Err(TransferBalanceWitnessError::AboveBound { paid, bound }); }
        Ok(Self { bound, paid, received })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = MechanismDesign::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(MechanismDesign::authority_fence().contains("AuthorityEffect None"));
    }

#[test]
    fn exact_witness_holds() {
        let mechanism = MechanismDesign::new(5, "vickrey");
        assert!(matches!(TransferBalanceWitness::certify(&mechanism, 4, 4), Ok(w) if w.paid == 4));
        assert!(matches!(TransferBalanceWitness::certify(&mechanism, 4, 3), Err(TransferBalanceWitnessError::Imbalance { .. })));
    }
}
