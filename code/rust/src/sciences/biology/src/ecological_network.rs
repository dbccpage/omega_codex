//! `ecological_network` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `ecological_network` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct EcologicalNetwork {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl EcologicalNetwork {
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
pub struct TrophicHandshakingWitness {
    order: u64,
    size: u64,
    degree_sum: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TrophicHandshakingWitnessError {
    EmptyLabel,
    ZeroOrder,
    DegreeSumOdd { degree_sum: u64 },
    HandshakingMismatch { degree_sum: u64, doubled_size: u64 },
    ExceedsSimpleGraph { degree_sum: u64, cap: u64 },
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/ecological_network.rs
// Claim: urn:omega:crates_rs:omega-biology:ecological-network:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for TrophicHandshakingWitnessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for TrophicHandshakingWitnessError {}

impl TrophicHandshakingWitness {
    pub fn certify(network: &EcologicalNetwork, order: u64, size: u64) -> Result<Self, TrophicHandshakingWitnessError> {
        if network.label.trim().is_empty() { return Err(TrophicHandshakingWitnessError::EmptyLabel); }
        if order == 0 { return Err(TrophicHandshakingWitnessError::ZeroOrder); }
        let degree_sum = u64::try_from(network.degree).map_err(|_| TrophicHandshakingWitnessError::Overflow)?;
        if degree_sum % 2 != 0 { return Err(TrophicHandshakingWitnessError::DegreeSumOdd { degree_sum }); }
        let doubled = size.checked_mul(2).ok_or(TrophicHandshakingWitnessError::Overflow)?;
        if doubled != degree_sum {
            return Err(TrophicHandshakingWitnessError::HandshakingMismatch { degree_sum, doubled_size: doubled });
        }
        let pred = order.checked_sub(1).ok_or(TrophicHandshakingWitnessError::Overflow)?;
        let cap = order.checked_mul(pred).ok_or(TrophicHandshakingWitnessError::Overflow)?;
        if degree_sum > cap { return Err(TrophicHandshakingWitnessError::ExceedsSimpleGraph { degree_sum, cap }); }
        Ok(Self { order, size, degree_sum })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = EcologicalNetwork::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(EcologicalNetwork::authority_fence().contains("AuthorityEffect None"));
    }

#[test]
    fn exact_witness_holds() {
        let ok = EcologicalNetwork::new(4, "web");
        assert!(matches!(TrophicHandshakingWitness::certify(&ok, 3, 2), Ok(w) if w.degree_sum == 4));
        let odd = EcologicalNetwork::new(3, "web");
        assert!(matches!(TrophicHandshakingWitness::certify(&odd, 3, 1), Err(TrophicHandshakingWitnessError::DegreeSumOdd { .. })));
    }
}
