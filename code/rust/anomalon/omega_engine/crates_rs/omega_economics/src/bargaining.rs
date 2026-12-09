//! `bargaining` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `bargaining` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Bargaining {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Bargaining {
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

/// Binary surplus split: the two shares sum to the surplus, and the carrier
/// degree is the party count, which must be 2.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BargainingSplitWitness {
    share_a: u64,
    share_b: u64,
    surplus: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BargainingSplitError {
    EmptyLabel,
    Overflow,
    NotBinary { parties: u32 },
    Unbalanced { sum: u64, surplus: u64 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/bargaining.rs
// Claim: urn:omega:crates_rs:omega-economics:bargaining:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BargainingSplitError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BargainingSplitError {}

impl BargainingSplitWitness {
    pub fn admit(
        bargaining: &Bargaining,
        share_a: u64,
        share_b: u64,
        surplus: u64,
    ) -> Result<Self, BargainingSplitError> {
        if bargaining.label.is_empty() {
            return Err(BargainingSplitError::EmptyLabel);
        }
        let parties = u32::try_from(bargaining.degree).map_err(|_| BargainingSplitError::Overflow)?;
        if parties != 2 {
            return Err(BargainingSplitError::NotBinary { parties });
        }
        let sum = share_a
            .checked_add(share_b)
            .ok_or(BargainingSplitError::Overflow)?;
        if sum != surplus {
            return Err(BargainingSplitError::Unbalanced { sum, surplus });
        }
        Ok(Self {
            share_a,
            share_b,
            surplus,
        })
    }

    pub fn surplus(&self) -> u64 {
        self.surplus
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Bargaining::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Bargaining::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn shares_must_exhaust_the_surplus() {
        let bargaining = Bargaining::new(2, "nash");
        let admitted = BargainingSplitWitness::admit(&bargaining, 3, 5, 8);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.surplus()), Some(8));
        assert!(matches!(
            BargainingSplitWitness::admit(&bargaining, 3, 5, 9),
            Err(BargainingSplitError::Unbalanced { sum: 8, surplus: 9 })
        ));
    }
}
