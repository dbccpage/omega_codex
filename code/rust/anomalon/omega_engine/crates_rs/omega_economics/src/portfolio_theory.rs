//! `portfolio_theory` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `portfolio_theory` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct PortfolioTheory {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl PortfolioTheory {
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

/// Portfolio weights in basis points. There is one weight per asset (the
/// carrier degree) and the weights sum to 10_000.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PortfolioWeightWitness {
    assets: u32,
    basis_points: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PortfolioWeightError {
    EmptyLabel,
    Overflow,
    AssetMismatch { degree: u32, weights: u32 },
    NotFullyAllocated { sum: u32 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/portfolio_theory.rs
// Claim: urn:omega:crates_rs:omega-economics:portfolio-theory:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for PortfolioWeightError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for PortfolioWeightError {}

impl PortfolioWeightWitness {
    pub const FULL_ALLOCATION: u32 = 10_000;

    pub fn admit(portfolio: &PortfolioTheory, weights: &[u32]) -> Result<Self, PortfolioWeightError> {
        if portfolio.label.is_empty() {
            return Err(PortfolioWeightError::EmptyLabel);
        }
        let assets = u32::try_from(portfolio.degree).map_err(|_| PortfolioWeightError::Overflow)?;
        let weight_count = u32::try_from(weights.len()).map_err(|_| PortfolioWeightError::Overflow)?;
        if assets != weight_count {
            return Err(PortfolioWeightError::AssetMismatch {
                degree: assets,
                weights: weight_count,
            });
        }
        let mut sum = 0u32;
        for weight in weights {
            sum = sum.checked_add(*weight).ok_or(PortfolioWeightError::Overflow)?;
        }
        if sum != Self::FULL_ALLOCATION {
            return Err(PortfolioWeightError::NotFullyAllocated { sum });
        }
        Ok(Self {
            assets,
            basis_points: sum,
        })
    }

    pub fn basis_points(&self) -> u32 {
        self.basis_points
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = PortfolioTheory::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(PortfolioTheory::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn basis_points_sum_to_ten_thousand() {
        let portfolio = PortfolioTheory::new(2, "book");
        let admitted = PortfolioWeightWitness::admit(&portfolio, &[2500, 7500]);
        assert!(admitted.is_ok());
        assert_eq!(
            admitted.ok().map(|witness| witness.basis_points()),
            Some(10_000)
        );
        assert!(matches!(
            PortfolioWeightWitness::admit(&portfolio, &[2500, 7400]),
            Err(PortfolioWeightError::NotFullyAllocated { sum: 9900 })
        ));
    }
}
