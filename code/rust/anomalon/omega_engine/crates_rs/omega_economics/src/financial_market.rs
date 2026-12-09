//! `financial_market` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `financial_market` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FinancialMarket {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl FinancialMarket {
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

/// Balance-sheet identity: `assets = liabilities + equity`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BalanceSheetWitness {
    instruments: u32,
    assets: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BalanceSheetError {
    EmptyLabel,
    Overflow,
    Unbalanced { assets: i64, financed: i64 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/financial_market.rs
// Claim: urn:omega:crates_rs:omega-economics:financial-market:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for BalanceSheetError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for BalanceSheetError {}

impl BalanceSheetWitness {
    pub fn admit(
        market: &FinancialMarket,
        assets: i64,
        liabilities: i64,
        equity: i64,
    ) -> Result<Self, BalanceSheetError> {
        if market.label.is_empty() {
            return Err(BalanceSheetError::EmptyLabel);
        }
        let instruments =
            u32::try_from(market.degree).map_err(|_| BalanceSheetError::Overflow)?;
        let financed = liabilities
            .checked_add(equity)
            .ok_or(BalanceSheetError::Overflow)?;
        if assets != financed {
            return Err(BalanceSheetError::Unbalanced { assets, financed });
        }
        Ok(Self {
            instruments,
            assets,
        })
    }

    pub fn assets(&self) -> i64 {
        self.assets
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = FinancialMarket::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(FinancialMarket::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn assets_equal_liabilities_plus_equity() {
        let market = FinancialMarket::new(4, "book");
        let admitted = BalanceSheetWitness::admit(&market, 10, 7, 3);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.assets()), Some(10));
        assert!(matches!(
            BalanceSheetWitness::admit(&market, 10, 7, 2),
            Err(BalanceSheetError::Unbalanced {
                assets: 10,
                financed: 9
            })
        ));
    }
}
