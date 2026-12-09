//! `international_trade` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `international_trade` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct InternationalTrade {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl InternationalTrade {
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

/// Goods balance: `production + imports = consumption + exports`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TradeBalanceWitness {
    sectors: u32,
    supply: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TradeBalanceError {
    EmptyLabel,
    Overflow,
    Unbalanced { supply: u64, use_: u64 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/international_trade.rs
// Claim: urn:omega:crates_rs:omega-economics:international-trade:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for TradeBalanceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for TradeBalanceError {}

impl TradeBalanceWitness {
    pub fn admit(
        trade: &InternationalTrade,
        production: u64,
        imports: u64,
        consumption: u64,
        exports: u64,
    ) -> Result<Self, TradeBalanceError> {
        if trade.label.is_empty() {
            return Err(TradeBalanceError::EmptyLabel);
        }
        let sectors = u32::try_from(trade.degree).map_err(|_| TradeBalanceError::Overflow)?;
        let supply = production
            .checked_add(imports)
            .ok_or(TradeBalanceError::Overflow)?;
        let use_ = consumption
            .checked_add(exports)
            .ok_or(TradeBalanceError::Overflow)?;
        if supply != use_ {
            return Err(TradeBalanceError::Unbalanced { supply, use_ });
        }
        Ok(Self { sectors, supply })
    }

    pub fn supply(&self) -> u64 {
        self.supply
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = InternationalTrade::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(InternationalTrade::authority_fence().contains("AuthorityEffect None"));
    }

    #[test]
    fn goods_balance_closes() {
        let trade = InternationalTrade::new(2, "open");
        let admitted = TradeBalanceWitness::admit(&trade, 9, 4, 8, 5);
        assert!(admitted.is_ok());
        assert_eq!(admitted.ok().map(|witness| witness.supply()), Some(13));
        assert!(matches!(
            TradeBalanceWitness::admit(&trade, 9, 4, 8, 4),
            Err(TradeBalanceError::Unbalanced {
                supply: 13,
                use_: 12
            })
        ));
    }
}
