//! `commodity_space` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_fe2876b3;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_fe2876b3<T> = std::result::Result<T, BoundaryError_fe2876b3>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `commodity_space` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CommoditySpace {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl CommoditySpace {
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

// Origin: omega_engine/crates_rs/omega_economics/src/commodity_space.rs
// Claim: urn:omega:crates_rs:omega-economics:commodity-space:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = CommoditySpace::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(CommoditySpace::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Integer excess demands that clear the market and exhaust every agent's budget.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClearedCommodityMarket {
    goods: usize,
    agents: usize,
    prices: Vec<i64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CommodityError {
    Shape,
    Price,
    NotCleared { good: usize, total: i128 },
    Budget { agent: usize, dot: i128 },
    Overflow,
}

impl std::fmt::Display for CommodityError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Shape => write!(f, "excess demands must be agents by goods"),
            Self::Price => write!(f, "each price must be positive"),
            Self::NotCleared { good, total } => {
                write!(f, "good {good} nets to {total}, not zero")
            }
            Self::Budget { agent, dot } => write!(f, "agent {agent} budget dot is {dot}, not zero"),
            Self::Overflow => write!(f, "checked dot product overflow"),
        }
    }
}

impl std::error::Error for CommodityError {}

fn check_goods_clearing(goods: usize, agents: usize, excess: &[i64]) -> Result<(), CommodityError> {
    for good in 0..goods {
        let mut total = 0i128;
        for agent in 0..agents {
            let idx = agent * goods + good;
            let term = i128::from(*excess.get(idx).ok_or(CommodityError::Shape)?);
            total = total.checked_add(term).ok_or(CommodityError::Overflow)?;
        }
        if total != 0 {
            return Err(CommodityError::NotCleared { good, total });
        }
    }
    Ok(())
}

fn check_agent_budgets(
    goods: usize,
    agents: usize,
    prices: &[i64],
    excess: &[i64],
) -> Result<(), CommodityError> {
    for agent in 0..agents {
        let mut dot = 0i128;
        for good in 0..goods {
            let z = i128::from(*excess.get(agent * goods + good).ok_or(CommodityError::Shape)?);
            let p = i128::from(*prices.get(good).ok_or(CommodityError::Shape)?);
            let term = p.checked_mul(z).ok_or(CommodityError::Overflow)?;
            dot = dot.checked_add(term).ok_or(CommodityError::Overflow)?;
        }
        if dot != 0 {
            return Err(CommodityError::Budget { agent, dot });
        }
    }
    Ok(())
}

impl ClearedCommodityMarket {
    pub fn certify(
        goods: usize,
        prices: &[i64],
        excess: &[i64],
    ) -> Result<Self, CommodityError> {
        if goods == 0 || prices.len() != goods || excess.is_empty() || excess.len() % goods != 0 {
            return Err(CommodityError::Shape);
        }
        if prices.iter().any(|price| *price <= 0) {
            return Err(CommodityError::Price);
        }
        let agents = excess.len() / goods;
        check_goods_clearing(goods, agents, excess)?;
        check_agent_budgets(goods, agents, prices, excess)?;
        Ok(Self {
            goods,
            agents,
            prices: prices.to_vec(),
        })
    }

    pub fn goods(&self) -> usize {
        self.goods
    }

    pub fn agents(&self) -> usize {
        self.agents
    }

    pub fn prices(&self) -> &[i64] {
        &self.prices
    }
}

#[cfg(test)]
mod exact_commodity_tests {
    use super::*;

    #[test]
    fn two_agent_swap_clears_and_meets_walras() {
        let market = ClearedCommodityMarket::certify(2, &[1, 2], &[2, -1, -2, 1]).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(market.agents(), 2);
        assert_eq!(market.goods(), 2);
    }

    #[test]
    fn uncleared_good_is_refused() {
        assert!(matches!(
            ClearedCommodityMarket::certify(1, &[1], &[1, -2]),
            Err(CommodityError::NotCleared { .. })
        ));
    }
}
