//! `omega_economics` — best-effort dual-face domain crate.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None. Not a certified model.

pub mod adverse_selection;
pub mod agent;
pub mod arbitrage;
pub mod arrow_impossibility;
pub mod auction_design;
pub mod bargaining;
pub mod black_scholes;
pub mod business_cycle;
pub mod capm;
pub mod carbon_market;
pub mod cge_model;
pub mod choice_bundle;
pub mod commodity_space;
pub mod contract_theory;
pub mod cooperative_game;
pub mod core;
pub mod demand;
pub mod demographic_economics;
pub mod development_economics;
pub mod dsge_model;
pub mod environmental_economics;
pub mod equilibrium;
pub mod extensive_form_game;
pub mod externality;
pub mod factor_model;
pub mod financial_market;
pub mod fiscal_policy;
pub mod game;
pub mod gravity_model;
pub mod growth_model;
pub mod heckscher_ohlin;
pub mod inequality;
pub mod information_economics;
pub mod input_output_analysis;
pub mod input_output_model;
pub mod international_trade;
pub mod macroeconomics;
pub mod market;
pub mod mechanism_design;
pub mod monetary_policy;
pub mod moral_hazard;
pub mod nash_equilibrium;
pub mod network_economics;
pub mod pareto_efficiency;
pub mod portfolio_theory;
pub mod poverty_measure;
pub mod preference_relation;
pub mod principal_agent;
pub mod public_good;
pub mod ricardian_model;
pub mod risk_measure;
pub mod shapley_value;
pub mod signalling;
pub mod social_choice;
pub mod strategy_profile;
pub mod supply;
pub mod sustainability;
pub mod utility_function;
pub mod voting_system;
pub mod walrasian_auction;
pub mod welfare_theorem;
pub mod yield_curve;

/// Goods-market row: budget exhaustion, quantity clearing, and the fiscal deficit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct GoodsMarketClearing {
    expenditure: u64,
    demanded: u64,
    supplied: i64,
    deficit: u64,
}

/// Refusal of a joint household, supply, and government clearing check.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClearingError {
    Budget(demand::BudgetError),
    Supply(supply::SupplyIdentityError),
    Fiscal(fiscal_policy::GovernmentBudgetError),
    QuantityOverflow,
    SuppliedNegative,
    QuantityMismatch { demanded: u64, supplied: i64 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/lib.rs
// Claim: urn:omega:crates_rs:omega-economics:lib:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ClearingError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ClearingError {}

impl GoodsMarketClearing {
    /// Clear the goods market when demanded quantity equals quantity supplied.
    pub fn certify(
        prices: &[u64],
        quantities: &[u64],
        income: u64,
        produced: i64,
        inventory_change: i64,
        supplied: i64,
        spending: u64,
        taxes: u64,
        borrowing: u64,
    ) -> Result<Self, ClearingError> {
        let budget = demand::BudgetLine::try_new(prices, quantities, income).map_err(ClearingError::Budget)?;
        let flow = supply::SupplyIdentity::try_new(produced, inventory_change, supplied)
            .map_err(ClearingError::Supply)?;
        let fiscal = fiscal_policy::GovernmentBudget::try_new(spending, taxes, borrowing)
            .map_err(ClearingError::Fiscal)?;
        let deficit = fiscal.deficit().map_err(ClearingError::Fiscal)?;
        let mut demanded = 0u64;
        for quantity in quantities {
            demanded = demanded.checked_add(*quantity).ok_or(ClearingError::QuantityOverflow)?;
        }
        let supplied_exact = flow.supplied();
        let supplied_units = u64::try_from(supplied_exact).map_err(|_| ClearingError::SuppliedNegative)?;
        if demanded != supplied_units {
            return Err(ClearingError::QuantityMismatch {
                demanded,
                supplied: supplied_exact,
            });
        }
        Ok(Self {
            expenditure: budget.expenditure(),
            demanded,
            supplied: supplied_exact,
            deficit,
        })
    }

    /// Household expenditure admitted by the budget line.
    pub fn expenditure(self) -> u64 {
        self.expenditure
    }

    /// Sum of demanded quantities.
    pub fn demanded(self) -> u64 {
        self.demanded
    }

    /// Quantity supplied by the flow identity.
    pub fn supplied(self) -> i64 {
        self.supplied
    }

    /// Government deficit, equal to borrowing when the budget balances.
    pub fn deficit(self) -> u64 {
        self.deficit
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod goods_market_clearing_checks {
    use super::{demand::BudgetError, ClearingError, GoodsMarketClearing};

    #[test]
    fn demanded_quantity_equals_supplied_quantity() {
        let row = GoodsMarketClearing::certify(&[2, 4], &[2, 2], 12, 6, 2, 4, 10, 7, 3);
        assert_eq!(
            row.map(|clearing| (
                clearing.expenditure(),
                clearing.demanded(),
                clearing.supplied(),
                clearing.deficit()
            )),
            Ok((12, 4, 4, 3))
        );
        assert!(matches!(
            GoodsMarketClearing::certify(&[2, 4], &[2, 2], 12, 10, 0, 10, 10, 7, 3),
            Err(ClearingError::QuantityMismatch {
                demanded: 4,
                supplied: 10
            })
        ));
        assert!(matches!(
            GoodsMarketClearing::certify(&[2, 4], &[2, 2], 11, 6, 2, 4, 10, 7, 3),
            Err(ClearingError::Budget(BudgetError::NotExhausted {
                expenditure: 12,
                income: 11
            }))
        ));
    }
}
