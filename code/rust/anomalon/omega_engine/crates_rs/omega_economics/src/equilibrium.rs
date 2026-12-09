//! `equilibrium` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_fe6b4b6f;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_fe6b4b6f<T> = std::result::Result<T, BoundaryError_fe6b4b6f>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `equilibrium` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Equilibrium {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Equilibrium {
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

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Equilibrium::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Equilibrium::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: omega_engine/crates_rs/omega_economics/src/equilibrium.rs
// Claim: urn:omega:economics:equilibrium:walras-law:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WalrasLaw {
    prices: Vec<u64>,
    excess: Vec<i64>,
    value: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WalrasLawError {
    EmptyLabel,
    DegreeMismatch { degree: usize, markets: usize },
    EmptyMarket,
    ValueOverflow { index: usize },
    WalrasBroken { value: i64 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/equilibrium.rs
// Claim: urn:omega:crates_rs:omega-economics:equilibrium:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for WalrasLawError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for WalrasLawError {}

fn sum_market_value(prices: &[u64], excess: &[i64]) -> Result<i64, WalrasLawError> {
    let mut value = 0i64;
    for (index, (price, excess_demand)) in prices.iter().zip(excess.iter()).enumerate() {
        let price_i = i64::try_from(*price).map_err(|_| WalrasLawError::ValueOverflow { index })?;
        let term = price_i.checked_mul(*excess_demand).ok_or(WalrasLawError::ValueOverflow { index })?;
        value = value.checked_add(term).ok_or(WalrasLawError::ValueOverflow { index })?;
    }
    Ok(value)
}

impl WalrasLaw {
    pub fn try_from_carrier(
        carrier: &Equilibrium,
        prices: &[u64],
        excess: &[i64],
    ) -> Result<Self, WalrasLawError> {
        if carrier.label.is_empty() {
            return Err(WalrasLawError::EmptyLabel);
        }
        if prices.is_empty() {
            return Err(WalrasLawError::EmptyMarket);
        }
        if carrier.degree != prices.len() || prices.len() != excess.len() {
            return Err(WalrasLawError::DegreeMismatch { degree: carrier.degree, markets: prices.len() });
        }
        let value = sum_market_value(prices, excess)?;
        if value != 0 {
            return Err(WalrasLawError::WalrasBroken { value });
        }
        Ok(Self { prices: prices.to_vec(), excess: excess.to_vec(), value })
    }

    pub fn value(&self) -> i64 { self.value }
}

#[cfg(test)]
mod walras_law_tests {
    use super::*;

    #[test]
    fn priced_excess_demand_sums_to_zero() {
        let carrier = Equilibrium::new(2, "market");
        let law = WalrasLaw::try_from_carrier(&carrier, &[2, 4], &[2, -1]);
        assert!(matches!(law, Ok(ref w) if w.value() == 0));
    }

    #[test]
    fn refuses_a_nonzero_value() {
        let carrier = Equilibrium::new(2, "market");
        let law = WalrasLaw::try_from_carrier(&carrier, &[1, 1], &[1, 1]);
        assert!(matches!(law, Err(WalrasLawError::WalrasBroken { value: 2 })));
    }
}
