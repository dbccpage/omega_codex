//! `choice_bundle` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_6309c1a9;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_6309c1a9<T> = std::result::Result<T, BoundaryError_6309c1a9>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `choice_bundle` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ChoiceBundle {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ChoiceBundle {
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
        let x = ChoiceBundle::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ChoiceBundle::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: omega_engine/crates_rs/omega_economics/src/choice_bundle.rs
// Claim: urn:omega:economics:choice-bundle:pure-exchange:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PureExchange {
    before: Vec<u64>,
    after: Vec<u64>,
    total: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PureExchangeError {
    EmptyLabel,
    DegreeMismatch { degree: usize, goods: usize },
    TotalOverflow,
    NotConserved { before: u64, after: u64 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/choice_bundle.rs
// Claim: urn:omega:crates_rs:omega-economics:choice-bundle:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for PureExchangeError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for PureExchangeError {}

fn total_units(quantities: &[u64]) -> Result<u64, PureExchangeError> {
    let mut total = 0u64;
    for quantity in quantities {
        total = total.checked_add(*quantity).ok_or(PureExchangeError::TotalOverflow)?;
    }
    Ok(total)
}

impl PureExchange {
    pub fn try_from_carrier(
        carrier: &ChoiceBundle,
        before: &[u64],
        after: &[u64],
    ) -> Result<Self, PureExchangeError> {
        if carrier.label.is_empty() {
            return Err(PureExchangeError::EmptyLabel);
        }
        if carrier.degree != before.len() || before.len() != after.len() {
            return Err(PureExchangeError::DegreeMismatch { degree: carrier.degree, goods: before.len() });
        }
        let before_total = total_units(before)?;
        let after_total = total_units(after)?;
        if before_total != after_total {
            return Err(PureExchangeError::NotConserved { before: before_total, after: after_total });
        }
        Ok(Self { before: before.to_vec(), after: after.to_vec(), total: before_total })
    }

    pub fn total(&self) -> u64 { self.total }
}

#[cfg(test)]
mod pure_exchange_tests {
    use super::*;

    #[test]
    fn exchange_preserves_total_units() {
        let carrier = ChoiceBundle::new(2, "trade");
        let exchange = PureExchange::try_from_carrier(&carrier, &[4, 1], &[2, 3]);
        assert!(matches!(exchange, Ok(ref e) if e.total() == 5));
    }

    #[test]
    fn refuses_creation_of_units() {
        let carrier = ChoiceBundle::new(2, "trade");
        let exchange = PureExchange::try_from_carrier(&carrier, &[1, 1], &[2, 2]);
        assert!(matches!(exchange, Err(PureExchangeError::NotConserved { before: 2, after: 4 })));
    }
}
