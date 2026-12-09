//! `sustainability` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_30daddfa;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_30daddfa<T> = std::result::Result<T, BoundaryError_30daddfa>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `sustainability` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Sustainability {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Sustainability {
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
        let x = Sustainability::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Sustainability::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StockError {
    Shape,
    OverExtraction { period: usize },
    Overshoot { period: usize },
    NotConserved { expected: u64, actual: u64 },
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/sustainability.rs
// Claim: urn:omega:crates_rs:omega-economics:sustainability:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for StockError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for StockError {}

/// Renewable footprint stays inside biocapacity, and nonrenewable extraction
/// conserves `final + extracted = initial`. Carrier degree is the period count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StockFlow {
    initial: u64,
    final_stock: u64,
    extracted: u64,
}

fn validate_stock_shape(
    periods: usize,
    extraction: &[u64],
    biocapacity: &[u64],
    footprint: &[u64],
) -> Result<(), StockError> {
    if periods == 0 || extraction.len() != periods {
        return Err(StockError::Shape);
    }
    if biocapacity.len() != periods || footprint.len() != periods {
        return Err(StockError::Shape);
    }
    Ok(())
}

fn step_stock_period(
    period: usize,
    stock: u64,
    extracted: u64,
    draw: u64,
    capacity: u64,
    used: u64,
) -> Result<(u64, u64), StockError> {
    if draw > stock {
        return Err(StockError::OverExtraction { period });
    }
    if used > capacity {
        return Err(StockError::Overshoot { period });
    }
    let next_stock = stock.checked_sub(draw).ok_or(StockError::Overflow)?;
    let next_extracted = extracted.checked_add(draw).ok_or(StockError::Overflow)?;
    Ok((next_stock, next_extracted))
}

impl StockFlow {
    pub fn try_from_carrier(
        carrier: &Sustainability,
        initial: u64,
        extraction: &[u64],
        biocapacity: &[u64],
        footprint: &[u64],
    ) -> Result<Self, StockError> {
        let periods = carrier.degree;
        validate_stock_shape(periods, extraction, biocapacity, footprint)?;
        let mut stock = initial;
        let mut extracted = 0u64;
        for period in 0..periods {
            (stock, extracted) = step_stock_period(
                period,
                stock,
                extracted,
                extraction[period],
                biocapacity[period],
                footprint[period],
            )?;
        }
        let conserved = stock.checked_add(extracted).ok_or(StockError::Overflow)?;
        if conserved != initial {
            return Err(StockError::NotConserved { expected: initial, actual: conserved });
        }
        Ok(Self { initial, final_stock: stock, extracted })
    }

    pub fn initial(&self) -> u64 { self.initial }
    pub fn final_stock(&self) -> u64 { self.final_stock }
    pub fn extracted(&self) -> u64 { self.extracted }
}

#[cfg(test)]
mod stock_tests {
    use super::*;

    #[test]
    fn extraction_plus_remainder_returns_the_initial_stock() {
        let carrier = Sustainability::new(2, "stock");
        let flow = StockFlow::try_from_carrier(&carrier, 5, &[2, 1], &[3, 3], &[2, 1]);
        assert!(matches!(flow, Ok(ref flow) if flow.final_stock() == 2 && flow.extracted() == 3));
    }

    #[test]
    fn footprint_above_biocapacity_is_refused() {
        let carrier = Sustainability::new(1, "stock");
        let flow = StockFlow::try_from_carrier(&carrier, 5, &[1], &[1], &[2]);
        assert!(matches!(flow, Err(StockError::Overshoot { period: 0 })));
    }
}
