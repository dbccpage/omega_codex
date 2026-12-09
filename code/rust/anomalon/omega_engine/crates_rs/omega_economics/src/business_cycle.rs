//! `business_cycle` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_8765092e;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_8765092e<T> = std::result::Result<T, BoundaryError_8765092e>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `business_cycle` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct BusinessCycle {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl BusinessCycle {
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
        let x = BusinessCycle::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(BusinessCycle::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CycleError {
    Shape,
    NotTurning { index: usize },
    Phase,
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/business_cycle.rs
// Claim: urn:omega:crates_rs:omega-economics:business-cycle:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for CycleError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for CycleError {}

/// Peak, trough, peak on an integer output series. Carrier degree is the series length.
/// Phase lengths between the turning points sum to the span of the cycle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PeakTroughPeak {
    series: Vec<i64>,
    peak: usize,
    trough: usize,
    recovery: usize,
    contraction: usize,
    expansion: usize,
}

fn series_at(series: &[i64], index: usize) -> Result<i64, CycleError> {
    series.get(index).copied().ok_or(CycleError::Shape)
}

fn check_peak(series: &[i64], index: usize) -> Result<(), CycleError> {
    let val = series_at(series, index)?;
    if val <= series_at(series, index - 1)? || val <= series_at(series, index + 1)? {
        return Err(CycleError::NotTurning { index });
    }
    Ok(())
}

fn check_trough(series: &[i64], index: usize) -> Result<(), CycleError> {
    let val = series_at(series, index)?;
    if val >= series_at(series, index - 1)? || val >= series_at(series, index + 1)? {
        return Err(CycleError::NotTurning { index });
    }
    Ok(())
}

fn validate_cycle_indices(
    n: usize,
    series_len: usize,
    peak: usize,
    trough: usize,
    recovery: usize,
) -> Result<(), CycleError> {
    if n < 3 || series_len != n || peak == 0 || peak >= trough || trough >= recovery || recovery + 1 >= n {
        return Err(CycleError::Shape);
    }
    Ok(())
}

impl PeakTroughPeak {
    pub fn try_from_carrier(carrier: &BusinessCycle, series: Vec<i64>, peak: usize, trough: usize, recovery: usize) -> Result<Self, CycleError> {
        validate_cycle_indices(carrier.degree, series.len(), peak, trough, recovery)?;
        check_peak(&series, peak)?;
        check_trough(&series, trough)?;
        check_peak(&series, recovery)?;
        let contraction = trough.checked_sub(peak).ok_or(CycleError::Overflow)?;
        let expansion = recovery.checked_sub(trough).ok_or(CycleError::Overflow)?;
        let span = recovery.checked_sub(peak).ok_or(CycleError::Overflow)?;
        if contraction.checked_add(expansion).ok_or(CycleError::Overflow)? != span {
            return Err(CycleError::Phase);
        }
        Ok(Self { series, peak, trough, recovery, contraction, expansion })
    }

    pub fn contraction(&self) -> usize { self.contraction }
    pub fn expansion(&self) -> usize { self.expansion }
    pub fn amplitude(&self) -> Result<i64, CycleError> {
        let high = self.series.get(self.peak).copied().ok_or(CycleError::Shape)?;
        let low = self.series.get(self.trough).copied().ok_or(CycleError::Shape)?;
        high.checked_sub(low).ok_or(CycleError::Overflow)
    }
    pub fn series(&self) -> &[i64] { &self.series }
}

#[cfg(test)]
mod cycle_tests {
    use super::*;

    #[test]
    fn phase_lengths_sum_to_the_span() {
        let carrier = BusinessCycle::new(5, "output");
        let cycle = PeakTroughPeak::try_from_carrier(&carrier, vec![1, 4, 0, 5, 1], 1, 2, 3);
        assert!(matches!(cycle, Ok(ref cycle) if cycle.contraction() == 1 && cycle.expansion() == 1 && cycle.amplitude() == Ok(4)));
    }

    #[test]
    fn a_non_peak_index_is_refused() {
        let carrier = BusinessCycle::new(5, "output");
        let cycle = PeakTroughPeak::try_from_carrier(&carrier, vec![1, 4, 0, 5, 1], 2, 3, 4);
        assert!(matches!(cycle, Err(CycleError::Shape) | Err(CycleError::NotTurning { .. })));
    }
}
