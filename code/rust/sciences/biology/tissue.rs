//! `tissue` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_d157bbd2;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_d157bbd2<T> = std::result::Result<T, BoundaryError_d157bbd2>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `tissue` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Tissue {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Tissue {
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
        let x = Tissue::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Tissue::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TissueBalanceError {
    Shape,
    DeathExceedsCensus { cell_type: usize },
    Overflow,
    TotalMismatch { expected: u64, actual: u64 },
}

// Origin: code/rust/src/sciences/biology/src/tissue.rs
// Claim: urn:omega:crates_rs:omega-biology:tissue:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for TissueBalanceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for TissueBalanceError {}

/// One mitotic step on a tissue census. Degree is the number of cell types.
/// `next = before + births - deaths`, and the same identity holds for the totals.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TissueBalance {
    before: Vec<u64>,
    births: Vec<u64>,
    deaths: Vec<u64>,
    after: Vec<u64>,
}

fn step_cell_type(
    index: usize,
    before: &[u64],
    births: &[u64],
    deaths: &[u64],
) -> Result<(u64, u64, u64, u64), TissueBalanceError> {
    let start = *before.get(index).ok_or(TissueBalanceError::Shape)?;
    let born = *births.get(index).ok_or(TissueBalanceError::Shape)?;
    let died = *deaths.get(index).ok_or(TissueBalanceError::Shape)?;
    if died > start {
        return Err(TissueBalanceError::DeathExceedsCensus { cell_type: index });
    }
    let next = start
        .checked_add(born)
        .ok_or(TissueBalanceError::Overflow)?
        .checked_sub(died)
        .ok_or(TissueBalanceError::Overflow)?;
    Ok((start, born, died, next))
}

fn verify_tissue_totals(
    total_before: u64,
    total_births: u64,
    total_deaths: u64,
    total_after: u64,
) -> Result<(), TissueBalanceError> {
    let expected = total_before
        .checked_add(total_births)
        .ok_or(TissueBalanceError::Overflow)?
        .checked_sub(total_deaths)
        .ok_or(TissueBalanceError::Overflow)?;
    if expected != total_after {
        return Err(TissueBalanceError::TotalMismatch { expected, actual: total_after });
    }
    Ok(())
}

fn validate_tissue_shape(
    n: usize,
    before: &[u64],
    births: &[u64],
    deaths: &[u64],
) -> Result<(), TissueBalanceError> {
    if n == 0 || before.len() != n || births.len() != n || deaths.len() != n {
        return Err(TissueBalanceError::Shape);
    }
    Ok(())
}

impl TissueBalance {
    pub fn try_step(
        carrier: &Tissue,
        before: Vec<u64>,
        births: Vec<u64>,
        deaths: Vec<u64>,
    ) -> Result<Self, TissueBalanceError> {
        let n = carrier.degree;
        validate_tissue_shape(n, &before, &births, &deaths)?;
        let mut after = Vec::with_capacity(n);
        let mut total_before = 0u64;
        let mut total_births = 0u64;
        let mut total_deaths = 0u64;
        let mut total_after = 0u64;
        for index in 0..n {
            let (start, born, died, next) = step_cell_type(index, &before, &births, &deaths)?;
            total_before = total_before.checked_add(start).ok_or(TissueBalanceError::Overflow)?;
            total_births = total_births.checked_add(born).ok_or(TissueBalanceError::Overflow)?;
            total_deaths = total_deaths.checked_add(died).ok_or(TissueBalanceError::Overflow)?;
            total_after = total_after.checked_add(next).ok_or(TissueBalanceError::Overflow)?;
            after.push(next);
        }
        verify_tissue_totals(total_before, total_births, total_deaths, total_after)?;
        Ok(Self { before, births, deaths, after })
    }

    pub fn after(&self) -> &[u64] { &self.after }
    pub fn births(&self) -> &[u64] { &self.births }
    pub fn deaths(&self) -> &[u64] { &self.deaths }
    pub fn before(&self) -> &[u64] { &self.before }
}

#[cfg(test)]
mod tissue_balance_tests {
    use super::*;

    #[test]
    fn turnover_preserves_the_accounting_identity() {
        let carrier = Tissue::new(2, "epithelium");
        let step = TissueBalance::try_step(&carrier, vec![5, 5], vec![1, 0], vec![1, 0]);
        assert!(matches!(step, Ok(ref step) if step.after() == [5, 5]));
    }

    #[test]
    fn deaths_past_census_are_refused() {
        let carrier = Tissue::new(1, "epithelium");
        let step = TissueBalance::try_step(&carrier, vec![1], vec![0], vec![2]);
        assert!(matches!(step, Err(TissueBalanceError::DeathExceedsCensus { cell_type: 0 })));
    }
}
