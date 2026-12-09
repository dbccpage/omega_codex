//! `inequality` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_198737a3;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_198737a3<T> = std::result::Result<T, BoundaryError_198737a3>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `inequality` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Inequality {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Inequality {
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
        let x = Inequality::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Inequality::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: omega_engine/crates_rs/omega_economics/src/inequality.rs
// Claim: urn:omega:economics:inequality:gini-numerator:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GiniNumerator {
    incomes: Vec<u64>,
    pairwise: u128,
    weighted: u128,
    denominator: u128,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GiniNumeratorError {
    EmptyLabel,
    DegreeMismatch { degree: usize, incomes: usize },
    ZeroIncome,
    Overflow,
    FormulasDisagree { pairwise: u128, weighted: u128 },
}

// Origin: omega_engine/crates_rs/omega_economics/src/inequality.rs
// Claim: urn:omega:crates_rs:omega-economics:inequality:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for GiniNumeratorError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for GiniNumeratorError {}

fn gini_rank_coeff(offset: usize, len: usize) -> Result<i128, GiniNumeratorError> {
    let index = i128::try_from(offset)
        .map_err(|_| GiniNumeratorError::Overflow)?
        .checked_add(1)
        .ok_or(GiniNumeratorError::Overflow)?;
    let width = i128::try_from(len).map_err(|_| GiniNumeratorError::Overflow)?;
    index
        .checked_mul(2)
        .and_then(|v| v.checked_sub(width))
        .and_then(|v| v.checked_sub(1))
        .ok_or(GiniNumeratorError::Overflow)
}

fn gini_weighted_totals(sorted: &[u128]) -> Result<(u128, u128), GiniNumeratorError> {
    let mut sum_income = 0u128;
    let mut weighted_i = 0i128;
    for (offset, &income) in sorted.iter().enumerate() {
        sum_income = sum_income.checked_add(income).ok_or(GiniNumeratorError::Overflow)?;
        let coeff = gini_rank_coeff(offset, sorted.len())?;
        let income_i = i128::try_from(income).map_err(|_| GiniNumeratorError::Overflow)?;
        let term = coeff.checked_mul(income_i).ok_or(GiniNumeratorError::Overflow)?;
        weighted_i = weighted_i.checked_add(term).ok_or(GiniNumeratorError::Overflow)?;
    }
    if sum_income == 0 {
        return Err(GiniNumeratorError::ZeroIncome);
    }
    let weighted = u128::try_from(weighted_i).map_err(|_| GiniNumeratorError::Overflow)?;
    Ok((sum_income, weighted))
}

fn gini_pairwise_sum(sorted: &[u128]) -> Result<u128, GiniNumeratorError> {
    let mut pairwise = 0u128;
    for (left, earlier) in sorted.iter().enumerate() {
        for later in sorted.iter().skip(left + 1) {
            let diff = later.checked_sub(*earlier).ok_or(GiniNumeratorError::Overflow)?;
            pairwise = pairwise.checked_add(diff).ok_or(GiniNumeratorError::Overflow)?;
        }
    }
    Ok(pairwise)
}

fn gini_parts(incomes: &[u64]) -> Result<(u128, u128, u128), GiniNumeratorError> {
    let mut sorted: Vec<u128> = incomes.iter().copied().map(u128::from).collect();
    sorted.sort_unstable();
    let n = u128::try_from(sorted.len()).map_err(|_| GiniNumeratorError::Overflow)?;
    let (sum_income, weighted) = gini_weighted_totals(&sorted)?;
    let pairwise = gini_pairwise_sum(&sorted)?;
    if pairwise != weighted {
        return Err(GiniNumeratorError::FormulasDisagree { pairwise, weighted });
    }
    let denominator = n.checked_mul(sum_income).ok_or(GiniNumeratorError::Overflow)?;
    Ok((pairwise, weighted, denominator))
}

impl GiniNumerator {
    pub fn try_from_carrier(carrier: &Inequality, incomes: &[u64]) -> Result<Self, GiniNumeratorError> {
        if carrier.label.is_empty() {
            return Err(GiniNumeratorError::EmptyLabel);
        }
        if carrier.degree != incomes.len() {
            return Err(GiniNumeratorError::DegreeMismatch { degree: carrier.degree, incomes: incomes.len() });
        }
        let (pairwise, weighted, denominator) = gini_parts(incomes)?;
        Ok(Self { incomes: incomes.to_vec(), pairwise, weighted, denominator })
    }

    pub fn numerator(&self) -> u128 { self.pairwise }
    pub fn denominator(&self) -> u128 { self.denominator }
    pub fn formulas_agree(&self) -> bool { self.pairwise == self.weighted }
}

#[cfg(test)]
mod gini_numerator_tests {
    use super::*;

    #[test]
    fn two_formulas_agree_for_sorted_incomes() {
        let carrier = Inequality::new(3, "incomes");
        let gini = GiniNumerator::try_from_carrier(&carrier, &[1, 2, 3]);
        assert!(matches!(gini, Ok(ref g) if g.numerator() == 4 && g.denominator() == 18 && g.formulas_agree()));
    }

    #[test]
    fn refuses_a_zero_total() {
        let carrier = Inequality::new(2, "incomes");
        let gini = GiniNumerator::try_from_carrier(&carrier, &[0, 0]);
        assert!(matches!(gini, Err(GiniNumeratorError::ZeroIncome)));
    }
}
