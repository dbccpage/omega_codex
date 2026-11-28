//! `development_economics` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_8c57cd77;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_8c57cd77<T> = std::result::Result<T, BoundaryError_8c57cd77>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `development_economics` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DevelopmentEconomics {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl DevelopmentEconomics {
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
        let x = DevelopmentEconomics::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(DevelopmentEconomics::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Gini coefficient `sum_{i,j} |y_i - y_j| / (2 n sum y)` in lowest terms.
/// `DevelopmentEconomics::degree` is the population.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GiniWitness {
    numerator: u64,
    denominator: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GiniError {
    DegreeMismatch { degree: usize, population: usize },
    EmptyPopulation,
    NegativeIncome,
    ZeroTotalIncome,
    Overflow,
}

// Origin: code/rust/src/sciences/economics/src/development_economics.rs
// Claim: urn:omega:crates_rs:omega-economics:development-economics:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for GiniError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for GiniError {}



fn accumulate_income_pairs(incomes: &[i64]) -> Result<(u64, u64), GiniError> {
    let mut total = 0u64;
    let mut absolute_pairs = 0u64;
    for (index, income) in incomes.iter().enumerate() {
        if *income < 0 {
            return Err(GiniError::NegativeIncome);
        }
        let value = u64::try_from(*income).map_err(|_| GiniError::Overflow)?;
        total = total.checked_add(value).ok_or(GiniError::Overflow)?;
        for other in incomes.iter().skip(index.saturating_add(1)) {
            let other_value = u64::try_from(*other).map_err(|_| GiniError::Overflow)?;
            absolute_pairs = absolute_pairs
                .checked_add(value.abs_diff(other_value))
                .ok_or(GiniError::Overflow)?;
        }
    }
    Ok((total, absolute_pairs))
}

impl GiniWitness {
    pub fn try_for_incomes(
        model: &DevelopmentEconomics,
        incomes: &[i64],
    ) -> Result<Self, GiniError> {
        if incomes.len() != model.degree {
            return Err(GiniError::DegreeMismatch {
                degree: model.degree,
                population: incomes.len(),
            });
        }
        if incomes.is_empty() {
            return Err(GiniError::EmptyPopulation);
        }
        let (total, absolute_pairs) = accumulate_income_pairs(incomes)?;
        if total == 0 {
            return Err(GiniError::ZeroTotalIncome);
        }
        let population = u64::try_from(incomes.len()).map_err(|_| GiniError::Overflow)?;
        let numerator = absolute_pairs.checked_mul(2).ok_or(GiniError::Overflow)?;
        let denominator = population
            .checked_mul(2)
            .and_then(|value| value.checked_mul(total))
            .ok_or(GiniError::Overflow)?;
        let divisor = engine_number_theory::rational::gcd_u64(numerator, denominator).max(1);
        Ok(Self {
            numerator: numerator.checked_div(divisor).ok_or(GiniError::Overflow)?,
            denominator: denominator.checked_div(divisor).ok_or(GiniError::Overflow)?,
        })
    }

    pub fn coefficient(&self) -> (u64, u64) {
        (self.numerator, self.denominator)
    }
}

#[cfg(test)]
mod math_ownership_unsigned_gcd {
    use super::*;

    #[test]
    fn canonical_gcd_preserves_reduction_and_domain_guards() {
        let model = DevelopmentEconomics::new(2, "income");
        assert_eq!(GiniWitness::try_for_incomes(&model, &[0, 10]).unwrap().coefficient(), (1, 2));
        assert_eq!(GiniWitness::try_for_incomes(&model, &[5, 5]).unwrap().coefficient(), (0, 1));
        assert!(matches!(GiniWitness::try_for_incomes(&model, &[0, 0]), Err(GiniError::ZeroTotalIncome)));
    }
}
