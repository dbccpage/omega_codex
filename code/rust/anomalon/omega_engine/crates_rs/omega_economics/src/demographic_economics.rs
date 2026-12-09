//! `demographic_economics` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_024f5cfe;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_024f5cfe<T> = std::result::Result<T, BoundaryError_024f5cfe>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `demographic_economics` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DemographicEconomics {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl DemographicEconomics {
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
        let x = DemographicEconomics::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(DemographicEconomics::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LeslieError {
    Shape,
    NotStationary { age: usize },
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/demographic_economics.rs
// Claim: urn:omega:crates_rs:omega-economics:demographic-economics:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for LeslieError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for LeslieError {}

/// Stationary integer Leslie step. Carrier degree is the number of age classes.
/// Births replace age 0, survivors shift forward, and births equal total deaths.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StationaryLeslie {
    population: Vec<u64>,
    births: u64,
    deaths: u64,
}

fn accumulate_leslie_births_and_deaths(
    n: usize,
    population: &[u64],
    fertility: &[u64],
    deaths_by_age: &[u64],
) -> Result<(u64, u64), LeslieError> {
    let mut births = 0u64;
    let mut deaths = 0u64;
    for index in 0..n {
        let pop = *population.get(index).ok_or(LeslieError::Shape)?;
        let rate = *fertility.get(index).ok_or(LeslieError::Shape)?;
        let died = *deaths_by_age.get(index).ok_or(LeslieError::Shape)?;
        if died > pop {
            return Err(LeslieError::NotStationary { age: index });
        }
        births = births.checked_add(pop.checked_mul(rate).ok_or(LeslieError::Overflow)?).ok_or(LeslieError::Overflow)?;
        deaths = deaths.checked_add(died).ok_or(LeslieError::Overflow)?;
    }
    Ok((births, deaths))
}

fn validate_leslie_survivors(
    n: usize,
    population: &[u64],
    deaths_by_age: &[u64],
) -> Result<(), LeslieError> {
    let last = *population.last().ok_or(LeslieError::Shape)?;
    let last_death = *deaths_by_age.last().ok_or(LeslieError::Shape)?;
    if last_death != last {
        return Err(LeslieError::NotStationary { age: n - 1 });
    }
    for age in 0..(n - 1) {
        let survivors = population
            .get(age)
            .copied()
            .ok_or(LeslieError::Shape)?
            .checked_sub(*deaths_by_age.get(age).ok_or(LeslieError::Shape)?)
            .ok_or(LeslieError::Overflow)?;
        if survivors != population.get(age + 1).copied().ok_or(LeslieError::Shape)? {
            return Err(LeslieError::NotStationary { age });
        }
    }
    Ok(())
}

impl StationaryLeslie {
    pub fn try_from_carrier(carrier: &DemographicEconomics, population: Vec<u64>, fertility: Vec<u64>, deaths_by_age: Vec<u64>) -> Result<Self, LeslieError> {
        let n = carrier.degree;
        if n == 0 || population.len() != n || fertility.len() != n || deaths_by_age.len() != n {
            return Err(LeslieError::Shape);
        }
        let (births, deaths) = accumulate_leslie_births_and_deaths(n, &population, &fertility, &deaths_by_age)?;
        let age0 = *population.first().ok_or(LeslieError::Shape)?;
        if births != age0 || births != deaths {
            return Err(LeslieError::NotStationary { age: 0 });
        }
        validate_leslie_survivors(n, &population, &deaths_by_age)?;
        Ok(Self { population, births, deaths })
    }

    pub fn births(&self) -> u64 { self.births }
    pub fn deaths(&self) -> u64 { self.deaths }
    pub fn population(&self) -> &[u64] { &self.population }
}

#[cfg(test)]
mod leslie_tests {
    use super::*;

    #[test]
    fn stationary_population_balances_births_and_deaths() {
        let carrier = DemographicEconomics::new(2, "ages");
        let model = StationaryLeslie::try_from_carrier(&carrier, vec![4, 2], vec![0, 2], vec![2, 2]);
        assert!(matches!(model, Ok(ref model) if model.births() == 4 && model.deaths() == 4));
    }

    #[test]
    fn a_growing_cohort_is_not_stationary() {
        let carrier = DemographicEconomics::new(2, "ages");
        let model = StationaryLeslie::try_from_carrier(&carrier, vec![4, 1], vec![0, 2], vec![2, 1]);
        assert!(matches!(model, Err(LeslieError::NotStationary { .. })));
    }
}
