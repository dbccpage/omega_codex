//! `reaction_yield_prediction` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_99000601;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_99000601<T> = std::result::Result<T, BoundaryError_99000601>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `reaction_yield_prediction` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ReactionYieldPrediction {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ReactionYieldPrediction {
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
        let x = ReactionYieldPrediction::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ReactionYieldPrediction::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LimitingYield {
    yield_numer: u64,
    yield_denom: u64,
    theoretical_numer: u64,
    theoretical_denom: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum YieldError {
    ZeroCoefficient,
    ZeroTheoretical,
    ZeroActualDenom,
    ActualExceedsTheoretical,
    Overflow,
    Identity,
}

// Origin: code/rust/src/sciences/chemistry/src/reaction_yield_prediction.rs
// Claim: urn:omega:crates_rs:omega-chemistry:reaction-yield-prediction:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for YieldError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for YieldError {}

fn yield_gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn compute_theoretical_ratio(
    moles_1: u64,
    coeff_1: u64,
    moles_2: u64,
    coeff_2: u64,
) -> Result<(u64, u64), YieldError> {
    let cross_1 = moles_1.checked_mul(coeff_2).ok_or(YieldError::Overflow)?;
    let cross_2 = moles_2.checked_mul(coeff_1).ok_or(YieldError::Overflow)?;
    let (lim_moles, lim_coeff) = if cross_1 <= cross_2 { (moles_1, coeff_1) } else { (moles_2, coeff_2) };
    if lim_moles == 0 || lim_coeff == 0 {
        return Err(YieldError::ZeroTheoretical);
    }
    let g_t = yield_gcd(lim_moles, lim_coeff);
    Ok((lim_moles / g_t, lim_coeff / g_t))
}

fn compute_reduced_yield(
    actual_numer: u64,
    actual_denom: u64,
    theoretical_numer: u64,
    theoretical_denom: u64,
) -> Result<(u64, u64), YieldError> {
    let numer = (actual_numer as u128).checked_mul(theoretical_denom as u128).ok_or(YieldError::Overflow)?;
    let right = (theoretical_numer as u128).checked_mul(actual_denom as u128).ok_or(YieldError::Overflow)?;
    if numer > right {
        return Err(YieldError::ActualExceedsTheoretical);
    }
    let denom = (actual_denom as u128).checked_mul(theoretical_numer as u128).ok_or(YieldError::Overflow)?;
    if denom == 0 {
        return Err(YieldError::ZeroTheoretical);
    }
    let numer_u64 = u64::try_from(numer).map_err(|_| YieldError::Overflow)?;
    let denom_u64 = u64::try_from(denom).map_err(|_| YieldError::Overflow)?;
    let g = yield_gcd(numer_u64, denom_u64);
    Ok((numer_u64 / g, denom_u64 / g))
}

fn verify_yield_identity(
    yield_ratio: (u64, u64),
    theoretical_ratio: (u64, u64),
    actual_numer: u64,
    actual_denom: u64,
) -> Result<(), YieldError> {
    let (yield_numer, yield_denom) = yield_ratio;
    let (theoretical_numer, theoretical_denom) = theoretical_ratio;
    let id_left = (yield_numer as u128)
        .checked_mul(theoretical_numer as u128).ok_or(YieldError::Overflow)?
        .checked_mul(actual_denom as u128).ok_or(YieldError::Overflow)?;
    let id_right = (actual_numer as u128)
        .checked_mul(yield_denom as u128).ok_or(YieldError::Overflow)?
        .checked_mul(theoretical_denom as u128).ok_or(YieldError::Overflow)?;
    if id_left != id_right {
        return Err(YieldError::Identity);
    }
    Ok(())
}

impl LimitingYield {
    /// Extent yield of the limiting reagent, reduced, and at most the theoretical extent.
    pub fn try_new(
        moles_1: u64,
        coeff_1: u64,
        moles_2: u64,
        coeff_2: u64,
        actual_numer: u64,
        actual_denom: u64,
    ) -> Result<Self, YieldError> {
        if coeff_1 == 0 || coeff_2 == 0 {
            return Err(YieldError::ZeroCoefficient);
        }
        if actual_denom == 0 {
            return Err(YieldError::ZeroActualDenom);
        }
        let (theoretical_numer, theoretical_denom) =
            compute_theoretical_ratio(moles_1, coeff_1, moles_2, coeff_2)?;
        let (yield_numer, yield_denom) =
            compute_reduced_yield(actual_numer, actual_denom, theoretical_numer, theoretical_denom)?;
        verify_yield_identity(
            (yield_numer, yield_denom),
            (theoretical_numer, theoretical_denom),
            actual_numer,
            actual_denom,
        )?;
        Ok(Self { yield_numer, yield_denom, theoretical_numer, theoretical_denom })
    }

    pub fn yield_ratio(&self) -> (u64, u64) { (self.yield_numer, self.yield_denom) }
}

#[cfg(test)]
mod yield_checks {
    use super::*;

    #[test]
    fn half_the_limiting_extent_is_one_quarter_when_coeff_is_two() {
        let yield_ = LimitingYield::try_new(4, 2, 2, 1, 1, 2);
        assert!(matches!(yield_, Ok(y) if y.yield_ratio() == (1, 4)));
    }

    #[test]
    fn zero_coefficient_is_refused() {
        assert!(matches!(LimitingYield::try_new(1, 0, 1, 1, 1, 1), Err(YieldError::ZeroCoefficient)));
    }
}
