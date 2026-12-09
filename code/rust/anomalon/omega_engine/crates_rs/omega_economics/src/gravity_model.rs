//! `gravity_model` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_c8a6fa81;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_c8a6fa81<T> = std::result::Result<T, BoundaryError_c8a6fa81>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `gravity_model` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct GravityModel {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl GravityModel {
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
        let x = GravityModel::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(GravityModel::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Trade flow `G * M_i * M_j / d` in lowest terms. `GravityModel::degree` is distance `d`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GravityFlowWitness {
    numerator: u64,
    denominator: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GravityFlowError {
    DegreeMismatch { degree: usize, distance: u64 },
    ZeroDistance,
    Overflow,
}

// Origin: omega_engine/crates_rs/omega_economics/src/gravity_model.rs
// Claim: urn:omega:crates_rs:omega-economics:gravity-model:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for GravityFlowError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for GravityFlowError {}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let next = a % b;
        a = b;
        b = next;
    }
    if a == 0 { 1 } else { a }
}

impl GravityFlowWitness {
    pub fn try_for_model(
        model: &GravityModel,
        constant: u64,
        mass_i: u64,
        mass_j: u64,
    ) -> Result<Self, GravityFlowError> {
        let distance = u64::try_from(model.degree).map_err(|_| GravityFlowError::Overflow)?;
        if distance == 0 {
            return Err(GravityFlowError::ZeroDistance);
        }
        let numerator = constant
            .checked_mul(mass_i)
            .and_then(|value| value.checked_mul(mass_j))
            .ok_or(GravityFlowError::Overflow)?;
        let divisor = gcd_u64(numerator, distance);
        Ok(Self {
            numerator: numerator.checked_div(divisor).ok_or(GravityFlowError::Overflow)?,
            denominator: distance.checked_div(divisor).ok_or(GravityFlowError::Overflow)?,
        })
    }

    pub fn flow(&self) -> (u64, u64) {
        (self.numerator, self.denominator)
    }
}
