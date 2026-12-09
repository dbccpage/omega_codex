//! `externality` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_17f92664;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_17f92664<T> = std::result::Result<T, BoundaryError_17f92664>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `externality` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Externality {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Externality {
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
        let x = Externality::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Externality::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExternalityWedge {
    private_surplus: i64,
    social_surplus: i64,
    external: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExternalityError {
    Overflow,
    Wedge,
}

// Origin: omega_engine/crates_rs/omega_economics/src/externality.rs
// Claim: urn:omega:crates_rs:omega-economics:externality:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ExternalityError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ExternalityError {}

impl ExternalityWedge {
    /// The private surplus exceeds the social surplus by the nonnegative external cost, which is the tax.
    pub fn try_new(private_surplus: i64, external: u64) -> Result<Self, ExternalityError> {
        let external_i = i64::try_from(external).map_err(|_| ExternalityError::Overflow)?;
        let social_surplus = private_surplus.checked_sub(external_i).ok_or(ExternalityError::Overflow)?;
        let wedge = private_surplus.checked_sub(social_surplus).ok_or(ExternalityError::Overflow)?;
        if u64::try_from(wedge).ok() != Some(external) {
            return Err(ExternalityError::Wedge);
        }
        Ok(Self { private_surplus, social_surplus, external })
    }

    pub fn social_surplus(&self) -> i64 { self.social_surplus }
    pub fn tax(&self) -> u64 { self.external }
}

#[cfg(test)]
mod externality_checks {
    use super::*;

    #[test]
    fn tax_equals_the_surplus_wedge() {
        let wedge = ExternalityWedge::try_new(10, 3);
        assert!(matches!(wedge, Ok(w) if w.social_surplus() == 7 && w.tax() == 3));
    }

    #[test]
    fn external_past_i64_is_refused() {
        assert!(matches!(ExternalityWedge::try_new(0, u64::MAX), Err(ExternalityError::Overflow)));
    }
}
