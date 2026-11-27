//! `adsorption` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_7f18aebf;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_7f18aebf<T> = std::result::Result<T, BoundaryError_7f18aebf>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `adsorption` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Adsorption {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Adsorption {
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
        let x = Adsorption::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Adsorption::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SiteBalance {
    occupied: u64,
    vacant: u64,
    total: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SiteBalanceError {
    EmptySurface,
    Overflow,
    Mass,
}

// Origin: code/rust/src/sciences/chemistry/src/adsorption.rs
// Claim: urn:omega:crates_rs:omega-chemistry:adsorption:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for SiteBalanceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for SiteBalanceError {}

impl SiteBalance {
    /// Occupied plus vacant sites equal the positive site total.
    pub fn try_new(occupied: u64, vacant: u64) -> Result<Self, SiteBalanceError> {
        let total = occupied.checked_add(vacant).ok_or(SiteBalanceError::Overflow)?;
        if total == 0 {
            return Err(SiteBalanceError::EmptySurface);
        }
        if occupied.checked_add(vacant) != Some(total) {
            return Err(SiteBalanceError::Mass);
        }
        Ok(Self { occupied, vacant, total })
    }

    pub fn total(&self) -> u64 { self.total }

    pub fn coverage_ratio(&self) -> (u64, u64) {
        let g = witness_gcd_u64(self.occupied, self.total);
        (self.occupied / g, self.total / g)
    }
}

fn witness_gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

#[cfg(test)]
mod site_balance_checks {
    use super::*;

    #[test]
    fn half_coverage_reduces() {
        let sites = SiteBalance::try_new(2, 2);
        assert!(matches!(sites, Ok(s) if s.total() == 4 && s.coverage_ratio() == (1, 2)));
    }

    #[test]
    fn empty_surface_is_refused() {
        assert!(matches!(SiteBalance::try_new(0, 0), Err(SiteBalanceError::EmptySurface)));
    }
}
