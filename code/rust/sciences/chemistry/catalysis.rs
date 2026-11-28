//! `catalysis` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_95d61965;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_95d61965<T> = std::result::Result<T, BoundaryError_95d61965>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `catalysis` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Catalysis {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Catalysis {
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
        let x = Catalysis::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Catalysis::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Michaelis–Menten velocity `Vmax * S / (Km + S)` in lowest terms.
/// `Catalysis::degree` is the substrate count `S`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MichaelisMentenWitness {
    vmax: u64,
    substrate: u64,
    km: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MichaelisMentenError {
    DegreeMismatch { degree: usize, substrate: u64 },
    ZeroDenominator,
    Overflow,
}

// Origin: code/rust/src/sciences/chemistry/src/catalysis.rs
// Claim: urn:omega:crates_rs:omega-chemistry:catalysis:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for MichaelisMentenError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for MichaelisMentenError {}



impl MichaelisMentenWitness {
    pub fn try_for_catalysis(
        catalysis: &Catalysis,
        vmax: u64,
        km: u64,
    ) -> Result<Self, MichaelisMentenError> {
        let substrate = u64::try_from(catalysis.degree).map_err(|_| MichaelisMentenError::Overflow)?;
        let denominator = km.checked_add(substrate).ok_or(MichaelisMentenError::Overflow)?;
        if denominator == 0 {
            return Err(MichaelisMentenError::ZeroDenominator);
        }
        Ok(Self { vmax, substrate, km })
    }

    pub fn velocity(&self) -> Result<(u64, u64), MichaelisMentenError> {
        let numerator = self.vmax.checked_mul(self.substrate).ok_or(MichaelisMentenError::Overflow)?;
        let denominator = self.km.checked_add(self.substrate).ok_or(MichaelisMentenError::Overflow)?;
        if denominator == 0 {
            return Err(MichaelisMentenError::ZeroDenominator);
        }
        let divisor = engine_number_theory::rational::gcd_u64(numerator, denominator).max(1);
        Ok((
            numerator.checked_div(divisor).ok_or(MichaelisMentenError::Overflow)?,
            denominator.checked_div(divisor).ok_or(MichaelisMentenError::Overflow)?,
        ))
    }
}

#[cfg(test)]
mod math_ownership_unsigned_gcd {
    use super::*;

    #[test]
    fn canonical_gcd_preserves_reduction_and_domain_guards() {
        let catalyst = Catalysis::new(6, "reaction");
        assert_eq!(MichaelisMentenWitness::try_for_catalysis(&catalyst, 10, 4).unwrap().velocity(), Ok((6, 1)));
        assert_eq!(MichaelisMentenWitness::try_for_catalysis(&catalyst, 0, 4).unwrap().velocity(), Ok((0, 1)));
        assert!(matches!(MichaelisMentenWitness::try_for_catalysis(&Catalysis::new(0, "empty"), 1, 0), Err(MichaelisMentenError::ZeroDenominator)));
    }
}
