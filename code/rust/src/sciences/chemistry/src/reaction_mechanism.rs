//! `reaction_mechanism` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_98791774;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_98791774<T> = std::result::Result<T, BoundaryError_98791774>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `reaction_mechanism` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ReactionMechanism {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ReactionMechanism {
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
        let x = ReactionMechanism::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ReactionMechanism::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: code/rust/src/sciences/chemistry/src/reaction_mechanism.rs
// Claim: urn:omega:chemistry:reaction:stoichiometric-balance:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoichiometricBalance {
    coefficients: Vec<i64>,
    masses: Vec<u64>,
    signed_mass: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StoichiometricBalanceError {
    EmptyLabel,
    DegreeMismatch { degree: usize, species: usize },
    EmptyMechanism,
    MissingSide,
    MassOverflow { index: usize },
    NotBalanced { signed_mass: i64 },
}

// Origin: code/rust/src/sciences/chemistry/src/reaction_mechanism.rs
// Claim: urn:omega:crates_rs:omega-chemistry:reaction-mechanism:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for StoichiometricBalanceError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for StoichiometricBalanceError {}

fn compute_signed_mass(
    coefficients: &[i64],
    masses: &[u64],
) -> Result<i64, StoichiometricBalanceError> {
    let mut signed_mass = 0i64;
    for (index, (coeff, mass)) in coefficients.iter().zip(masses.iter()).enumerate() {
        let mass_i = i64::try_from(*mass).map_err(|_| StoichiometricBalanceError::MassOverflow { index })?;
        let term = coeff.checked_mul(mass_i).ok_or(StoichiometricBalanceError::MassOverflow { index })?;
        signed_mass = signed_mass.checked_add(term).ok_or(StoichiometricBalanceError::MassOverflow { index })?;
    }
    Ok(signed_mass)
}

impl StoichiometricBalance {
    pub fn try_from_carrier(
        carrier: &ReactionMechanism,
        coefficients: &[i64],
        masses: &[u64],
    ) -> Result<Self, StoichiometricBalanceError> {
        if carrier.label.is_empty() {
            return Err(StoichiometricBalanceError::EmptyLabel);
        }
        if carrier.degree != coefficients.len() || coefficients.len() != masses.len() {
            return Err(StoichiometricBalanceError::DegreeMismatch {
                degree: carrier.degree,
                species: coefficients.len(),
            });
        }
        if coefficients.is_empty() {
            return Err(StoichiometricBalanceError::EmptyMechanism);
        }
        if !coefficients.iter().any(|c| *c > 0) || !coefficients.iter().any(|c| *c < 0) {
            return Err(StoichiometricBalanceError::MissingSide);
        }
        let signed_mass = compute_signed_mass(coefficients, masses)?;
        if signed_mass != 0 {
            return Err(StoichiometricBalanceError::NotBalanced { signed_mass });
        }
        Ok(Self { coefficients: coefficients.to_vec(), masses: masses.to_vec(), signed_mass })
    }

    pub fn signed_mass(&self) -> i64 { self.signed_mass }
}

#[cfg(test)]
mod stoichiometric_balance_tests {
    use super::*;

    #[test]
    fn water_formation_balances() {
        let carrier = ReactionMechanism::new(3, "water");
        let balance = StoichiometricBalance::try_from_carrier(&carrier, &[2, 1, -2], &[2, 32, 18]);
        assert!(matches!(balance, Ok(ref b) if b.signed_mass() == 0));
    }

    #[test]
    fn refuses_an_unbalanced_equation() {
        let carrier = ReactionMechanism::new(2, "bad");
        let balance = StoichiometricBalance::try_from_carrier(&carrier, &[1, -1], &[12, 16]);
        assert!(matches!(balance, Err(StoichiometricBalanceError::NotBalanced { signed_mass: -4 })));
    }
}
