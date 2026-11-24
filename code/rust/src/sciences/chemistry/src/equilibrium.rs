//! `equilibrium` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_dd11d71d;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_dd11d71d<T> = std::result::Result<T, BoundaryError_dd11d71d>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `equilibrium` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Equilibrium {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Equilibrium {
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
        let x = Equilibrium::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Equilibrium::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StoichError {
    Shape,
    NoReactionDirection,
    NegativeCount { species: usize },
    ConservationBroken,
    Overflow,
}

// Origin: code/rust/src/sciences/chemistry/src/equilibrium.rs
// Claim: urn:omega:crates_rs:omega-chemistry:equilibrium:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for StoichError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for StoichError {}

/// Integer reaction extent with a conservation law orthogonal to the stoichiometry.
/// Carrier degree is the species count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MassActionExtent {
    nu: Vec<i64>,
    initial: Vec<u64>,
    extent: u64,
    conservation: Vec<i64>,
    final_counts: Vec<u64>,
}

fn validate_stoich_shape_and_direction(
    n: usize,
    nu: &[i64],
    initial: &[u64],
    conservation: &[i64],
) -> Result<(), StoichError> {
    if n == 0 || nu.len() != n || initial.len() != n || conservation.len() != n {
        return Err(StoichError::Shape);
    }
    if !nu.iter().any(|coef| *coef < 0) || !nu.iter().any(|coef| *coef > 0) {
        return Err(StoichError::NoReactionDirection);
    }
    Ok(())
}

fn verify_stoich_orthogonality(nu: &[i64], conservation: &[i64]) -> Result<(), StoichError> {
    let mut ortho = 0i128;
    for (coef, law) in nu.iter().zip(conservation.iter()) {
        let term = i128::from(*coef).checked_mul(i128::from(*law)).ok_or(StoichError::Overflow)?;
        ortho = ortho.checked_add(term).ok_or(StoichError::Overflow)?;
    }
    if ortho != 0 {
        return Err(StoichError::ConservationBroken);
    }
    Ok(())
}

fn step_species_extent(
    index: usize,
    start_u: u64,
    nu_i: i64,
    extent: u64,
    law_i: i64,
) -> Result<(u64, i128, i128), StoichError> {
    let start = i128::from(start_u);
    let delta = i128::from(nu_i).checked_mul(i128::from(extent)).ok_or(StoichError::Overflow)?;
    let end = start.checked_add(delta).ok_or(StoichError::Overflow)?;
    if end < 0 {
        return Err(StoichError::NegativeCount { species: index });
    }
    let end_u = u64::try_from(end).map_err(|_| StoichError::Overflow)?;
    let law = i128::from(law_i);
    let init_term = law.checked_mul(start).ok_or(StoichError::Overflow)?;
    let final_term = law.checked_mul(i128::from(end_u)).ok_or(StoichError::Overflow)?;
    Ok((end_u, init_term, final_term))
}

fn compute_final_counts(
    n: usize,
    nu: &[i64],
    initial: &[u64],
    extent: u64,
    conservation: &[i64],
) -> Result<Vec<u64>, StoichError> {
    let mut final_counts = Vec::with_capacity(n);
    let mut initial_mass = 0i128;
    let mut final_mass = 0i128;
    for index in 0..n {
        let (end_u, init_term, final_term) = step_species_extent(
            index,
            initial[index],
            nu[index],
            extent,
            conservation[index],
        )?;
        initial_mass = initial_mass.checked_add(init_term).ok_or(StoichError::Overflow)?;
        final_mass = final_mass.checked_add(final_term).ok_or(StoichError::Overflow)?;
        final_counts.push(end_u);
    }
    if initial_mass != final_mass {
        return Err(StoichError::ConservationBroken);
    }
    Ok(final_counts)
}

impl MassActionExtent {
    pub fn try_from_carrier(
        carrier: &Equilibrium,
        nu: Vec<i64>,
        initial: Vec<u64>,
        extent: u64,
        conservation: Vec<i64>,
    ) -> Result<Self, StoichError> {
        let n = carrier.degree;
        validate_stoich_shape_and_direction(n, &nu, &initial, &conservation)?;
        verify_stoich_orthogonality(&nu, &conservation)?;
        let final_counts = compute_final_counts(n, &nu, &initial, extent, &conservation)?;
        Ok(Self { nu, initial, extent, conservation, final_counts })
    }

    pub fn final_counts(&self) -> &[u64] { &self.final_counts }
    pub fn extent(&self) -> u64 { self.extent }
    pub fn nu(&self) -> &[i64] { &self.nu }
    pub fn initial(&self) -> &[u64] { &self.initial }
    pub fn conservation(&self) -> &[i64] { &self.conservation }
}

#[cfg(test)]
mod stoich_tests {
    use super::*;

    #[test]
    fn extent_preserves_a_conservation_law() {
        let carrier = Equilibrium::new(2, "A<=>B");
        let reaction = MassActionExtent::try_from_carrier(&carrier, vec![-1, 1], vec![3, 0], 2, vec![1, 1]);
        assert!(matches!(reaction, Ok(ref reaction) if reaction.final_counts() == [1, 2]));
    }

    #[test]
    fn extent_past_the_reactant_is_refused() {
        let carrier = Equilibrium::new(2, "A<=>B");
        let reaction = MassActionExtent::try_from_carrier(&carrier, vec![-1, 1], vec![1, 0], 2, vec![1, 1]);
        assert!(matches!(reaction, Err(StoichError::NegativeCount { species: 0 })));
    }
}
