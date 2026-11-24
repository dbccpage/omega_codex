//! `metabolic_network` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_a8a913c4;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_a8a913c4<T> = std::result::Result<T, BoundaryError_a8a913c4>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `metabolic_network` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MetabolicNetwork {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl MetabolicNetwork {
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

// Origin: code/rust/src/sciences/biology/src/metabolic_network.rs
// Claim: urn:omega:crates_rs:omega-biology:metabolic-network:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = MetabolicNetwork::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(MetabolicNetwork::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Integer steady flux together with a left-null conservation law of the stoichiometry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SteadyConservation {
    species: usize,
    reactions: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MetabolicError {
    Shape,
    NotSteady { species: usize, residual: i128 },
    NotConserved { reaction: usize, residual: i128 },
    Overflow,
}

impl std::fmt::Display for MetabolicError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Shape => write!(f, "stoichiometry, flux, and conservation have incompatible shapes"),
            Self::NotSteady { species, residual } => {
                write!(f, "species {species} residual is {residual}")
            }
            Self::NotConserved { reaction, residual } => {
                write!(f, "reaction {reaction} is not conserved: {residual}")
            }
            Self::Overflow => write!(f, "checked stoichiometry overflow"),
        }
    }
}

impl std::error::Error for MetabolicError {}

fn check_steady_rows(
    species: usize,
    reactions: usize,
    stoichiometry: &[i64],
    flux: &[i64],
) -> Result<(), MetabolicError> {
    for row in 0..species {
        let mut residual = 0i128;
        for col in 0..reactions {
            let s = i128::from(*stoichiometry.get(row * reactions + col).ok_or(MetabolicError::Shape)?);
            let v = i128::from(*flux.get(col).ok_or(MetabolicError::Shape)?);
            residual = residual
                .checked_add(s.checked_mul(v).ok_or(MetabolicError::Overflow)?)
                .ok_or(MetabolicError::Overflow)?;
        }
        if residual != 0 {
            return Err(MetabolicError::NotSteady { species: row, residual });
        }
    }
    Ok(())
}

fn check_conserved_cols(
    species: usize,
    reactions: usize,
    stoichiometry: &[i64],
    conservation: &[i64],
) -> Result<(), MetabolicError> {
    for col in 0..reactions {
        let mut residual = 0i128;
        for row in 0..species {
            let c = i128::from(*conservation.get(row).ok_or(MetabolicError::Shape)?);
            let s = i128::from(*stoichiometry.get(row * reactions + col).ok_or(MetabolicError::Shape)?);
            residual = residual
                .checked_add(c.checked_mul(s).ok_or(MetabolicError::Overflow)?)
                .ok_or(MetabolicError::Overflow)?;
        }
        if residual != 0 {
            return Err(MetabolicError::NotConserved { reaction: col, residual });
        }
    }
    Ok(())
}

impl SteadyConservation {
    pub fn certify(
        species: usize,
        reactions: usize,
        stoichiometry: &[i64],
        flux: &[i64],
        conservation: &[i64],
    ) -> Result<Self, MetabolicError> {
        let cells = species.checked_mul(reactions).ok_or(MetabolicError::Overflow)?;
        if species == 0 || reactions == 0 || stoichiometry.len() != cells || flux.len() != reactions || conservation.len() != species {
            return Err(MetabolicError::Shape);
        }
        check_steady_rows(species, reactions, stoichiometry, flux)?;
        check_conserved_cols(species, reactions, stoichiometry, conservation)?;
        Ok(Self { species, reactions })
    }

    pub fn species(&self) -> usize {
        self.species
    }

    pub fn reactions(&self) -> usize {
        self.reactions
    }
}

#[cfg(test)]
mod exact_metabolic_tests {
    use super::*;

    #[test]
    fn zero_flux_is_steady_for_a_mass_conserving_column() {
        let law = SteadyConservation::certify(2, 1, &[-1, 1], &[0], &[1, 1]).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(law.species(), 2);
        assert_eq!(law.reactions(), 1);
    }

    #[test]
    fn a_nonzero_conversion_is_not_steady() {
        assert!(matches!(
            SteadyConservation::certify(2, 1, &[-1, 1], &[2], &[1, 1]),
            Err(MetabolicError::NotSteady { .. })
        ));
    }
}
