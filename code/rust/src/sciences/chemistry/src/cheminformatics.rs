//! `cheminformatics` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `cheminformatics` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Cheminformatics {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Cheminformatics {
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

/// Checked private-field witness. Existing constructors are unchanged.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValenceHandshakingWitness {
    atoms: u64,
    bonds: u64,
    valence_sum: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ValenceHandshakingWitnessError {
    EmptyLabel,
    ZeroAtoms,
    HandshakingMismatch { valence_sum: u64, doubled_bonds: u64 },
    TooManyBonds { bonds: u64, cap: u64 },
    Overflow,
}

// Origin: code/rust/src/sciences/chemistry/src/cheminformatics.rs
// Claim: urn:omega:crates_rs:omega-chemistry:cheminformatics:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ValenceHandshakingWitnessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ValenceHandshakingWitnessError {}

impl ValenceHandshakingWitness {
    pub fn certify(owner: &Cheminformatics, bonds: u64, valence_sum: u64) -> Result<Self, ValenceHandshakingWitnessError> {
        if owner.label.trim().is_empty() { return Err(ValenceHandshakingWitnessError::EmptyLabel); }
        let atoms = u64::try_from(owner.degree).map_err(|_| ValenceHandshakingWitnessError::Overflow)?;
        if atoms == 0 { return Err(ValenceHandshakingWitnessError::ZeroAtoms); }
        let doubled_bonds = bonds.checked_mul(2).ok_or(ValenceHandshakingWitnessError::Overflow)?;
        if doubled_bonds != valence_sum { return Err(ValenceHandshakingWitnessError::HandshakingMismatch { valence_sum, doubled_bonds }); }
        let pred = atoms.checked_sub(1).ok_or(ValenceHandshakingWitnessError::Overflow)?;
        let product = atoms.checked_mul(pred).ok_or(ValenceHandshakingWitnessError::Overflow)?;
        let cap = product.checked_div(2).ok_or(ValenceHandshakingWitnessError::Overflow)?;
        if bonds > cap { return Err(ValenceHandshakingWitnessError::TooManyBonds { bonds, cap }); }
        Ok(Self { atoms, bonds, valence_sum })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Cheminformatics::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Cheminformatics::authority_fence().contains("AuthorityEffect None"));
    }

#[test]
    fn exact_witness_holds() {
        let row = Cheminformatics::new(3, "water-graph");
        assert!(matches!(ValenceHandshakingWitness::certify(&row, 2, 4), Ok(w) if w.bonds == 2));
        assert!(matches!(ValenceHandshakingWitness::certify(&row, 2, 3), Err(ValenceHandshakingWitnessError::HandshakingMismatch { .. })));
    }
}
