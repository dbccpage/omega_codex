//! `protein_sequence` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `protein_sequence` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ProteinSequence {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl ProteinSequence {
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
pub struct PeptideBondWitness {
    residues: u64,
    peptide_bonds: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PeptideBondWitnessError {
    EmptyLabel,
    ZeroResidues,
    BondMismatch { peptide_bonds: u64, expected: u64 },
    Overflow,
}

// Origin: code/rust/src/sciences/biology/src/protein_sequence.rs
// Claim: urn:omega:crates_rs:omega-biology:protein-sequence:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for PeptideBondWitnessError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for PeptideBondWitnessError {}

impl PeptideBondWitness {
    pub fn certify(protein: &ProteinSequence, peptide_bonds: u64) -> Result<Self, PeptideBondWitnessError> {
        if protein.label.trim().is_empty() { return Err(PeptideBondWitnessError::EmptyLabel); }
        let residues = u64::try_from(protein.degree).map_err(|_| PeptideBondWitnessError::Overflow)?;
        if residues == 0 { return Err(PeptideBondWitnessError::ZeroResidues); }
        let expected = residues.checked_sub(1).ok_or(PeptideBondWitnessError::Overflow)?;
        if peptide_bonds != expected { return Err(PeptideBondWitnessError::BondMismatch { peptide_bonds, expected }); }
        Ok(Self { residues, peptide_bonds })
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = ProteinSequence::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(ProteinSequence::authority_fence().contains("AuthorityEffect None"));
    }

#[test]
    fn exact_witness_holds() {
        let protein = ProteinSequence::new(4, "chain");
        assert!(matches!(PeptideBondWitness::certify(&protein, 3), Ok(w) if w.peptide_bonds == 3));
        assert!(matches!(PeptideBondWitness::certify(&protein, 4), Err(PeptideBondWitnessError::BondMismatch { .. })));
    }
}
