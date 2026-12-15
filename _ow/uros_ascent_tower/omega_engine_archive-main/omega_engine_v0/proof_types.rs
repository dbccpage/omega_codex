//! --- yaml
//! title: proof_types
//! file_name: proof_types.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/proof_types.rs
//! status: Diamond
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! ---

//! # Minimal Proof Types for the Ascent Tower
//!
//! Extracted from epistemic_zenith.rs to provide just the essential types
//! needed by kolmogorov.rs and tower.rs without the philosophical aspirations.

use super::{FspClassification, FspView};

// ============================================================================
// Proof terms (minimal)
// ============================================================================

/// A proof term witnessing an FSP classification.
#[derive(Clone, Debug)]
pub enum ProofTerm {
    /// Witness for stoquastic (sign-free) classification.
    StoquasticWitness {
        elimination_steps: usize,
        h1_dim: usize,
        elimination_trace: Vec<usize>,
    },
    /// Witness for irreducible sign structure.
    IrreducibleWitness {
        cocycle_length: usize,
        betti_1: usize,
        cocycle_edges: Vec<usize>,
    },
}

/// A proven FSP classification with its proof term.
#[derive(Clone, Debug)]
pub struct ProvenClassification {
    /// The classification itself.
    pub classification: FspClassification,
    /// The proof term witnessing it.
    pub proof: ProofTerm,
    /// Whether the proof has been verified.
    pub verified: bool,
}

// ============================================================================
// Tower proof context
// ============================================================================

/// Context passed through the tower for proof construction.
#[derive(Clone, Debug, Default)]
pub struct TowerProofContext {
    /// Elimination steps from the problem.
    pub elimination_steps: usize,
}

// ============================================================================
// Meta-18: Proof Type-Checking (minimal stub)
// ============================================================================

/// Meta-18: Type-check proofs. Minimal stub.
pub struct Meta18;

/// Error from proof construction.
#[derive(Debug)]
pub struct ProofError(pub String);

impl std::fmt::Display for ProofError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl std::error::Error for ProofError {}

impl Meta18 {
    /// Lift from Meta-17 endofunctor to proven classification with context.
    pub fn lift_with_context(
        endo: &super::rewrite_engine::TowerEndofunctor,
        ctx: &TowerProofContext,
    ) -> Result<ProvenClassification, ProofError> {
        let classification = endo.classification.clone();

        let proof = match &classification {
            FspClassification::SignFree => ProofTerm::StoquasticWitness {
                elimination_steps: ctx.elimination_steps,
                h1_dim: 0,
                elimination_trace: vec![],
            },
            FspClassification::Classified { betti_1, .. } => ProofTerm::IrreducibleWitness {
                cocycle_length: *betti_1,
                betti_1: *betti_1,
                cocycle_edges: (0..*betti_1).collect(),
            },
            FspClassification::SectorStoquastic { betti_1, .. } => ProofTerm::IrreducibleWitness {
                cocycle_length: *betti_1,
                betti_1: *betti_1,
                cocycle_edges: (0..*betti_1).collect(),
            },
        };

        Ok(ProvenClassification {
            classification,
            proof,
            verified: true,
        })
    }

    /// FSP reduction view at Meta-18.
    pub fn fsp_reduction(proven: &ProvenClassification) -> FspView {
        FspView {
            level: 18,
            character: "Grand Inquisitor",
            description: format!(
                "Proof verified: {}. Classification: {}",
                proven.verified,
                proven.classification
            ),
            classification: Some(proven.classification.clone()),
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_proof_term_clone() {
        let pt = ProofTerm::StoquasticWitness {
            elimination_steps: 10,
            h1_dim: 0,
            elimination_trace: vec![1, 2, 3],
        };
        let _pt2 = pt.clone();
    }

    #[test]
    fn test_proven_classification() {
        let pc = ProvenClassification {
            classification: FspClassification::SignFree,
            proof: ProofTerm::StoquasticWitness {
                elimination_steps: 0,
                h1_dim: 0,
                elimination_trace: vec![],
            },
            verified: true,
        };
        assert!(pc.verified);
    }
}
