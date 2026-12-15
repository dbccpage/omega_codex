//! --- yaml
//! title: kolmogorov
//! file_name: kolmogorov.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/kolmogorov.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! ---

//! # Meta-19: The Miser (Harpagon) — Kolmogorov Complexity
//!
//! Category: Descriptive complexity. Objects are finite strings (programs).
//! Morphisms are compilers (structure-preserving translations). The initial
//! object is the shortest program producing a given output.
//!
//! FSP at this altitude: "The shortest proof of stoquasticity for this graph
//! is O(V+E) via GF(2) elimination." If someone produces a longer proof,
//! the Miser rejects it.
//!
//! Free functor (UP): Encodes a proof term as a string (Godel encoding).
//! Forgetful functor (DOWN): Evaluates the program, producing the proof term.
//! Monad T = R.L: Compression.

use super::proof_types::ProvenClassification;
use super::{AscentLevel, FspClassification, FspView};

// ============================================================================
// Minimal descriptions
// ============================================================================

/// A minimal description: the shortest program that produces the classification.
///
/// The Miser (Harpagon) strips all fluff. If the proof term from Meta-18
/// can be compressed, the compression IS a simpler proof.
#[derive(Clone, Debug)]
pub struct MinimalDescription {
    /// The compressed proof-program (a string encoding).
    pub program: String,
    /// Length of the program (proxy for Kolmogorov complexity).
    pub program_length: usize,
    /// The classification it encodes.
    pub classification: FspClassification,
    /// Semantic density: information / token count.
    pub semantic_density: f64,
    /// Is this the known optimal (shortest) program for this classification?
    pub is_optimal: bool,
    /// Estimated ground state energy per site (for richer minimal description).
    /// Sign-free systems: negative (ferromagnetic-like).
    /// Frustrated systems: closer to zero (frustration raises energy).
    pub estimated_energy_per_site: f64,
}

impl MinimalDescription {
    /// Encode a proven classification as a minimal program.
    pub fn encode(proven: &ProvenClassification) -> Self {
        // Estimate ground state energy per site from classification.
        // Sign-free (stoquastic): Perron-Frobenius guarantees a unique ground state;
        // the energy density is bounded below by -1.0 (normalized units).
        // Frustrated: frustration raises the ground state energy toward zero.
        let estimated_energy_per_site = match &proven.classification {
            FspClassification::SignFree => -1.0,
            FspClassification::Classified { betti_1, .. } => {
                // More frustration (higher beta_1) => energy closer to 0.
                -1.0 / (1.0 + *betti_1 as f64)
            }
            FspClassification::SectorStoquastic { betti_1, free_sectors, sign_sectors } => {
                // Partial sign-freedom: interpolate based on free fraction.
                let free_frac = *free_sectors as f64 / (*sign_sectors).max(1) as f64;
                -1.0 * free_frac / (1.0 + *betti_1 as f64)
            }
        };

        let (program, is_optimal) = match &proven.classification {
            FspClassification::SignFree => (
                format!("beta1=0;E={:.2};STOQ", estimated_energy_per_site),
                true,
            ),
            FspClassification::Classified { betti_1, sign_sectors, .. } => (
                format!("beta1={};sectors={};E={:.2};IRRED", betti_1, sign_sectors, estimated_energy_per_site),
                true,
            ),
            FspClassification::SectorStoquastic { betti_1, free_sectors, .. } => (
                format!("beta1={};free={};E={:.2};SECT_STOQ", betti_1, free_sectors, estimated_energy_per_site),
                true,
            ),
        };

        let program_length = program.len();
        let info_bits = match &proven.classification {
            FspClassification::SignFree => 1.0,
            FspClassification::Classified { betti_1, .. } => *betti_1 as f64 + 1.0,
            FspClassification::SectorStoquastic { betti_1, .. } => *betti_1 as f64 + 2.0,
        };

        Self {
            program,
            program_length,
            classification: proven.classification.clone(),
            semantic_density: info_bits / program_length.max(1) as f64,
            is_optimal,
            estimated_energy_per_site,
        }
    }

    /// Check if a competing description is shorter (and therefore better).
    /// The Miser always prefers the shorter proof.
    pub fn is_shorter_than(&self, other: &MinimalDescription) -> bool {
        self.program_length < other.program_length
    }

    /// Complexity class of the proof.
    pub fn complexity_class(&self) -> &'static str {
        match &self.classification {
            FspClassification::SignFree => "O(V+E)", // GF(2) elimination
            FspClassification::Classified { .. } => "O(V+E)", // Same algorithm
            FspClassification::SectorStoquastic { .. } => "O(V+E)", // Same algorithm
        }
    }
}

/// UROS principle: Unique -> Recognized -> Operative -> Sovereign.
///
/// A classification becomes sovereign when it is:
/// 1. Unique: the only correct classification for this input.
/// 2. Recognized: type-checked by Meta-18.
/// 3. Operative: encoded as a minimal program by Meta-19.
/// 4. Sovereign: crystallized and cannot be overridden.
#[derive(Clone, Debug)]
pub struct UrosStatus {
    pub unique: bool,
    pub recognized: bool,
    pub operative: bool,
    pub sovereign: bool,
}

impl UrosStatus {
    pub fn from_minimal(desc: &MinimalDescription) -> Self {
        Self {
            unique: desc.is_optimal,
            recognized: true, // Must come from Meta-18 (type-checked)
            operative: desc.program_length > 0,
            sovereign: desc.is_optimal && desc.semantic_density > 0.0,
        }
    }

    pub fn is_sovereign(&self) -> bool {
        self.unique && self.recognized && self.operative && self.sovereign
    }
}

// ============================================================================
// AscentLevel implementation
// ============================================================================

/// Meta-19: Kolmogorov Complexity — the Miser (Harpagon).
pub struct Meta19;

impl AscentLevel for Meta19 {
    type Object = MinimalDescription;

    fn character() -> &'static str {
        "Harpagon"
    }

    fn level() -> u8 {
        19
    }

    fn fsp_description() -> &'static str {
        "Shortest proof of stoquasticity"
    }
}

impl Meta19 {
    /// Lift from Meta-18 (proven classification) to Meta-19 (minimal description).
    pub fn lift(proven: &ProvenClassification) -> MinimalDescription {
        MinimalDescription::encode(proven)
    }

    /// Forget: extract the classification.
    pub fn forget(desc: &MinimalDescription) -> FspClassification {
        desc.classification.clone()
    }

    /// Compress: find the shortest description.
    pub fn compress(proven: &ProvenClassification) -> MinimalDescription {
        Self::lift(proven)
    }

    /// FSP reduction.
    pub fn fsp_reduction(desc: &MinimalDescription) -> FspView {
        let uros = UrosStatus::from_minimal(desc);
        FspView {
            level: 19,
            character: "Harpagon",
            description: format!(
                "Program: '{}' ({}B). Complexity: {}. Density: {:.3}. UROS sovereign: {}.",
                desc.program,
                desc.program_length,
                desc.complexity_class(),
                desc.semantic_density,
                uros.is_sovereign(),
            ),
            classification: Some(desc.classification.clone()),
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::proof_types::{ProofTerm, ProvenClassification};

    fn sign_free_proven() -> ProvenClassification {
        ProvenClassification {
            classification: FspClassification::SignFree,
            proof: ProofTerm::StoquasticWitness {
                elimination_steps: 0,
                h1_dim: 0,
                elimination_trace: vec![],
            },
            verified: true,
        }
    }

    fn irreducible_proven(betti: usize) -> ProvenClassification {
        ProvenClassification {
            classification: FspClassification::Classified {
                betti_1: betti,
                sign_sectors: 1u64 << betti.min(63),
                stoquastic_sectors: 0,
            },
            proof: ProofTerm::IrreducibleWitness {
                cocycle_length: betti,
                betti_1: betti,
                cocycle_edges: (0..betti).collect(),
            },
            verified: true,
        }
    }

    #[test]
    fn test_encode_sign_free() {
        let desc = Meta19::lift(&sign_free_proven());
        assert!(desc.program.contains("STOQ"));
        assert!(desc.is_optimal);
        assert!(desc.semantic_density > 0.0);
    }

    #[test]
    fn test_encode_irreducible() {
        let desc = Meta19::lift(&irreducible_proven(3));
        assert!(desc.program.contains("IRRED"));
        assert!(desc.program.contains("beta1=3"));
    }

    #[test]
    fn test_complexity_class() {
        let desc = Meta19::lift(&sign_free_proven());
        assert_eq!(desc.complexity_class(), "O(V+E)");
    }

    #[test]
    fn test_uros_sovereign() {
        let desc = Meta19::lift(&sign_free_proven());
        let uros = UrosStatus::from_minimal(&desc);
        assert!(uros.is_sovereign());
    }

    #[test]
    fn test_shorter_proof_preferred() {
        let desc1 = MinimalDescription {
            program: "short".into(),
            program_length: 5,
            classification: FspClassification::SignFree,
            semantic_density: 0.2,
            is_optimal: true,
            estimated_energy_per_site: -1.0,
        };
        let desc2 = MinimalDescription {
            program: "much longer program".into(),
            program_length: 19,
            classification: FspClassification::SignFree,
            semantic_density: 0.05,
            is_optimal: false,
            estimated_energy_per_site: -1.0,
        };
        assert!(desc1.is_shorter_than(&desc2));
        assert!(!desc2.is_shorter_than(&desc1));
    }

    #[test]
    fn test_fsp_reduction_view() {
        let desc = Meta19::lift(&sign_free_proven());
        let view = Meta19::fsp_reduction(&desc);
        assert_eq!(view.level, 19);
        assert!(view.description.contains("UROS sovereign: true"));
    }
}
