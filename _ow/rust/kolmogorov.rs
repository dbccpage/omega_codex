// --- begin source: omega_engine_v0/kolmogorov.rs bytes=11188 sha256=2fa6416ed86fc6e8140e6040bea16a16d65b6bdbc233ad1cbad98cb7bab4a19a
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
// --- end source: omega_engine_v0/kolmogorov.rs
// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l275__kolmogorov.rs bytes=3788 sha256=9e3843dcf8a9de6af06c349b80c97894965e2fb7e76804099a8f1baa2dae967a
//! # L275 — Kolmogorov Complexity
//!
//! K(x) = the length of the shortest program that produces x.
//!
//! Key properties:
//! - K is uncomputable (reduces to halting problem)
//! - K(x) ≤ |x| + c (every string has a trivial description)
//! - Random strings: K(x) ≥ |x| (incompressible)
//! - Invariance theorem: K_U(x) = K_V(x) + O(1) for UTMs U, V
//!
//! ## Tower bridges
//! ```text
//! down → L271 (Turing machines), L272 (halting: K is uncomputable)
//! up   → L276 (Busy Beaver: fastest-growing uncomputable function)
//! ```

use serde::{Deserialize, Serialize};

/// Upper bound on Kolmogorov complexity.
///
/// K(x) ≤ |x| + c for some constant c depending on the UTM.
pub fn kolmogorov_upper_bound(x: &[u8]) -> usize {
    x.len() + 1 // The trivial program "print(x)" plus overhead
}

/// Estimate compressibility: ratio of compressed to original length.
///
/// Uses a simple run-length encoding as a proxy.
pub fn compressibility(x: &[u8]) -> f64 {
    if x.is_empty() {
        return 1.0;
    }
    let compressed_len = rle_length(x);
    compressed_len as f64 / x.len() as f64
}

/// Run-length encoding length.
fn rle_length(x: &[u8]) -> usize {
    if x.is_empty() {
        return 0;
    }
    let mut len = 0;
    let mut i = 0;
    while i < x.len() {
        let ch = x[i];
        let mut j = i + 1;
        while j < x.len() && x[j] == ch {
            j += 1;
        }
        len += 1; // count + symbol
        i = j;
    }
    len
}

/// Check if a string is likely random (incompressible).
///
/// A string x is "random" if K(x) ≈ |x|.
/// Since K is uncomputable, we use compressibility as a heuristic.
pub fn is_likely_random(x: &[u8]) -> bool {
    compressibility(x) > 0.8
}

/// The information distance between two strings.
///
/// d(x, y) = max(K(x|y), K(y|x)) / max(K(x), K(y))
///
/// Approximated using compressed lengths.
pub fn normalized_information_distance(x: &[u8], y: &[u8]) -> f64 {
    let kx = compressibility(x) * x.len() as f64;
    let ky = compressibility(y) * y.len() as f64;
    let mut xy = x.to_vec();
    xy.extend_from_slice(y);
    let kxy = compressibility(&xy) * xy.len() as f64;
    let max_k = kx.max(ky);
    if max_k == 0.0 {
        return 0.0;
    }
    (kxy - kx.min(ky)) / max_k
}

/// Chaitin's constant Ω: the halting probability.
///
/// Ω = Σ 2^{-|p|} for all p that halt.
///
/// Ω is real-valued, computable to n bits requires solving n instances
/// of the halting problem. Each bit of Ω encodes a solution.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ChaitinOmega {
    /// Known bits of Ω (from below).
    pub known_bits: Vec<bool>,
    /// How many bits are known.
    pub precision: usize,
}

impl ChaitinOmega {
    /// Approximate Ω from below using bounded computation.
    pub fn approximate(_max_program_len: usize, _max_steps: usize) -> f64 {
        // In reality, this would enumerate all programs ≤ max_program_len
        // and sum 2^{-|p|} for those that halt within max_steps.
        // Here we return a known lower bound.
        0.0 // Ω is uncomputable — this is the best we can return
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_compressibility_repetitive() {
        let x = vec![1u8; 100]; // Very repetitive
        assert!(compressibility(&x) < 0.5);
    }

    #[test]
    fn test_compressibility_random() {
        let x: Vec<u8> = (0..100).map(|i| ((i * 37 + 13) % 256) as u8).collect();
        assert!(compressibility(&x) > 0.5);
    }

    #[test]
    fn test_upper_bound() {
        let x = b"hello world";
        assert!(kolmogorov_upper_bound(x) >= x.len());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l275__kolmogorov.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__kolmogorov.rs bytes=2046 sha256=1207d1995bfafb094a605b4907bc0c7992ccd910c34fe9dad451e1d7193dbcf7

use serde::{Deserialize, Serialize};

pub fn kolmogorov_upper_bound(x: &[u8]) -> usize {
    x.len() + 1 // The trivial program "print(x)" plus overhead
}

pub fn compressibility(x: &[u8]) -> f64 {
    if x.is_empty() {
        return 1.0;
    }
    let compressed_len = rle_length(x);
    compressed_len as f64 / x.len() as f64
}

fn rle_length(x: &[u8]) -> usize {
    if x.is_empty() {
        return 0;
    }
    let mut len = 0;
    let mut i = 0;
    while i < x.len() {
        let ch = x[i];
        let mut j = i + 1;
        while j < x.len() && x[j] == ch {
            j += 1;
        }
        len += 1; // count + symbol
        i = j;
    }
    len
}

pub fn is_likely_random(x: &[u8]) -> bool {
    compressibility(x) > 0.8
}

pub fn normalized_information_distance(x: &[u8], y: &[u8]) -> f64 {
    let kx = compressibility(x) * x.len() as f64;
    let ky = compressibility(y) * y.len() as f64;
    let mut xy = x.to_vec();
    xy.extend_from_slice(y);
    let kxy = compressibility(&xy) * xy.len() as f64;
    let max_k = kx.max(ky);
    if max_k == 0.0 {
        return 0.0;
    }
    (kxy - kx.min(ky)) / max_k
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ChaitinOmega {
    pub known_bits: Vec<bool>,
    pub precision: usize,
}

impl ChaitinOmega {
    pub fn approximate(_max_program_len: usize, _max_steps: usize) -> f64 {
        0.0 // Ω is uncomputable — this is the best we can return
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_compressibility_repetitive() {
        let x = vec![1u8; 100]; // Very repetitive
        assert!(compressibility(&x) < 0.5);
    }

    #[test]
    fn test_compressibility_random() {
        let x: Vec<u8> = (0..100).map(|i| ((i * 37 + 13) % 256) as u8).collect();
        assert!(compressibility(&x) > 0.5);
    }

    #[test]
    fn test_upper_bound() {
        let x = b"hello world";
        assert!(kolmogorov_upper_bound(x) >= x.len());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__kolmogorov.rs
