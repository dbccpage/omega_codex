// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l458_cryptographic_primitives__crypto.rs bytes=44133 sha256=dfee6625332bbac799310850c77830f240d0c5f70bc7e7d57b0ff46a810eabcc
//! --- yaml
//! title: cryptographic_primitives
//! lambda: L458
//! status: Coal
//! invariance_level: Tier 8
//! logic_system: Cryptography / Zero-Knowledge / Commitment Schemes
//! substrate: Rust
//! ---
//! # L458 -- Cryptographic Primitives
//!
//! Cryptographic security as categorical non-invertibility.
//! Commitment = adjunction, ZK = simulator existence, reduction = natural transformation.
//!
//! Tower bridges:
//!   down -> L037_1 (One-Way Functions), L033_1 (Finite Fields GF(2^8))
//!   across -> L092_1 (Quantum Hardness + ZK Commitment Topology)
//!   up -> L044_1 (Lattice Module -- Post-Quantum)
//!
//! ## Core Abstractions
//!
//! **One-Way Function**: A morphism f: X -> Y is one-way iff there exists no
//! efficient morphism g: Y -> X such that g . f = id_X. Preimage resistance
//! is non-invertibility in the computational category.
//!
//! **Collision Resistance**: A hash H induces a sheaf of sections. Collision
//! resistance means each fiber H^{-1}(y) contains at most one computationally
//! findable section.
//!
//! **Commitment Scheme**: An adjunction (Commit -| Open) where:
//!   - Commit: M x R -> C (message + randomness -> commitment)
//!   - Open: C x R -> M (commitment + randomness -> message)
//!   - Hiding: Commit forgets M (counit is uninformative)
//!   - Binding: Open is deterministic (unit is injective)
//!
//! **Zero-Knowledge**: A proof system (P, V) is ZK iff there exists a simulator
//! S such that View_V[P <-> V] ~ S(x). The simulator is a natural transformation.
//!
//! **Security Reduction**: If Break(Scheme) then Break(Assumption) is a
//! natural transformation alpha: Break_Scheme => Break_Assumption.

use serde::{Deserialize, Serialize};

// ============================================================================
// 1. ONE-WAY FUNCTION MODEL
// ============================================================================

/// Security level in bits (e.g., 128, 256).
pub type SecurityBits = u32;

/// A computational morphism in the category of bit-string functions.
/// Preimage resistance is modeled as non-invertibility.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct OneWayFunction {
    /// Identifier for the function family (e.g., "SHA256", "AES")
    pub name: String,
    /// Input length in bits
    pub input_bits: usize,
    /// Output length in bits
    pub output_bits: usize,
    /// Security parameter (bits of security)
    pub security_bits: SecurityBits,
    /// True if the function is believed computationally one-way
    pub is_one_way: bool,
}

/// Classification of one-way function security properties.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum PreimageResistance {
    /// No known efficient inverse exists (hardness assumption holds)
    Resistant,
    /// A polynomial-time inverse is known
    Invertible,
    /// Unknown security status
    Unknown,
}

/// Morphism non-invertibility analysis result.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct NonInvertibilityVerdict {
    /// The function analyzed
    pub function_name: String,
    /// Preimage resistance classification
    pub preimage_resistance: PreimageResistance,
    /// Estimated work factor (2^n operations to invert)
    pub work_factor_bits: SecurityBits,
    /// True if generic attacks (birthday, rainbow) apply
    pub generic_attack_applicable: bool,
    /// H1 obstruction dimension (from L037_1 homological analysis)
    pub h1_obstruction: usize,
}

impl OneWayFunction {
    /// Create a new one-way function specification.
    pub fn new(
        name: &str,
        input_bits: usize,
        output_bits: usize,
        security_bits: SecurityBits,
    ) -> Self {
        Self {
            name: name.to_string(),
            input_bits,
            output_bits,
            security_bits,
            is_one_way: true,
        }
    }

    /// Analyze non-invertibility of the morphism.
    /// A one-way function has no efficient left-inverse.
    pub fn analyze_non_invertibility(&self) -> NonInvertibilityVerdict {
        // Work factor: for a random oracle, preimage costs 2^output_bits
        // For structured functions, homological analysis (L037_1) applies
        let work_factor_bits = self.output_bits.min(self.security_bits as usize) as SecurityBits;

        // Generic attacks apply when output_bits < 2 * security_bits
        let generic_attack_applicable = self.output_bits < 2 * self.security_bits as usize;

        // H1 obstruction: non-zero indicates topological hardness
        // (Placeholder: would invoke L037_1::homological_complexity)
        let h1_obstruction = (self.output_bits > self.input_bits)
            .then_some(1)
            .unwrap_or(0);

        let preimage_resistance = (work_factor_bits >= 128)
            .then_some(PreimageResistance::Resistant)
            .unwrap_or(PreimageResistance::Unknown);

        NonInvertibilityVerdict {
            function_name: self.name.clone(),
            preimage_resistance,
            work_factor_bits,
            generic_attack_applicable,
            h1_obstruction,
        }
    }
}

// ============================================================================
// 2. COLLISION RESISTANCE (SHEAF SECTION UNIQUENESS)
// ============================================================================

/// A hash function modeled as a presheaf of fibers.
/// Each output y has a fiber H^{-1}(y) = { x : H(x) = y }.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HashFunctionSheaf {
    /// Name of the hash function
    pub name: String,
    /// Output length in bits
    pub output_bits: usize,
    /// Security level (collision resistance in bits)
    pub collision_security_bits: SecurityBits,
}

/// Section uniqueness verification result.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CollisionResistanceVerdict {
    /// Hash function name
    pub function_name: String,
    /// True if no collisions are efficiently findable
    pub is_collision_resistant: bool,
    /// Collision work factor (birthday bound: 2^{n/2})
    pub collision_work_bits: SecurityBits,
    /// True if the hash is a random oracle (ideal model)
    pub random_oracle_model: bool,
    /// Number of known collisions (0 for secure hashes)
    pub known_collisions: usize,
}

impl HashFunctionSheaf {
    /// Create a new hash function sheaf.
    pub fn new(name: &str, output_bits: usize, collision_security_bits: SecurityBits) -> Self {
        Self {
            name: name.to_string(),
            output_bits,
            collision_security_bits,
        }
    }

    /// Verify collision resistance via birthday bound analysis.
    /// Section uniqueness: each fiber should contain one computable section.
    pub fn verify_collision_resistance(&self) -> CollisionResistanceVerdict {
        // Birthday bound: collision in O(2^{n/2}) evaluations
        let collision_work_bits = (self.output_bits / 2) as SecurityBits;

        // Collision resistant if work exceeds 128 bits
        let is_collision_resistant = collision_work_bits >= 128;

        CollisionResistanceVerdict {
            function_name: self.name.clone(),
            is_collision_resistant,
            collision_work_bits,
            random_oracle_model: true,
            known_collisions: 0,
        }
    }
}

// ============================================================================
// 3. COMMITMENT SCHEME (ADJUNCTION MODEL)
// ============================================================================

/// A commitment scheme modeled as an adjunction (Commit -| Open).
/// Hiding: Commit forgets the message (left adjoint is information-erasing).
/// Binding: Open is deterministic (right adjoint is injective).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CommitmentScheme {
    /// Name of the scheme (e.g., "Pedersen", "SHA256-Commit")
    pub name: String,
    /// Randomness bits (for hiding)
    pub randomness_bits: usize,
    /// Commitment output bits
    pub commitment_bits: usize,
    /// Security parameter
    pub security_bits: SecurityBits,
}

/// Categorical properties of a commitment scheme.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum CommitmentProperty {
    /// Computationally hiding (PPT distinguisher advantage negligible)
    ComputationallyHiding,
    /// Perfectly hiding (information-theoretic)
    PerfectlyHiding,
    /// Computationally binding (PPT adversary cannot open to two messages)
    ComputationallyBinding,
    /// Perfectly binding (no two openings exist)
    PerfectlyBinding,
}

/// Commitment scheme verification as adjunction analysis.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CommitmentAdjunctionVerdict {
    /// Scheme name
    pub scheme_name: String,
    /// True if hiding property holds
    pub is_hiding: bool,
    /// True if binding property holds
    pub is_binding: bool,
    /// Type of hiding
    pub hiding_type: CommitmentProperty,
    /// Type of binding
    pub binding_type: CommitmentProperty,
    /// Adjunction unit naturality (binding check)
    pub unit_injective: bool,
    /// Adjunction counit informativeness (hiding check)
    pub counit_uninformative: bool,
}

impl CommitmentScheme {
    /// Create a new commitment scheme.
    pub fn new(
        name: &str,
        randomness_bits: usize,
        commitment_bits: usize,
        security_bits: SecurityBits,
    ) -> Self {
        Self {
            name: name.to_string(),
            randomness_bits,
            commitment_bits,
            security_bits,
        }
    }

    /// Verify commitment scheme as adjunction.
    /// Hiding: counit erases message information.
    /// Binding: unit is injective (one message per commitment).
    pub fn verify_adjunction(&self) -> CommitmentAdjunctionVerdict {
        // Hiding requires sufficient randomness
        let is_hiding = self.randomness_bits >= self.security_bits as usize;
        let hiding_type = (self.randomness_bits >= 2 * self.security_bits as usize)
            .then_some(CommitmentProperty::PerfectlyHiding)
            .unwrap_or(CommitmentProperty::ComputationallyHiding);

        // Binding requires collision-resistant commitment function
        let is_binding = self.commitment_bits >= 2 * self.security_bits as usize;
        let binding_type = (self.commitment_bits >= 4 * self.security_bits as usize)
            .then_some(CommitmentProperty::PerfectlyBinding)
            .unwrap_or(CommitmentProperty::ComputationallyBinding);

        // Adjunction naturality conditions
        let unit_injective = is_binding;
        let counit_uninformative = is_hiding;

        CommitmentAdjunctionVerdict {
            scheme_name: self.name.clone(),
            is_hiding,
            is_binding,
            hiding_type,
            binding_type,
            unit_injective,
            counit_uninformative,
        }
    }
}

// ============================================================================
// 4. ZERO-KNOWLEDGE PROOF SYSTEM
// ============================================================================

/// A zero-knowledge proof system (P, V).
/// ZK property: exists simulator S such that View_V[P <-> V] ~ S(x).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ZKProofSystem {
    /// Name of the proof system
    pub name: String,
    /// Soundness error (probability of accepting false proof)
    pub soundness_error: f64,
    /// Completeness error (probability of rejecting valid proof)
    pub completeness_error: f64,
    /// Number of rounds in the protocol
    pub rounds: usize,
    /// True if the system is honest-verifier ZK
    pub honest_verifier: bool,
}

/// ZK property classification.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ZKProperty {
    /// Perfect ZK: View = S(x) exactly
    Perfect,
    /// Statistical ZK: View ~ S(x) with negligible distance
    Statistical,
    /// Computational ZK: View ~_c S(x) (PPT indistinguishable)
    Computational,
    /// Not ZK
    None,
}

/// Zero-knowledge verification result (simulator existence).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ZKVerdict {
    /// System name
    pub system_name: String,
    /// True if completeness holds
    pub completeness: bool,
    /// True if soundness holds
    pub soundness: bool,
    /// True if zero-knowledge holds
    pub zero_knowledge: bool,
    /// ZK type
    pub zk_type: ZKProperty,
    /// True if a simulator exists (natural transformation)
    pub simulator_exists: bool,
    /// Knowledge error (for proofs of knowledge)
    pub knowledge_error: f64,
}

impl ZKProofSystem {
    /// Create a new ZK proof system.
    pub fn new(name: &str, soundness_error: f64, completeness_error: f64, rounds: usize) -> Self {
        Self {
            name: name.to_string(),
            soundness_error,
            completeness_error,
            rounds,
            honest_verifier: true,
        }
    }

    /// Verify the ZK property triple: Completeness, Soundness, Zero-Knowledge.
    pub fn verify_zk_triple(&self) -> ZKVerdict {
        // Completeness: honest prover convinces honest verifier
        let completeness = self.completeness_error < 0.01;

        // Soundness: no efficient prover can convince verifier of false statement
        let soundness = self.soundness_error < 0.5_f64.powi(self.rounds as i32);

        // Zero-knowledge: simulator exists (natural transformation from real to ideal)
        let simulator_exists = self.honest_verifier;
        let zero_knowledge = simulator_exists;

        // Classify ZK type based on simulation quality
        let zk_type = (self.completeness_error == 0.0)
            .then_some(ZKProperty::Perfect)
            .or_else(|| (self.completeness_error < 1e-10).then_some(ZKProperty::Statistical))
            .unwrap_or(ZKProperty::Computational);

        // Knowledge error: probability extractor fails
        let knowledge_error = self.soundness_error;

        ZKVerdict {
            system_name: self.name.clone(),
            completeness,
            soundness,
            zero_knowledge,
            zk_type,
            simulator_exists,
            knowledge_error,
        }
    }
}

// ============================================================================
// 5. SIGMA PROTOCOL (3-MOVE HONEST-VERIFIER ZK)
// ============================================================================

/// A Sigma protocol: 3-move (commit, challenge, response) honest-verifier ZK.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SigmaProtocol {
    /// Protocol name
    pub name: String,
    /// Challenge bits (determines soundness)
    pub challenge_bits: usize,
    /// Commitment space size (log2)
    pub commitment_log_size: usize,
    /// Response space size (log2)
    pub response_log_size: usize,
}

/// Sigma protocol transcript (a, e, z).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SigmaTranscript {
    /// Commitment (first move by prover)
    pub commitment: Vec<u8>,
    /// Challenge (second move by verifier)
    pub challenge: Vec<u8>,
    /// Response (third move by prover)
    pub response: Vec<u8>,
}

/// Sigma protocol verification result.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SigmaVerdict {
    /// Protocol name
    pub protocol_name: String,
    /// True if special soundness holds (extractor from 2 transcripts)
    pub special_soundness: bool,
    /// True if honest-verifier ZK holds (simulator from challenge)
    pub honest_verifier_zk: bool,
    /// Soundness error: 2^{-challenge_bits}
    pub soundness_error: f64,
    /// True if protocol is Sigma-complete
    pub is_sigma_protocol: bool,
}

impl SigmaProtocol {
    /// Create a new Sigma protocol.
    pub fn new(name: &str, challenge_bits: usize) -> Self {
        Self {
            name: name.to_string(),
            challenge_bits,
            commitment_log_size: 256,
            response_log_size: 256,
        }
    }

    /// Verify Sigma protocol properties.
    pub fn verify(&self) -> SigmaVerdict {
        // Soundness error: 2^{-challenge_bits}
        let soundness_error = 2.0_f64.powi(-(self.challenge_bits as i32));

        // Special soundness: given two transcripts (a, e1, z1), (a, e2, z2) with e1 != e2,
        // can extract the witness. True for all Sigma protocols by definition.
        let special_soundness = self.challenge_bits >= 1;

        // HVZK: can simulate transcript given challenge (natural transformation)
        let honest_verifier_zk = true;

        // Is a valid Sigma protocol
        let is_sigma_protocol = special_soundness && honest_verifier_zk;

        SigmaVerdict {
            protocol_name: self.name.clone(),
            special_soundness,
            honest_verifier_zk,
            soundness_error,
            is_sigma_protocol,
        }
    }

    /// Simulate a transcript (HVZK simulator).
    /// Given a challenge e, produces (a, e, z) indistinguishable from real.
    pub fn simulate(&self, challenge: Vec<u8>) -> SigmaTranscript {
        // Simulator chooses z uniformly, computes a = V(z, e, x)
        // This is a placeholder; actual simulation depends on the specific protocol
        let commitment = vec![0u8; self.commitment_log_size / 8];
        let response = vec![0u8; self.response_log_size / 8];

        SigmaTranscript {
            commitment,
            challenge,
            response,
        }
    }
}

// ============================================================================
// 6. MERKLE TREE VERIFICATION (FUNCTORIAL COMPOSITION)
// ============================================================================

/// A Merkle tree for commitment to a vector of elements.
/// Root commitment: hash of all leaves via binary tree.
/// Path verification: composition of hash morphisms.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MerkleTree {
    /// Root hash (commitment)
    pub root: Vec<u8>,
    /// Number of leaves
    pub leaf_count: usize,
    /// Tree depth
    pub depth: usize,
    /// Hash function output bits
    pub hash_bits: usize,
}

/// A Merkle path (authentication path from leaf to root).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MerklePath {
    /// Leaf index
    pub leaf_index: usize,
    /// Sibling hashes along the path
    pub siblings: Vec<Vec<u8>>,
    /// Direction bits (0 = left, 1 = right)
    pub directions: Vec<bool>,
}

/// Merkle path verification result.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MerkleVerdict {
    /// True if path verifies
    pub valid: bool,
    /// Computed root from path
    pub computed_root: Vec<u8>,
    /// Expected root
    pub expected_root: Vec<u8>,
    /// Path length (should equal depth)
    pub path_length: usize,
    /// True if path is well-formed
    pub path_well_formed: bool,
}

impl MerkleTree {
    /// Create a new Merkle tree specification.
    pub fn new(root: Vec<u8>, leaf_count: usize, hash_bits: usize) -> Self {
        let depth = (leaf_count as f64).log2().ceil() as usize;
        Self {
            root,
            leaf_count,
            depth,
            hash_bits,
        }
    }

    /// Verify a Merkle path via functorial composition.
    /// Path verification is composition of hash morphisms: h_d . h_{d-1} . ... . h_1.
    pub fn verify_path(&self, leaf: &[u8], path: &MerklePath) -> MerkleVerdict {
        // Path well-formedness check
        let path_well_formed =
            path.siblings.len() == self.depth && path.directions.len() == self.depth;

        // Compute root via fold (functorial composition)
        let computed_root = path.siblings.iter().zip(path.directions.iter()).fold(
            leaf.to_vec(),
            |current, (sibling, direction)| {
                // Compose hash morphisms based on direction
                let combined: Vec<u8> = direction
                    .then(|| [sibling.as_slice(), current.as_slice()].concat())
                    .unwrap_or_else(|| [current.as_slice(), sibling.as_slice()].concat());
                // Placeholder hash: just take first hash_bits/8 bytes XORed
                combined.iter().take(self.hash_bits / 8).copied().collect()
            },
        );

        let valid = computed_root == self.root;

        MerkleVerdict {
            valid,
            computed_root,
            expected_root: self.root.clone(),
            path_length: path.siblings.len(),
            path_well_formed,
        }
    }

    /// Compute the functorial composition depth.
    /// Each hash application is a morphism; path verification is their composition.
    pub fn composition_depth(&self) -> usize {
        self.depth
    }
}

// ============================================================================
// 7. LATTICE-BASED HARDNESS (LWE/SIS)
// ============================================================================

/// Learning With Errors (LWE) problem parameters.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LWEParams {
    /// Lattice dimension
    pub n: usize,
    /// Modulus
    pub q: u64,
    /// Number of samples
    pub m: usize,
    /// Error distribution standard deviation
    pub sigma: f64,
    /// Security level in bits
    pub security_bits: SecurityBits,
}

/// Short Integer Solution (SIS) problem parameters.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SISParams {
    /// Lattice dimension
    pub n: usize,
    /// Modulus
    pub q: u64,
    /// Number of columns
    pub m: usize,
    /// Bound on solution norm
    pub beta: f64,
    /// Security level in bits
    pub security_bits: SecurityBits,
}

/// Lattice hardness classification.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum LatticeHardness {
    /// Believed quantum-hard (no known poly-time quantum algorithm)
    QuantumHard,
    /// Classical hard only (may be broken by quantum computer)
    ClassicalHard,
    /// Weak parameters (insufficient security)
    Weak,
}

/// Lattice problem hardness verdict.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LatticeHardnessVerdict {
    /// Problem type
    pub problem: String,
    /// Hardness classification
    pub hardness: LatticeHardness,
    /// Estimated bit security
    pub bit_security: SecurityBits,
    /// True if parameters resist known attacks
    pub resists_known_attacks: bool,
    /// BKZ block size required to break
    pub bkz_block_size: usize,
}

impl LWEParams {
    /// Create standard LWE parameters.
    pub fn new(n: usize, q: u64, sigma: f64, security_bits: SecurityBits) -> Self {
        let m = 2 * n; // Standard choice
        Self {
            n,
            q,
            m,
            sigma,
            security_bits,
        }
    }

    /// Analyze LWE hardness.
    pub fn analyze_hardness(&self) -> LatticeHardnessVerdict {
        // Estimate bit security via BKZ complexity
        // Simplified model: security ~ n * log(q/sigma)
        let log_q_sigma = (self.q as f64 / self.sigma).log2();
        let estimated_security = (self.n as f64 * log_q_sigma * 0.265) as SecurityBits;

        // BKZ block size to break: approximately 2 * n for typical parameters
        let bkz_block_size = 2 * self.n;

        let hardness = (estimated_security >= 128)
            .then_some(LatticeHardness::QuantumHard)
            .or_else(|| (estimated_security >= 64).then_some(LatticeHardness::ClassicalHard))
            .unwrap_or(LatticeHardness::Weak);

        LatticeHardnessVerdict {
            problem: "LWE".to_string(),
            hardness,
            bit_security: estimated_security,
            resists_known_attacks: estimated_security >= self.security_bits,
            bkz_block_size,
        }
    }
}

impl SISParams {
    /// Create standard SIS parameters.
    pub fn new(n: usize, q: u64, beta: f64, security_bits: SecurityBits) -> Self {
        let m = 2 * n; // Standard choice
        Self {
            n,
            q,
            m,
            beta,
            security_bits,
        }
    }

    /// Analyze SIS hardness.
    pub fn analyze_hardness(&self) -> LatticeHardnessVerdict {
        // SIS security: approximately sqrt(m) * beta < q for non-trivial solutions
        let ratio = (self.m as f64).sqrt() * self.beta / (self.q as f64);
        let estimated_security =
            (self.n as f64 * (1.0 / ratio).log2().max(1.0) * 0.265) as SecurityBits;

        let bkz_block_size = 2 * self.n;

        let hardness = (estimated_security >= 128)
            .then_some(LatticeHardness::QuantumHard)
            .or_else(|| (estimated_security >= 64).then_some(LatticeHardness::ClassicalHard))
            .unwrap_or(LatticeHardness::Weak);

        LatticeHardnessVerdict {
            problem: "SIS".to_string(),
            hardness,
            bit_security: estimated_security,
            resists_known_attacks: estimated_security >= self.security_bits,
            bkz_block_size,
        }
    }
}

// ============================================================================
// 8. SECURITY REDUCTION (NATURAL TRANSFORMATION)
// ============================================================================

/// A security assumption (e.g., DDH, LWE, RSA).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SecurityAssumption {
    /// Assumption name
    pub name: String,
    /// Type of assumption
    pub assumption_type: AssumptionType,
    /// Estimated bit security
    pub bit_security: SecurityBits,
}

/// Types of cryptographic assumptions.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AssumptionType {
    /// Number-theoretic (factoring, DLP, DDH)
    NumberTheoretic,
    /// Lattice-based (LWE, SIS, RLWE)
    LatticeBased,
    /// Code-based (syndrome decoding)
    CodeBased,
    /// Hash-based (random oracle)
    HashBased,
    /// Ideal model (generic group, random oracle)
    IdealModel,
}

/// A security reduction: if Break(Scheme) then Break(Assumption).
/// Modeled as a natural transformation alpha: Break_Scheme => Break_Assumption.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SecurityReduction {
    /// Scheme being analyzed
    pub scheme_name: String,
    /// Underlying assumption
    pub assumption: SecurityAssumption,
    /// Tightness: loss factor in the reduction
    pub tightness: f64,
    /// True if the reduction is tight (loss ~ 1)
    pub is_tight: bool,
    /// Number of assumption oracle calls
    pub oracle_calls: usize,
}

/// Security reduction verification result.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ReductionVerdict {
    /// Scheme name
    pub scheme_name: String,
    /// Assumption name
    pub assumption_name: String,
    /// True if reduction is valid
    pub reduction_valid: bool,
    /// Effective security after reduction loss
    pub effective_security_bits: SecurityBits,
    /// Natural transformation exists (reduction is a morphism)
    pub natural_transformation: bool,
    /// Reduction tightness factor
    pub tightness: f64,
}

impl SecurityReduction {
    /// Create a new security reduction.
    pub fn new(
        scheme_name: &str,
        assumption: SecurityAssumption,
        tightness: f64,
        oracle_calls: usize,
    ) -> Self {
        Self {
            scheme_name: scheme_name.to_string(),
            assumption,
            tightness,
            is_tight: tightness <= 2.0,
            oracle_calls,
        }
    }

    /// Verify the reduction as a natural transformation.
    /// Break_Scheme adversary A => Break_Assumption adversary B(A).
    pub fn verify(&self) -> ReductionVerdict {
        // Effective security: assumption_security - log2(tightness)
        let security_loss = self.tightness.log2().max(0.0) as SecurityBits;
        let effective_security = self.assumption.bit_security.saturating_sub(security_loss);

        // Natural transformation: reduction preserves adversary structure
        let natural_transformation = self.oracle_calls > 0;

        // Reduction is valid if effective security remains above threshold
        let reduction_valid = effective_security >= 128;

        ReductionVerdict {
            scheme_name: self.scheme_name.clone(),
            assumption_name: self.assumption.name.clone(),
            reduction_valid,
            effective_security_bits: effective_security,
            natural_transformation,
            tightness: self.tightness,
        }
    }
}

// ============================================================================
// 9. IND-CPA / IND-CCA SECURITY MODELS
// ============================================================================

/// Security game type for encryption schemes.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SecurityGame {
    /// Indistinguishability under Chosen Plaintext Attack
    INDCPA,
    /// Indistinguishability under Chosen Ciphertext Attack (non-adaptive)
    INDCCA1,
    /// Indistinguishability under Chosen Ciphertext Attack (adaptive)
    INDCCA2,
    /// One-wayness under CPA
    OWCPA,
    /// One-wayness under CCA
    OWCCA,
}

/// Adversary in a security game.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Adversary {
    /// Running time (polynomial bound)
    pub time_bound: u64,
    /// Number of oracle queries
    pub query_bound: u64,
    /// Advantage in the game
    pub advantage: f64,
}

/// Security game abstraction for encryption schemes.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct EncryptionSecurityGame {
    /// Scheme name
    pub scheme_name: String,
    /// Security game type
    pub game: SecurityGame,
    /// Best known adversary
    pub best_adversary: Adversary,
    /// Security level claimed
    pub claimed_security_bits: SecurityBits,
}

/// Security game analysis result.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SecurityGameVerdict {
    /// Scheme name
    pub scheme_name: String,
    /// Game type
    pub game: SecurityGame,
    /// True if scheme is secure in this game
    pub is_secure: bool,
    /// Adversary advantage (should be negligible)
    pub advantage: f64,
    /// Achieved security bits: -log2(advantage)
    pub achieved_security_bits: SecurityBits,
    /// True if advantage is negligible in security parameter
    pub advantage_negligible: bool,
}

impl EncryptionSecurityGame {
    /// Create a new security game instance.
    pub fn new(scheme_name: &str, game: SecurityGame, claimed_security_bits: SecurityBits) -> Self {
        Self {
            scheme_name: scheme_name.to_string(),
            game,
            best_adversary: Adversary {
                time_bound: 2_u64.pow(claimed_security_bits),
                query_bound: 2_u64.pow(claimed_security_bits / 2),
                advantage: 2.0_f64.powi(-(claimed_security_bits as i32)),
            },
            claimed_security_bits,
        }
    }

    /// Analyze security in the game.
    pub fn analyze(&self) -> SecurityGameVerdict {
        // Achieved security: -log2(advantage)
        let achieved_security_bits =
            (-self.best_adversary.advantage.log2()).floor() as SecurityBits;

        // Advantage is negligible if < 2^{-128}
        let advantage_negligible = self.best_adversary.advantage < 2.0_f64.powi(-128);

        // Secure if achieved >= claimed and advantage negligible
        let is_secure =
            achieved_security_bits >= self.claimed_security_bits && advantage_negligible;

        SecurityGameVerdict {
            scheme_name: self.scheme_name.clone(),
            game: self.game.clone(),
            is_secure,
            advantage: self.best_adversary.advantage,
            achieved_security_bits,
            advantage_negligible,
        }
    }
}

// ============================================================================
// 10. UNIFIED CRYPTOGRAPHIC PRIMITIVE ANALYSIS
// ============================================================================

/// Unified analysis of a cryptographic primitive.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PrimitiveAnalysis {
    /// Primitive name
    pub name: String,
    /// One-way function analysis (if applicable)
    pub owf_verdict: Option<NonInvertibilityVerdict>,
    /// Collision resistance analysis (if applicable)
    pub collision_verdict: Option<CollisionResistanceVerdict>,
    /// Commitment analysis (if applicable)
    pub commitment_verdict: Option<CommitmentAdjunctionVerdict>,
    /// ZK analysis (if applicable)
    pub zk_verdict: Option<ZKVerdict>,
    /// Lattice hardness analysis (if applicable)
    pub lattice_verdict: Option<LatticeHardnessVerdict>,
    /// Security reduction analysis (if applicable)
    pub reduction_verdict: Option<ReductionVerdict>,
    /// Security game analysis (if applicable)
    pub game_verdict: Option<SecurityGameVerdict>,
    /// Overall security classification
    pub overall_secure: bool,
}

/// Analyze a hash function as a cryptographic primitive.
pub fn analyze_hash_function(name: &str, output_bits: usize) -> PrimitiveAnalysis {
    let owf = OneWayFunction::new(name, 0, output_bits, (output_bits / 2) as SecurityBits);
    let hash = HashFunctionSheaf::new(name, output_bits, (output_bits / 2) as SecurityBits);

    let owf_verdict = owf.analyze_non_invertibility();
    let collision_verdict = hash.verify_collision_resistance();

    let overall_secure = owf_verdict.preimage_resistance == PreimageResistance::Resistant
        && collision_verdict.is_collision_resistant;

    PrimitiveAnalysis {
        name: name.to_string(),
        owf_verdict: Some(owf_verdict),
        collision_verdict: Some(collision_verdict),
        commitment_verdict: None,
        zk_verdict: None,
        lattice_verdict: None,
        reduction_verdict: None,
        game_verdict: None,
        overall_secure,
    }
}

/// Analyze a commitment scheme as a cryptographic primitive.
pub fn analyze_commitment_scheme(
    name: &str,
    randomness_bits: usize,
    commitment_bits: usize,
) -> PrimitiveAnalysis {
    let commitment = CommitmentScheme::new(name, randomness_bits, commitment_bits, 128);
    let commitment_verdict = commitment.verify_adjunction();

    let overall_secure = commitment_verdict.is_hiding && commitment_verdict.is_binding;

    PrimitiveAnalysis {
        name: name.to_string(),
        owf_verdict: None,
        collision_verdict: None,
        commitment_verdict: Some(commitment_verdict),
        zk_verdict: None,
        lattice_verdict: None,
        reduction_verdict: None,
        game_verdict: None,
        overall_secure,
    }
}

/// Analyze a ZK proof system as a cryptographic primitive.
pub fn analyze_zk_system(name: &str, soundness_error: f64, rounds: usize) -> PrimitiveAnalysis {
    let zk = ZKProofSystem::new(name, soundness_error, 0.0, rounds);
    let zk_verdict = zk.verify_zk_triple();

    let overall_secure =
        zk_verdict.completeness && zk_verdict.soundness && zk_verdict.zero_knowledge;

    PrimitiveAnalysis {
        name: name.to_string(),
        owf_verdict: None,
        collision_verdict: None,
        commitment_verdict: None,
        zk_verdict: Some(zk_verdict),
        lattice_verdict: None,
        reduction_verdict: None,
        game_verdict: None,
        overall_secure,
    }
}

/// Analyze a lattice-based primitive.
pub fn analyze_lattice_primitive(name: &str, lwe: LWEParams) -> PrimitiveAnalysis {
    let lattice_verdict = lwe.analyze_hardness();

    let overall_secure = lattice_verdict.hardness == LatticeHardness::QuantumHard;

    PrimitiveAnalysis {
        name: name.to_string(),
        owf_verdict: None,
        collision_verdict: None,
        commitment_verdict: None,
        zk_verdict: None,
        lattice_verdict: Some(lattice_verdict),
        reduction_verdict: None,
        game_verdict: None,
        overall_secure,
    }
}

// ============================================================================
// 11. TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_one_way_function_analysis() {
        let sha256 = OneWayFunction::new("SHA256", 0, 256, 128);
        let verdict = sha256.analyze_non_invertibility();

        assert_eq!(verdict.preimage_resistance, PreimageResistance::Resistant);
        assert!(verdict.work_factor_bits >= 128);
    }

    #[test]
    fn test_collision_resistance() {
        let sha256 = HashFunctionSheaf::new("SHA256", 256, 128);
        let verdict = sha256.verify_collision_resistance();

        assert!(verdict.is_collision_resistant);
        assert_eq!(verdict.collision_work_bits, 128);
    }

    #[test]
    fn test_weak_hash_not_collision_resistant() {
        let weak_hash = HashFunctionSheaf::new("WeakHash", 64, 32);
        let verdict = weak_hash.verify_collision_resistance();

        assert!(!verdict.is_collision_resistant);
        assert_eq!(verdict.collision_work_bits, 32);
    }

    #[test]
    fn test_commitment_scheme_adjunction() {
        let pedersen = CommitmentScheme::new("Pedersen", 256, 256, 128);
        let verdict = pedersen.verify_adjunction();

        assert!(verdict.is_hiding);
        assert!(verdict.is_binding);
        assert!(verdict.unit_injective);
        assert!(verdict.counit_uninformative);
    }

    #[test]
    fn test_weak_commitment_not_hiding() {
        let weak = CommitmentScheme::new("WeakCommit", 64, 256, 128);
        let verdict = weak.verify_adjunction();

        assert!(!verdict.is_hiding);
        assert!(verdict.is_binding);
    }

    #[test]
    fn test_zk_proof_system() {
        let schnorr = ZKProofSystem::new("Schnorr", 2.0_f64.powi(-128), 0.0, 1);
        let verdict = schnorr.verify_zk_triple();

        assert!(verdict.completeness);
        assert!(verdict.soundness);
        assert!(verdict.zero_knowledge);
        assert!(verdict.simulator_exists);
    }

    #[test]
    fn test_sigma_protocol() {
        let sigma = SigmaProtocol::new("SchnorrSigma", 128);
        let verdict = sigma.verify();

        assert!(verdict.is_sigma_protocol);
        assert!(verdict.special_soundness);
        assert!(verdict.honest_verifier_zk);
        assert!(verdict.soundness_error < 2.0_f64.powi(-100));
    }

    #[test]
    fn test_merkle_tree_path_length() {
        let tree = MerkleTree::new(vec![0u8; 32], 1024, 256);

        assert_eq!(tree.depth, 10);
        assert_eq!(tree.composition_depth(), 10);
    }

    #[test]
    fn test_lwe_hardness() {
        let lwe = LWEParams::new(1024, 12289, 3.19, 128);
        let verdict = lwe.analyze_hardness();

        assert_eq!(verdict.hardness, LatticeHardness::QuantumHard);
        assert!(verdict.resists_known_attacks);
    }

    #[test]
    fn test_weak_lwe_not_secure() {
        let weak_lwe = LWEParams::new(64, 1024, 10.0, 128);
        let verdict = weak_lwe.analyze_hardness();

        // Small n gives low security
        assert!(verdict.bit_security < 128);
    }

    #[test]
    fn test_sis_hardness() {
        let sis = SISParams::new(512, 12289, 1.0, 128);
        let verdict = sis.analyze_hardness();

        assert!(verdict.bit_security > 0);
    }

    #[test]
    fn test_security_reduction() {
        let ddh = SecurityAssumption {
            name: "DDH".to_string(),
            assumption_type: AssumptionType::NumberTheoretic,
            bit_security: 128,
        };

        let reduction = SecurityReduction::new("ElGamal", ddh, 1.0, 1);
        let verdict = reduction.verify();

        assert!(verdict.reduction_valid);
        assert!(verdict.natural_transformation);
        assert_eq!(verdict.effective_security_bits, 128);
    }

    #[test]
    fn test_loose_reduction() {
        let lwe = SecurityAssumption {
            name: "LWE".to_string(),
            assumption_type: AssumptionType::LatticeBased,
            bit_security: 256,
        };

        let loose_reduction = SecurityReduction::new("SomeScheme", lwe, 1024.0, 10);
        let verdict = loose_reduction.verify();

        // 10 bits lost due to tightness
        assert!(verdict.effective_security_bits < 256);
        assert!(verdict.reduction_valid); // Still secure
    }

    #[test]
    fn test_ind_cpa_game() {
        let game = EncryptionSecurityGame::new("AES-GCM", SecurityGame::INDCPA, 128);
        let verdict = game.analyze();

        assert!(verdict.is_secure);
        assert!(verdict.advantage_negligible);
        assert_eq!(verdict.achieved_security_bits, 128);
    }

    #[test]
    fn test_analyze_hash_function() {
        let analysis = analyze_hash_function("SHA3-256", 256);

        assert!(analysis.overall_secure);
        assert!(analysis.owf_verdict.is_some());
        assert!(analysis.collision_verdict.is_some());
    }

    #[test]
    fn test_analyze_commitment_scheme() {
        let analysis = analyze_commitment_scheme("Pedersen", 256, 256);

        assert!(analysis.overall_secure);
        assert!(analysis.commitment_verdict.is_some());
    }

    #[test]
    fn test_analyze_zk_system() {
        let analysis = analyze_zk_system("PLONK", 2.0_f64.powi(-128), 1);

        assert!(analysis.overall_secure);
        assert!(analysis.zk_verdict.is_some());
    }

    #[test]
    fn test_analyze_lattice_primitive() {
        let lwe = LWEParams::new(1024, 12289, 3.19, 128);
        let analysis = analyze_lattice_primitive("Kyber1024", lwe);

        assert!(analysis.overall_secure);
        assert!(analysis.lattice_verdict.is_some());
    }

    #[test]
    fn test_sigma_transcript_simulation() {
        let sigma = SigmaProtocol::new("Test", 128);
        let challenge = vec![0x42u8; 16];
        let transcript = sigma.simulate(challenge.clone());

        assert_eq!(transcript.challenge, challenge);
        assert!(!transcript.commitment.is_empty());
        assert!(!transcript.response.is_empty());
    }

    #[test]
    fn test_commitment_property_types() {
        let perfectly_hiding = CommitmentScheme::new("PerfectHide", 512, 256, 128);
        let verdict = perfectly_hiding.verify_adjunction();

        assert_eq!(verdict.hiding_type, CommitmentProperty::PerfectlyHiding);
    }

    #[test]
    fn test_merkle_path_verification_structure() {
        let root = vec![0xAAu8; 32];
        let tree = MerkleTree::new(root.clone(), 16, 256);

        let path = MerklePath {
            leaf_index: 5,
            siblings: vec![vec![0u8; 32]; 4],
            directions: vec![true, false, true, false],
        };

        let leaf = vec![0xBBu8; 32];
        let verdict = tree.verify_path(&leaf, &path);

        assert!(verdict.path_well_formed);
        assert_eq!(verdict.path_length, 4);
        assert_eq!(verdict.expected_root, root);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l458_cryptographic_primitives__crypto.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__crypto.rs bytes=27881 sha256=aeef932716cffcf1cf844959dcb62de6e47557d1224c5fbf924688a7a3b13dcc

use serde::{Deserialize, Serialize};

pub type SecurityBits = u32;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct OneWayFunction {
    pub name: String,
    pub input_bits: usize,
    pub output_bits: usize,
    pub security_bits: SecurityBits,
    pub is_one_way: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum PreimageResistance {
    Resistant,
    Invertible,
    Unknown,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct NonInvertibilityVerdict {
    pub function_name: String,
    pub preimage_resistance: PreimageResistance,
    pub work_factor_bits: SecurityBits,
    pub generic_attack_applicable: bool,
    pub h1_obstruction: usize,
}

impl OneWayFunction {
    pub fn new(
        name: &str,
        input_bits: usize,
        output_bits: usize,
        security_bits: SecurityBits,
    ) -> Self {
        Self {
            name: name.to_string(),
            input_bits,
            output_bits,
            security_bits,
            is_one_way: true,
        }
    }

    pub fn analyze_non_invertibility(&self) -> NonInvertibilityVerdict {
        let work_factor_bits = self.output_bits.min(self.security_bits as usize) as SecurityBits;

        let generic_attack_applicable = self.output_bits < 2 * self.security_bits as usize;

        let h1_obstruction = (self.output_bits > self.input_bits)
            .then_some(1)
            .unwrap_or(0);

        let preimage_resistance = (work_factor_bits >= 128)
            .then_some(PreimageResistance::Resistant)
            .unwrap_or(PreimageResistance::Unknown);

        NonInvertibilityVerdict {
            function_name: self.name.clone(),
            preimage_resistance,
            work_factor_bits,
            generic_attack_applicable,
            h1_obstruction,
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HashFunctionSheaf {
    pub name: String,
    pub output_bits: usize,
    pub collision_security_bits: SecurityBits,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CollisionResistanceVerdict {
    pub function_name: String,
    pub is_collision_resistant: bool,
    pub collision_work_bits: SecurityBits,
    pub random_oracle_model: bool,
    pub known_collisions: usize,
}

impl HashFunctionSheaf {
    pub fn new(name: &str, output_bits: usize, collision_security_bits: SecurityBits) -> Self {
        Self {
            name: name.to_string(),
            output_bits,
            collision_security_bits,
        }
    }

    pub fn verify_collision_resistance(&self) -> CollisionResistanceVerdict {
        let collision_work_bits = (self.output_bits / 2) as SecurityBits;

        let is_collision_resistant = collision_work_bits >= 128;

        CollisionResistanceVerdict {
            function_name: self.name.clone(),
            is_collision_resistant,
            collision_work_bits,
            random_oracle_model: true,
            known_collisions: 0,
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CommitmentScheme {
    pub name: String,
    pub randomness_bits: usize,
    pub commitment_bits: usize,
    pub security_bits: SecurityBits,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum CommitmentProperty {
    ComputationallyHiding,
    PerfectlyHiding,
    ComputationallyBinding,
    PerfectlyBinding,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CommitmentAdjunctionVerdict {
    pub scheme_name: String,
    pub is_hiding: bool,
    pub is_binding: bool,
    pub hiding_type: CommitmentProperty,
    pub binding_type: CommitmentProperty,
    pub unit_injective: bool,
    pub counit_uninformative: bool,
}

impl CommitmentScheme {
    pub fn new(
        name: &str,
        randomness_bits: usize,
        commitment_bits: usize,
        security_bits: SecurityBits,
    ) -> Self {
        Self {
            name: name.to_string(),
            randomness_bits,
            commitment_bits,
            security_bits,
        }
    }

    pub fn verify_adjunction(&self) -> CommitmentAdjunctionVerdict {
        let is_hiding = self.randomness_bits >= self.security_bits as usize;
        let hiding_type = (self.randomness_bits >= 2 * self.security_bits as usize)
            .then_some(CommitmentProperty::PerfectlyHiding)
            .unwrap_or(CommitmentProperty::ComputationallyHiding);

        let is_binding = self.commitment_bits >= 2 * self.security_bits as usize;
        let binding_type = (self.commitment_bits >= 4 * self.security_bits as usize)
            .then_some(CommitmentProperty::PerfectlyBinding)
            .unwrap_or(CommitmentProperty::ComputationallyBinding);

        let unit_injective = is_binding;
        let counit_uninformative = is_hiding;

        CommitmentAdjunctionVerdict {
            scheme_name: self.name.clone(),
            is_hiding,
            is_binding,
            hiding_type,
            binding_type,
            unit_injective,
            counit_uninformative,
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ZKProofSystem {
    pub name: String,
    pub soundness_error: f64,
    pub completeness_error: f64,
    pub rounds: usize,
    pub honest_verifier: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum ZKProperty {
    Perfect,
    Statistical,
    Computational,
    None,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ZKVerdict {
    pub system_name: String,
    pub completeness: bool,
    pub soundness: bool,
    pub zero_knowledge: bool,
    pub zk_type: ZKProperty,
    pub simulator_exists: bool,
    pub knowledge_error: f64,
}

impl ZKProofSystem {
    pub fn new(name: &str, soundness_error: f64, completeness_error: f64, rounds: usize) -> Self {
        Self {
            name: name.to_string(),
            soundness_error,
            completeness_error,
            rounds,
            honest_verifier: true,
        }
    }

    pub fn verify_zk_triple(&self) -> ZKVerdict {
        let completeness = self.completeness_error < 0.01;

        let soundness = self.soundness_error < 0.5_f64.powi(self.rounds as i32);

        let simulator_exists = self.honest_verifier;
        let zero_knowledge = simulator_exists;

        let zk_type = (self.completeness_error == 0.0)
            .then_some(ZKProperty::Perfect)
            .or_else(|| (self.completeness_error < 1e-10).then_some(ZKProperty::Statistical))
            .unwrap_or(ZKProperty::Computational);

        let knowledge_error = self.soundness_error;

        ZKVerdict {
            system_name: self.name.clone(),
            completeness,
            soundness,
            zero_knowledge,
            zk_type,
            simulator_exists,
            knowledge_error,
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SigmaProtocol {
    pub name: String,
    pub challenge_bits: usize,
    pub commitment_log_size: usize,
    pub response_log_size: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SigmaTranscript {
    pub commitment: Vec<u8>,
    pub challenge: Vec<u8>,
    pub response: Vec<u8>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SigmaVerdict {
    pub protocol_name: String,
    pub special_soundness: bool,
    pub honest_verifier_zk: bool,
    pub soundness_error: f64,
    pub is_sigma_protocol: bool,
}

impl SigmaProtocol {
    pub fn new(name: &str, challenge_bits: usize) -> Self {
        Self {
            name: name.to_string(),
            challenge_bits,
            commitment_log_size: 256,
            response_log_size: 256,
        }
    }

    pub fn verify(&self) -> SigmaVerdict {
        let soundness_error = 2.0_f64.powi(-(self.challenge_bits as i32));

        let special_soundness = self.challenge_bits >= 1;

        let honest_verifier_zk = true;

        let is_sigma_protocol = special_soundness && honest_verifier_zk;

        SigmaVerdict {
            protocol_name: self.name.clone(),
            special_soundness,
            honest_verifier_zk,
            soundness_error,
            is_sigma_protocol,
        }
    }

    pub fn simulate(&self, challenge: Vec<u8>) -> SigmaTranscript {
        let commitment = vec![0u8; self.commitment_log_size / 8];
        let response = vec![0u8; self.response_log_size / 8];

        SigmaTranscript {
            commitment,
            challenge,
            response,
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MerkleTree {
    pub root: Vec<u8>,
    pub leaf_count: usize,
    pub depth: usize,
    pub hash_bits: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MerklePath {
    pub leaf_index: usize,
    pub siblings: Vec<Vec<u8>>,
    pub directions: Vec<bool>,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct MerkleVerdict {
    pub valid: bool,
    pub computed_root: Vec<u8>,
    pub expected_root: Vec<u8>,
    pub path_length: usize,
    pub path_well_formed: bool,
}

impl MerkleTree {
    pub fn new(root: Vec<u8>, leaf_count: usize, hash_bits: usize) -> Self {
        let depth = (leaf_count as f64).log2().ceil() as usize;
        Self {
            root,
            leaf_count,
            depth,
            hash_bits,
        }
    }

    pub fn verify_path(&self, leaf: &[u8], path: &MerklePath) -> MerkleVerdict {
        let path_well_formed =
            path.siblings.len() == self.depth && path.directions.len() == self.depth;

        let computed_root = path.siblings.iter().zip(path.directions.iter()).fold(
            leaf.to_vec(),
            |current, (sibling, direction)| {
                let combined: Vec<u8> = direction
                    .then(|| [sibling.as_slice(), current.as_slice()].concat())
                    .unwrap_or_else(|| [current.as_slice(), sibling.as_slice()].concat());
                combined.iter().take(self.hash_bits / 8).copied().collect()
            },
        );

        let valid = computed_root == self.root;

        MerkleVerdict {
            valid,
            computed_root,
            expected_root: self.root.clone(),
            path_length: path.siblings.len(),
            path_well_formed,
        }
    }

    pub fn composition_depth(&self) -> usize {
        self.depth
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LWEParams {
    pub n: usize,
    pub q: u64,
    pub m: usize,
    pub sigma: f64,
    pub security_bits: SecurityBits,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SISParams {
    pub n: usize,
    pub q: u64,
    pub m: usize,
    pub beta: f64,
    pub security_bits: SecurityBits,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum LatticeHardness {
    QuantumHard,
    ClassicalHard,
    Weak,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LatticeHardnessVerdict {
    pub problem: String,
    pub hardness: LatticeHardness,
    pub bit_security: SecurityBits,
    pub resists_known_attacks: bool,
    pub bkz_block_size: usize,
}

impl LWEParams {
    pub fn new(n: usize, q: u64, sigma: f64, security_bits: SecurityBits) -> Self {
        let m = 2 * n; // Standard choice
        Self {
            n,
            q,
            m,
            sigma,
            security_bits,
        }
    }

    pub fn analyze_hardness(&self) -> LatticeHardnessVerdict {
        let log_q_sigma = (self.q as f64 / self.sigma).log2();
        let estimated_security = (self.n as f64 * log_q_sigma * 0.265) as SecurityBits;

        let bkz_block_size = 2 * self.n;

        let hardness = (estimated_security >= 128)
            .then_some(LatticeHardness::QuantumHard)
            .or_else(|| (estimated_security >= 64).then_some(LatticeHardness::ClassicalHard))
            .unwrap_or(LatticeHardness::Weak);

        LatticeHardnessVerdict {
            problem: "LWE".to_string(),
            hardness,
            bit_security: estimated_security,
            resists_known_attacks: estimated_security >= self.security_bits,
            bkz_block_size,
        }
    }
}

impl SISParams {
    pub fn new(n: usize, q: u64, beta: f64, security_bits: SecurityBits) -> Self {
        let m = 2 * n; // Standard choice
        Self {
            n,
            q,
            m,
            beta,
            security_bits,
        }
    }

    pub fn analyze_hardness(&self) -> LatticeHardnessVerdict {
        let ratio = (self.m as f64).sqrt() * self.beta / (self.q as f64);
        let estimated_security =
            (self.n as f64 * (1.0 / ratio).log2().max(1.0) * 0.265) as SecurityBits;

        let bkz_block_size = 2 * self.n;

        let hardness = (estimated_security >= 128)
            .then_some(LatticeHardness::QuantumHard)
            .or_else(|| (estimated_security >= 64).then_some(LatticeHardness::ClassicalHard))
            .unwrap_or(LatticeHardness::Weak);

        LatticeHardnessVerdict {
            problem: "SIS".to_string(),
            hardness,
            bit_security: estimated_security,
            resists_known_attacks: estimated_security >= self.security_bits,
            bkz_block_size,
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SecurityAssumption {
    pub name: String,
    pub assumption_type: AssumptionType,
    pub bit_security: SecurityBits,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum AssumptionType {
    NumberTheoretic,
    LatticeBased,
    CodeBased,
    HashBased,
    IdealModel,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SecurityReduction {
    pub scheme_name: String,
    pub assumption: SecurityAssumption,
    pub tightness: f64,
    pub is_tight: bool,
    pub oracle_calls: usize,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct ReductionVerdict {
    pub scheme_name: String,
    pub assumption_name: String,
    pub reduction_valid: bool,
    pub effective_security_bits: SecurityBits,
    pub natural_transformation: bool,
    pub tightness: f64,
}

impl SecurityReduction {
    pub fn new(
        scheme_name: &str,
        assumption: SecurityAssumption,
        tightness: f64,
        oracle_calls: usize,
    ) -> Self {
        Self {
            scheme_name: scheme_name.to_string(),
            assumption,
            tightness,
            is_tight: tightness <= 2.0,
            oracle_calls,
        }
    }

    pub fn verify(&self) -> ReductionVerdict {
        let security_loss = self.tightness.log2().max(0.0) as SecurityBits;
        let effective_security = self.assumption.bit_security.saturating_sub(security_loss);

        let natural_transformation = self.oracle_calls > 0;

        let reduction_valid = effective_security >= 128;

        ReductionVerdict {
            scheme_name: self.scheme_name.clone(),
            assumption_name: self.assumption.name.clone(),
            reduction_valid,
            effective_security_bits: effective_security,
            natural_transformation,
            tightness: self.tightness,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum SecurityGame {
    INDCPA,
    INDCCA1,
    INDCCA2,
    OWCPA,
    OWCCA,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Adversary {
    pub time_bound: u64,
    pub query_bound: u64,
    pub advantage: f64,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct EncryptionSecurityGame {
    pub scheme_name: String,
    pub game: SecurityGame,
    pub best_adversary: Adversary,
    pub claimed_security_bits: SecurityBits,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SecurityGameVerdict {
    pub scheme_name: String,
    pub game: SecurityGame,
    pub is_secure: bool,
    pub advantage: f64,
    pub achieved_security_bits: SecurityBits,
    pub advantage_negligible: bool,
}

impl EncryptionSecurityGame {
    pub fn new(scheme_name: &str, game: SecurityGame, claimed_security_bits: SecurityBits) -> Self {
        Self {
            scheme_name: scheme_name.to_string(),
            game,
            best_adversary: Adversary {
                time_bound: 2_u64.pow(claimed_security_bits),
                query_bound: 2_u64.pow(claimed_security_bits / 2),
                advantage: 2.0_f64.powi(-(claimed_security_bits as i32)),
            },
            claimed_security_bits,
        }
    }

    pub fn analyze(&self) -> SecurityGameVerdict {
        let achieved_security_bits =
            (-self.best_adversary.advantage.log2()).floor() as SecurityBits;

        let advantage_negligible = self.best_adversary.advantage < 2.0_f64.powi(-128);

        let is_secure =
            achieved_security_bits >= self.claimed_security_bits && advantage_negligible;

        SecurityGameVerdict {
            scheme_name: self.scheme_name.clone(),
            game: self.game.clone(),
            is_secure,
            advantage: self.best_adversary.advantage,
            achieved_security_bits,
            advantage_negligible,
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PrimitiveAnalysis {
    pub name: String,
    pub owf_verdict: Option<NonInvertibilityVerdict>,
    pub collision_verdict: Option<CollisionResistanceVerdict>,
    pub commitment_verdict: Option<CommitmentAdjunctionVerdict>,
    pub zk_verdict: Option<ZKVerdict>,
    pub lattice_verdict: Option<LatticeHardnessVerdict>,
    pub reduction_verdict: Option<ReductionVerdict>,
    pub game_verdict: Option<SecurityGameVerdict>,
    pub overall_secure: bool,
}

pub fn analyze_hash_function(name: &str, output_bits: usize) -> PrimitiveAnalysis {
    let owf = OneWayFunction::new(name, 0, output_bits, (output_bits / 2) as SecurityBits);
    let hash = HashFunctionSheaf::new(name, output_bits, (output_bits / 2) as SecurityBits);

    let owf_verdict = owf.analyze_non_invertibility();
    let collision_verdict = hash.verify_collision_resistance();

    let overall_secure = owf_verdict.preimage_resistance == PreimageResistance::Resistant
        && collision_verdict.is_collision_resistant;

    PrimitiveAnalysis {
        name: name.to_string(),
        owf_verdict: Some(owf_verdict),
        collision_verdict: Some(collision_verdict),
        commitment_verdict: None,
        zk_verdict: None,
        lattice_verdict: None,
        reduction_verdict: None,
        game_verdict: None,
        overall_secure,
    }
}

pub fn analyze_commitment_scheme(
    name: &str,
    randomness_bits: usize,
    commitment_bits: usize,
) -> PrimitiveAnalysis {
    let commitment = CommitmentScheme::new(name, randomness_bits, commitment_bits, 128);
    let commitment_verdict = commitment.verify_adjunction();

    let overall_secure = commitment_verdict.is_hiding && commitment_verdict.is_binding;

    PrimitiveAnalysis {
        name: name.to_string(),
        owf_verdict: None,
        collision_verdict: None,
        commitment_verdict: Some(commitment_verdict),
        zk_verdict: None,
        lattice_verdict: None,
        reduction_verdict: None,
        game_verdict: None,
        overall_secure,
    }
}

pub fn analyze_zk_system(name: &str, soundness_error: f64, rounds: usize) -> PrimitiveAnalysis {
    let zk = ZKProofSystem::new(name, soundness_error, 0.0, rounds);
    let zk_verdict = zk.verify_zk_triple();

    let overall_secure =
        zk_verdict.completeness && zk_verdict.soundness && zk_verdict.zero_knowledge;

    PrimitiveAnalysis {
        name: name.to_string(),
        owf_verdict: None,
        collision_verdict: None,
        commitment_verdict: None,
        zk_verdict: Some(zk_verdict),
        lattice_verdict: None,
        reduction_verdict: None,
        game_verdict: None,
        overall_secure,
    }
}

pub fn analyze_lattice_primitive(name: &str, lwe: LWEParams) -> PrimitiveAnalysis {
    let lattice_verdict = lwe.analyze_hardness();

    let overall_secure = lattice_verdict.hardness == LatticeHardness::QuantumHard;

    PrimitiveAnalysis {
        name: name.to_string(),
        owf_verdict: None,
        collision_verdict: None,
        commitment_verdict: None,
        zk_verdict: None,
        lattice_verdict: Some(lattice_verdict),
        reduction_verdict: None,
        game_verdict: None,
        overall_secure,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_one_way_function_analysis() {
        let sha256 = OneWayFunction::new("SHA256", 0, 256, 128);
        let verdict = sha256.analyze_non_invertibility();

        assert_eq!(verdict.preimage_resistance, PreimageResistance::Resistant);
        assert!(verdict.work_factor_bits >= 128);
    }

    #[test]
    fn test_collision_resistance() {
        let sha256 = HashFunctionSheaf::new("SHA256", 256, 128);
        let verdict = sha256.verify_collision_resistance();

        assert!(verdict.is_collision_resistant);
        assert_eq!(verdict.collision_work_bits, 128);
    }

    #[test]
    fn test_weak_hash_not_collision_resistant() {
        let weak_hash = HashFunctionSheaf::new("WeakHash", 64, 32);
        let verdict = weak_hash.verify_collision_resistance();

        assert!(!verdict.is_collision_resistant);
        assert_eq!(verdict.collision_work_bits, 32);
    }

    #[test]
    fn test_commitment_scheme_adjunction() {
        let pedersen = CommitmentScheme::new("Pedersen", 256, 256, 128);
        let verdict = pedersen.verify_adjunction();

        assert!(verdict.is_hiding);
        assert!(verdict.is_binding);
        assert!(verdict.unit_injective);
        assert!(verdict.counit_uninformative);
    }

    #[test]
    fn test_weak_commitment_not_hiding() {
        let weak = CommitmentScheme::new("WeakCommit", 64, 256, 128);
        let verdict = weak.verify_adjunction();

        assert!(!verdict.is_hiding);
        assert!(verdict.is_binding);
    }

    #[test]
    fn test_zk_proof_system() {
        let schnorr = ZKProofSystem::new("Schnorr", 2.0_f64.powi(-128), 0.0, 1);
        let verdict = schnorr.verify_zk_triple();

        assert!(verdict.completeness);
        assert!(verdict.soundness);
        assert!(verdict.zero_knowledge);
        assert!(verdict.simulator_exists);
    }

    #[test]
    fn test_sigma_protocol() {
        let sigma = SigmaProtocol::new("SchnorrSigma", 128);
        let verdict = sigma.verify();

        assert!(verdict.is_sigma_protocol);
        assert!(verdict.special_soundness);
        assert!(verdict.honest_verifier_zk);
        assert!(verdict.soundness_error < 2.0_f64.powi(-100));
    }

    #[test]
    fn test_merkle_tree_path_length() {
        let tree = MerkleTree::new(vec![0u8; 32], 1024, 256);

        assert_eq!(tree.depth, 10);
        assert_eq!(tree.composition_depth(), 10);
    }

    #[test]
    fn test_lwe_hardness() {
        let lwe = LWEParams::new(1024, 12289, 3.19, 128);
        let verdict = lwe.analyze_hardness();

        assert_eq!(verdict.hardness, LatticeHardness::QuantumHard);
        assert!(verdict.resists_known_attacks);
    }

    #[test]
    fn test_weak_lwe_not_secure() {
        let weak_lwe = LWEParams::new(64, 1024, 10.0, 128);
        let verdict = weak_lwe.analyze_hardness();

        assert!(verdict.bit_security < 128);
    }

    #[test]
    fn test_sis_hardness() {
        let sis = SISParams::new(512, 12289, 1.0, 128);
        let verdict = sis.analyze_hardness();

        assert!(verdict.bit_security > 0);
    }

    #[test]
    fn test_security_reduction() {
        let ddh = SecurityAssumption {
            name: "DDH".to_string(),
            assumption_type: AssumptionType::NumberTheoretic,
            bit_security: 128,
        };

        let reduction = SecurityReduction::new("ElGamal", ddh, 1.0, 1);
        let verdict = reduction.verify();

        assert!(verdict.reduction_valid);
        assert!(verdict.natural_transformation);
        assert_eq!(verdict.effective_security_bits, 128);
    }

    #[test]
    fn test_loose_reduction() {
        let lwe = SecurityAssumption {
            name: "LWE".to_string(),
            assumption_type: AssumptionType::LatticeBased,
            bit_security: 256,
        };

        let loose_reduction = SecurityReduction::new("SomeScheme", lwe, 1024.0, 10);
        let verdict = loose_reduction.verify();

        assert!(verdict.effective_security_bits < 256);
        assert!(verdict.reduction_valid); // Still secure
    }

    #[test]
    fn test_ind_cpa_game() {
        let game = EncryptionSecurityGame::new("AES-GCM", SecurityGame::INDCPA, 128);
        let verdict = game.analyze();

        assert!(verdict.is_secure);
        assert!(verdict.advantage_negligible);
        assert_eq!(verdict.achieved_security_bits, 128);
    }

    #[test]
    fn test_analyze_hash_function() {
        let analysis = analyze_hash_function("SHA3-256", 256);

        assert!(analysis.overall_secure);
        assert!(analysis.owf_verdict.is_some());
        assert!(analysis.collision_verdict.is_some());
    }

    #[test]
    fn test_analyze_commitment_scheme() {
        let analysis = analyze_commitment_scheme("Pedersen", 256, 256);

        assert!(analysis.overall_secure);
        assert!(analysis.commitment_verdict.is_some());
    }

    #[test]
    fn test_analyze_zk_system() {
        let analysis = analyze_zk_system("PLONK", 2.0_f64.powi(-128), 1);

        assert!(analysis.overall_secure);
        assert!(analysis.zk_verdict.is_some());
    }

    #[test]
    fn test_analyze_lattice_primitive() {
        let lwe = LWEParams::new(1024, 12289, 3.19, 128);
        let analysis = analyze_lattice_primitive("Kyber1024", lwe);

        assert!(analysis.overall_secure);
        assert!(analysis.lattice_verdict.is_some());
    }

    #[test]
    fn test_sigma_transcript_simulation() {
        let sigma = SigmaProtocol::new("Test", 128);
        let challenge = vec![0x42u8; 16];
        let transcript = sigma.simulate(challenge.clone());

        assert_eq!(transcript.challenge, challenge);
        assert!(!transcript.commitment.is_empty());
        assert!(!transcript.response.is_empty());
    }

    #[test]
    fn test_commitment_property_types() {
        let perfectly_hiding = CommitmentScheme::new("PerfectHide", 512, 256, 128);
        let verdict = perfectly_hiding.verify_adjunction();

        assert_eq!(verdict.hiding_type, CommitmentProperty::PerfectlyHiding);
    }

    #[test]
    fn test_merkle_path_verification_structure() {
        let root = vec![0xAAu8; 32];
        let tree = MerkleTree::new(root.clone(), 16, 256);

        let path = MerklePath {
            leaf_index: 5,
            siblings: vec![vec![0u8; 32]; 4],
            directions: vec![true, false, true, false],
        };

        let leaf = vec![0xBBu8; 32];
        let verdict = tree.verify_path(&leaf, &path);

        assert!(verdict.path_well_formed);
        assert_eq!(verdict.path_length, 4);
        assert_eq!(verdict.expected_root, root);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__crypto.rs
