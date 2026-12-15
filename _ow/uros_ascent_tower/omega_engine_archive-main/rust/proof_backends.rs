// --- begin source: omega_engine_v0.1.0__obstruction_engine__distributed__proof_backends.rs bytes=32495 sha256=c200206158bc18a7c15ed975e6fea3276e56d03dda46f788f8e1788a5db7e8bc
//! SNARK/STARK/Halo2/Nova proof backend contracts.
//!
//! Extends the existing `ProofValidator` trait with typed proof-system
//! backends that model ZK verification semantics. Each backend defines:
//!   - a typed proof representation
//!   - a verification key
//!   - public inputs
//!   - a pure `verify` function with explicit accept/reject
//!
//! These are **structural contracts**, not full cryptographic
//! implementations. BLAKE3 is used as the commitment binding.
//! Real cryptographic backends (bellman, halo2-proofs, etc.) can be
//! plugged in by implementing the same `ProofSystem` trait.
//!
//! ## Integration with existing infrastructure
//!
//! Each `ProofSystem` impl wraps into `ProofSystemValidator<P>` which
//! implements `ProofValidator`, composing with the existing
//! `DistributedValidationCoordinator` quorum system.

use crate::obstruction_engine::distributed::identity::WorkerId;
use super::proof_validation::{
    Blake3Hex, ProofValidationTask, ProofValidator, ValidationReason,
    WorkerValidationReport,
};
use serde::{Deserialize, Serialize};
use std::fmt::Debug;

// ════════════════════════════════════════════════════════════════
// Core types
// ════════════════════════════════════════════════════════════════

/// Identifies which proof system produced a proof.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ProofSystemId {
    /// Groth16-style: pairing-based, constant-size proof.
    Snark,
    /// FRI-based: transparent, post-quantum, larger proof.
    Stark,
    /// IPA-based with accumulation: no trusted setup, recursive-friendly.
    Halo2,
    /// IVC folding scheme: incremental verifiable computation.
    Nova,
}

/// Typed reason for backend verification outcome.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ProofVerificationReason {
    Verified,
    CommitmentMismatch,
    DegreeBoundExceeded,
    ColumnCountMismatch,
    StepBelowMinimum,
    StepMismatch,
    AccumulatorMismatch,
}

/// Result of proof verification.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ProofVerificationResult {
    pub system: ProofSystemId,
    pub accepted: bool,
    pub reason: ProofVerificationReason,
}

/// Unified proof system trait.
///
/// Each backend implements typed proof/key/input representations
/// and a pure verification function.
pub trait ProofSystem: Debug {
    type Proof: Clone + Debug + Serialize;
    type VerificationKey: Clone + Debug + Serialize;
    type PublicInput: Clone + Debug + Serialize;

    fn system_id(&self) -> ProofSystemId;

    fn verify(
        &self,
        vk: &Self::VerificationKey,
        proof: &Self::Proof,
        public_inputs: &Self::PublicInput,
    ) -> ProofVerificationResult;
}

// ════════════════════════════════════════════════════════════════
// Backend 1: SNARK (Groth16-style)
// ════════════════════════════════════════════════════════════════

/// Groth16-style proof: three group element commitments.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SnarkProof {
    /// Commitment to witness polynomial A.
    pub proof_a: Vec<u8>,
    /// Commitment to witness polynomial B.
    pub proof_b: Vec<u8>,
    /// Commitment to witness polynomial C.
    pub proof_c: Vec<u8>,
}

/// Verification key containing the circuit commitment.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SnarkVerificationKey {
    /// BLAKE3 hash of the circuit description.
    pub circuit_hash: String,
}

/// Public inputs to the SNARK circuit.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SnarkPublicInput {
    pub field_elements: Vec<u64>,
}

/// Structural placeholder for a Groth16-style verifier.
///
/// This checks a deterministic commitment relation only; it is not a pairing check.
/// Real cryptographic verification requires a pairing library (e.g. bellman).
#[derive(Debug, Clone)]
pub struct SnarkBackend;

const SNARK_STRUCTURAL_DOMAIN: &[u8] = b"OMEGA_SNARK_STRUCTURAL_V1";

impl ProofSystem for SnarkBackend {
    type Proof = SnarkProof;
    type VerificationKey = SnarkVerificationKey;
    type PublicInput = SnarkPublicInput;

    fn system_id(&self) -> ProofSystemId {
        ProofSystemId::Snark
    }

    fn verify(
        &self,
        vk: &SnarkVerificationKey,
        proof: &SnarkProof,
        public_inputs: &SnarkPublicInput,
    ) -> ProofVerificationResult {
        let mut hasher = blake3::Hasher::new();
        hasher.update(SNARK_STRUCTURAL_DOMAIN);
        hasher.update(&proof.proof_a);
        hasher.update(&proof.proof_b);
        hasher.update(&proof.proof_c);
        for elem in &public_inputs.field_elements {
            hasher.update(&elem.to_le_bytes());
        }
        let computed = hasher.finalize().to_hex().to_string();

        let accepted = computed == vk.circuit_hash;
        ProofVerificationResult {
            system: ProofSystemId::Snark,
            accepted,
            reason: if accepted {
                ProofVerificationReason::Verified
            } else {
                ProofVerificationReason::CommitmentMismatch
            },
        }
    }
}

// ════════════════════════════════════════════════════════════════
// Backend 2: STARK (FRI-based)
// ════════════════════════════════════════════════════════════════

/// FRI-based proof: Merkle root + query commitments + degree bound.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StarkProof {
    /// Merkle root of the evaluation domain.
    pub merkle_root: Vec<u8>,
    /// FRI query layer commitments.
    pub fri_commitments: Vec<Vec<u8>>,
    /// Claimed polynomial degree.
    pub claimed_degree: usize,
}

/// STARK verification key with degree bound.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StarkVerificationKey {
    /// Maximum allowed polynomial degree.
    pub max_degree: usize,
    /// Expected Merkle root commitment.
    pub expected_root_hash: String,
}

/// Public inputs for STARK verification.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StarkPublicInput {
    pub boundary_values: Vec<u64>,
}

/// Structural placeholder for a FRI-based verifier.
///
/// Checks degree bound and Merkle root commitment only.
/// Real STARK verification requires a FRI library.
#[derive(Debug, Clone)]
pub struct StarkBackend;

const STARK_STRUCTURAL_DOMAIN: &[u8] = b"OMEGA_STARK_STRUCTURAL_V1";

impl ProofSystem for StarkBackend {
    type Proof = StarkProof;
    type VerificationKey = StarkVerificationKey;
    type PublicInput = StarkPublicInput;

    fn system_id(&self) -> ProofSystemId {
        ProofSystemId::Stark
    }

    fn verify(
        &self,
        vk: &StarkVerificationKey,
        proof: &StarkProof,
        _public_inputs: &StarkPublicInput,
    ) -> ProofVerificationResult {
        if proof.claimed_degree > vk.max_degree {
            return ProofVerificationResult {
                system: ProofSystemId::Stark,
                accepted: false,
                reason: ProofVerificationReason::DegreeBoundExceeded,
            };
        }

        let mut hasher = blake3::Hasher::new();
        hasher.update(STARK_STRUCTURAL_DOMAIN);
        hasher.update(&proof.merkle_root);
        let root_hash = hasher.finalize().to_hex().to_string();
        let accepted = root_hash == vk.expected_root_hash;

        ProofVerificationResult {
            system: ProofSystemId::Stark,
            accepted,
            reason: if accepted {
                ProofVerificationReason::Verified
            } else {
                ProofVerificationReason::CommitmentMismatch
            },
        }
    }
}

// ════════════════════════════════════════════════════════════════
// Backend 3: Halo2 (IPA-based accumulation)
// ════════════════════════════════════════════════════════════════

/// Halo2 proof: accumulator + instance columns.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Halo2Proof {
    /// IPA accumulator commitment bytes.
    pub accumulator: Vec<u8>,
    /// Instance column values (public inputs).
    pub instance_columns: Vec<Vec<u64>>,
}

/// Halo2 verification key.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Halo2VerificationKey {
    /// Expected number of instance columns.
    pub expected_num_columns: usize,
    /// Expected BLAKE3 of accumulator + flattened columns.
    pub commitment_hash: String,
}

/// Public inputs for Halo2 (carried inside proof as instance columns).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Halo2PublicInput;

/// Structural placeholder for an IPA-based accumulation verifier.
///
/// Checks column count and accumulator commitment only.
/// Real Halo2 verification requires halo2-proofs.
#[derive(Debug, Clone)]
pub struct Halo2Backend;

const HALO2_STRUCTURAL_DOMAIN: &[u8] = b"OMEGA_HALO2_STRUCTURAL_V1";

impl ProofSystem for Halo2Backend {
    type Proof = Halo2Proof;
    type VerificationKey = Halo2VerificationKey;
    type PublicInput = Halo2PublicInput;

    fn system_id(&self) -> ProofSystemId {
        ProofSystemId::Halo2
    }

    fn verify(
        &self,
        vk: &Halo2VerificationKey,
        proof: &Halo2Proof,
        _public_inputs: &Halo2PublicInput,
    ) -> ProofVerificationResult {
        if proof.instance_columns.len() != vk.expected_num_columns {
            return ProofVerificationResult {
                system: ProofSystemId::Halo2,
                accepted: false,
                reason: ProofVerificationReason::ColumnCountMismatch,
            };
        }

        let mut hasher = blake3::Hasher::new();
        hasher.update(HALO2_STRUCTURAL_DOMAIN);
        hasher.update(&proof.accumulator);
        for col in &proof.instance_columns {
            for val in col {
                hasher.update(&val.to_le_bytes());
            }
        }
        let computed = hasher.finalize().to_hex().to_string();
        let accepted = computed == vk.commitment_hash;

        ProofVerificationResult {
            system: ProofSystemId::Halo2,
            accepted,
            reason: if accepted {
                ProofVerificationReason::Verified
            } else {
                ProofVerificationReason::AccumulatorMismatch
            },
        }
    }
}

// ════════════════════════════════════════════════════════════════
// Backend 4: Nova (IVC folding)
// ════════════════════════════════════════════════════════════════

/// Nova IVC proof: step counter + accumulator pair.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NovaProof {
    /// Current IVC step number (must be monotonically increasing).
    pub step: u64,
    /// Running instance accumulator.
    pub running_accumulator: Vec<u8>,
    /// Incoming instance accumulator from the folded step.
    pub incoming_accumulator: Vec<u8>,
}

/// Nova verification key.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NovaVerificationKey {
    /// Minimum required step number.
    pub min_step: u64,
    /// BLAKE3 hash of (running || incoming) for chain verification.
    pub expected_fold_hash: String,
}

/// Public inputs for Nova (step is the public counter).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NovaPublicInput {
    pub expected_step: u64,
}

/// Structural placeholder for a Nova IVC folding verifier.
///
/// Checks step monotonicity, step match, and fold-hash commitment only.
/// Real Nova verification requires nova-snark.
#[derive(Debug, Clone)]
pub struct NovaBackend;

const NOVA_STRUCTURAL_DOMAIN: &[u8] = b"OMEGA_NOVA_STRUCTURAL_V1";

impl ProofSystem for NovaBackend {
    type Proof = NovaProof;
    type VerificationKey = NovaVerificationKey;
    type PublicInput = NovaPublicInput;

    fn system_id(&self) -> ProofSystemId {
        ProofSystemId::Nova
    }

    fn verify(
        &self,
        vk: &NovaVerificationKey,
        proof: &NovaProof,
        public_inputs: &NovaPublicInput,
    ) -> ProofVerificationResult {
        if proof.step < vk.min_step {
            return ProofVerificationResult {
                system: ProofSystemId::Nova,
                accepted: false,
                reason: ProofVerificationReason::StepBelowMinimum,
            };
        }

        if proof.step != public_inputs.expected_step {
            return ProofVerificationResult {
                system: ProofSystemId::Nova,
                accepted: false,
                reason: ProofVerificationReason::StepMismatch,
            };
        }

        let mut hasher = blake3::Hasher::new();
        hasher.update(NOVA_STRUCTURAL_DOMAIN);
        hasher.update(&proof.running_accumulator);
        hasher.update(&proof.incoming_accumulator);
        let computed = hasher.finalize().to_hex().to_string();
        let accepted = computed == vk.expected_fold_hash;

        ProofVerificationResult {
            system: ProofSystemId::Nova,
            accepted,
            reason: if accepted {
                ProofVerificationReason::Verified
            } else {
                ProofVerificationReason::AccumulatorMismatch
            },
        }
    }
}

// ════════════════════════════════════════════════════════════════
// ProofValidator adapter
// ════════════════════════════════════════════════════════════════

/// Adapts any `ProofSystem` into the existing `ProofValidator` trait
/// used by `DistributedValidationCoordinator`.
///
/// The adapter deserializes the task payload as JSON containing the
/// proof, verification key, and public inputs, then delegates to the
/// backend's `verify` method.
#[derive(Debug)]
pub struct ProofSystemValidator<P: ProofSystem> {
    pub backend: P,
}

impl<P: ProofSystem> ProofSystemValidator<P>
where
    P::Proof: for<'de> Deserialize<'de>,
    P::VerificationKey: for<'de> Deserialize<'de> + Serialize,
    P::PublicInput: for<'de> Deserialize<'de> + Serialize,
{
    pub fn new(backend: P) -> Self {
        Self { backend }
    }
}

/// Serializable envelope for proof system payloads.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProofEnvelope<Proof, Vk, Pi> {
    pub proof: Proof,
    pub verification_key: Vk,
    pub public_inputs: Pi,
}

impl<P: ProofSystem> ProofValidator for ProofSystemValidator<P>
where
    P::Proof: for<'de> Deserialize<'de>,
    P::VerificationKey: for<'de> Deserialize<'de> + Serialize,
    P::PublicInput: for<'de> Deserialize<'de> + Serialize,
{
    fn validate(&self, worker_id: &WorkerId, task: &ProofValidationTask) -> WorkerValidationReport {
        use super::proof_validation::hash_proof_payload;

        // Gate: reject malformed expected hash before computing.
        if !task.expected_blake3.is_valid() {
            return WorkerValidationReport {
                worker_id: worker_id.clone(),
                task_id: task.task_id.clone(),
                accepted: false,
                observed_blake3: Blake3Hex(String::new()),
                reason: ValidationReason::MalformedExpectedHash,
                backend_reason: None,
            };
        }

        // Check domain-separated BLAKE3 payload commitment.
        let observed_blake3 = hash_proof_payload(&task.payload);
        if observed_blake3 != task.expected_blake3 {
            return WorkerValidationReport {
                worker_id: worker_id.clone(),
                task_id: task.task_id.clone(),
                accepted: false,
                observed_blake3,
                reason: ValidationReason::PayloadCommitmentMismatch,
                backend_reason: None,
            };
        }

        // Deserialize envelope.
        let envelope: ProofEnvelope<P::Proof, P::VerificationKey, P::PublicInput> =
            match serde_json::from_slice(&task.payload) {
                Ok(e) => e,
                Err(_) => {
                    return WorkerValidationReport {
                        worker_id: worker_id.clone(),
                        task_id: task.task_id.clone(),
                        accepted: false,
                        observed_blake3,
                        reason: ValidationReason::DeserializationFailed,
                        backend_reason: None,
                    };
                }
            };

        // Delegate to backend verification.
        let result = self.backend.verify(
            &envelope.verification_key,
            &envelope.proof,
            &envelope.public_inputs,
        );

        WorkerValidationReport {
            worker_id: worker_id.clone(),
            task_id: task.task_id.clone(),
            accepted: result.accepted,
            observed_blake3,
            reason: if result.accepted {
                ValidationReason::SemanticProofVerified
            } else {
                ValidationReason::SemanticProofRejected
            },
            backend_reason: Some(format!("{:?}", result.reason)),
        }
    }
}

// ════════════════════════════════════════════════════════════════
// Helpers for building valid proofs (used in tests + examples)
// ════════════════════════════════════════════════════════════════

/// Compute the SNARK circuit hash for a given proof + public inputs.
pub fn compute_snark_circuit_hash(proof: &SnarkProof, inputs: &SnarkPublicInput) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(SNARK_STRUCTURAL_DOMAIN);
    hasher.update(&proof.proof_a);
    hasher.update(&proof.proof_b);
    hasher.update(&proof.proof_c);
    for elem in &inputs.field_elements {
        hasher.update(&elem.to_le_bytes());
    }
    hasher.finalize().to_hex().to_string()
}

/// Compute the STARK expected root hash for a given Merkle root.
pub fn compute_stark_root_hash(merkle_root: &[u8]) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(STARK_STRUCTURAL_DOMAIN);
    hasher.update(merkle_root);
    hasher.finalize().to_hex().to_string()
}

/// Compute the Halo2 commitment hash for accumulator + instance columns.
pub fn compute_halo2_commitment(accumulator: &[u8], columns: &[Vec<u64>]) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(HALO2_STRUCTURAL_DOMAIN);
    hasher.update(accumulator);
    for col in columns {
        for val in col {
            hasher.update(&val.to_le_bytes());
        }
    }
    hasher.finalize().to_hex().to_string()
}

/// Compute the Nova fold hash for running + incoming accumulators.
pub fn compute_nova_fold_hash(running: &[u8], incoming: &[u8]) -> String {
    let mut hasher = blake3::Hasher::new();
    hasher.update(NOVA_STRUCTURAL_DOMAIN);
    hasher.update(running);
    hasher.update(incoming);
    hasher.finalize().to_hex().to_string()
}

// ════════════════════════════════════════════════════════════════
// Tests
// ════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;

    // ── SNARK ─────────────────────────────────────────────────

    #[test]
    fn snark_accepts_valid_proof() {
        let proof = SnarkProof {
            proof_a: b"alpha".to_vec(),
            proof_b: b"beta".to_vec(),
            proof_c: b"gamma".to_vec(),
        };
        let inputs = SnarkPublicInput {
            field_elements: vec![42, 7],
        };
        let vk = SnarkVerificationKey {
            circuit_hash: compute_snark_circuit_hash(&proof, &inputs),
        };

        let result = SnarkBackend.verify(&vk, &proof, &inputs);
        assert!(result.accepted);
        assert_eq!(result.reason, ProofVerificationReason::Verified);
    }

    #[test]
    fn snark_rejects_tampered_proof() {
        let proof = SnarkProof {
            proof_a: b"alpha".to_vec(),
            proof_b: b"beta".to_vec(),
            proof_c: b"gamma".to_vec(),
        };
        let inputs = SnarkPublicInput {
            field_elements: vec![42, 7],
        };
        let vk = SnarkVerificationKey {
            circuit_hash: compute_snark_circuit_hash(&proof, &inputs),
        };

        let tampered = SnarkProof {
            proof_a: b"TAMPERED".to_vec(),
            ..proof
        };
        let result = SnarkBackend.verify(&vk, &tampered, &inputs);
        assert!(!result.accepted);
        assert_eq!(result.reason, ProofVerificationReason::CommitmentMismatch);
    }

    // ── STARK ─────────────────────────────────────────────────

    #[test]
    fn stark_accepts_valid_fri_proof() {
        let root = b"merkle_root_data".to_vec();
        let proof = StarkProof {
            merkle_root: root.clone(),
            fri_commitments: vec![b"layer0".to_vec()],
            claimed_degree: 64,
        };
        let vk = StarkVerificationKey {
            max_degree: 128,
            expected_root_hash: compute_stark_root_hash(&root),
        };
        let inputs = StarkPublicInput {
            boundary_values: vec![1],
        };

        let result = StarkBackend.verify(&vk, &proof, &inputs);
        assert!(result.accepted);
        assert_eq!(result.reason, ProofVerificationReason::Verified);
    }

    #[test]
    fn stark_rejects_invalid_degree() {
        let proof = StarkProof {
            merkle_root: b"root".to_vec(),
            fri_commitments: vec![],
            claimed_degree: 256,
        };
        let vk = StarkVerificationKey {
            max_degree: 128,
            expected_root_hash: "irrelevant".into(),
        };
        let inputs = StarkPublicInput {
            boundary_values: vec![],
        };

        let result = StarkBackend.verify(&vk, &proof, &inputs);
        assert!(!result.accepted);
        assert_eq!(result.reason, ProofVerificationReason::DegreeBoundExceeded);
    }

    // ── Halo2 ─────────────────────────────────────────────────

    #[test]
    fn halo2_accepts_valid_accumulator() {
        let acc = b"accumulator_bytes".to_vec();
        let cols = vec![vec![1u64, 2, 3], vec![4, 5, 6]];
        let proof = Halo2Proof {
            accumulator: acc.clone(),
            instance_columns: cols.clone(),
        };
        let vk = Halo2VerificationKey {
            expected_num_columns: 2,
            commitment_hash: compute_halo2_commitment(&acc, &cols),
        };

        let result = Halo2Backend.verify(&vk, &proof, &Halo2PublicInput);
        assert!(result.accepted);
        assert_eq!(result.reason, ProofVerificationReason::Verified);
    }

    #[test]
    fn halo2_rejects_wrong_column_count() {
        let proof = Halo2Proof {
            accumulator: b"acc".to_vec(),
            instance_columns: vec![vec![1]],
        };
        let vk = Halo2VerificationKey {
            expected_num_columns: 3,
            commitment_hash: "irrelevant".into(),
        };

        let result = Halo2Backend.verify(&vk, &proof, &Halo2PublicInput);
        assert!(!result.accepted);
        assert_eq!(result.reason, ProofVerificationReason::ColumnCountMismatch);
    }

    // ── Nova ──────────────────────────────────────────────────

    #[test]
    fn nova_accepts_valid_fold() {
        let running = b"running_acc".to_vec();
        let incoming = b"incoming_acc".to_vec();
        let proof = NovaProof {
            step: 5,
            running_accumulator: running.clone(),
            incoming_accumulator: incoming.clone(),
        };
        let vk = NovaVerificationKey {
            min_step: 1,
            expected_fold_hash: compute_nova_fold_hash(&running, &incoming),
        };
        let inputs = NovaPublicInput { expected_step: 5 };

        let result = NovaBackend.verify(&vk, &proof, &inputs);
        assert!(result.accepted);
        assert_eq!(result.reason, ProofVerificationReason::Verified);
    }

    #[test]
    fn nova_rejects_non_monotone_step() {
        let proof = NovaProof {
            step: 0,
            running_accumulator: b"r".to_vec(),
            incoming_accumulator: b"i".to_vec(),
        };
        let vk = NovaVerificationKey {
            min_step: 5,
            expected_fold_hash: "irrelevant".into(),
        };
        let inputs = NovaPublicInput { expected_step: 0 };

        let result = NovaBackend.verify(&vk, &proof, &inputs);
        assert!(!result.accepted);
        assert_eq!(result.reason, ProofVerificationReason::StepBelowMinimum);
    }

    #[test]
    fn nova_rejects_step_mismatch() {
        let running = b"r".to_vec();
        let incoming = b"i".to_vec();
        let proof = NovaProof {
            step: 5,
            running_accumulator: running.clone(),
            incoming_accumulator: incoming.clone(),
        };
        let vk = NovaVerificationKey {
            min_step: 1,
            expected_fold_hash: compute_nova_fold_hash(&running, &incoming),
        };
        let inputs = NovaPublicInput { expected_step: 6 };

        let result = NovaBackend.verify(&vk, &proof, &inputs);
        assert!(!result.accepted);
        assert_eq!(result.reason, ProofVerificationReason::StepMismatch);
    }

    #[test]
    fn nova_rejects_broken_accumulator_chain() {
        let proof = NovaProof {
            step: 5,
            running_accumulator: b"tampered".to_vec(),
            incoming_accumulator: b"i".to_vec(),
        };
        let vk = NovaVerificationKey {
            min_step: 1,
            expected_fold_hash: compute_nova_fold_hash(b"correct_running", b"i"),
        };
        let inputs = NovaPublicInput { expected_step: 5 };

        let result = NovaBackend.verify(&vk, &proof, &inputs);
        assert!(!result.accepted);
        assert_eq!(result.reason, ProofVerificationReason::AccumulatorMismatch);
    }

    // ── Adapter integration ───────────────────────────────────

    #[test]
    fn snark_proof_system_validator_accepts_valid_envelope() {
        use crate::obstruction_engine::distributed::identity::WorkerId;
        use crate::obstruction_engine::distributed::proof_validation::{
            DistributedValidationCoordinator, ProofValidationTask,
        };

        let proof = SnarkProof {
            proof_a: b"a".to_vec(),
            proof_b: b"b".to_vec(),
            proof_c: b"c".to_vec(),
        };
        let inputs = SnarkPublicInput {
            field_elements: vec![1],
        };
        let vk = SnarkVerificationKey {
            circuit_hash: compute_snark_circuit_hash(&proof, &inputs),
        };

        let envelope = ProofEnvelope {
            proof,
            verification_key: vk,
            public_inputs: inputs,
        };

        let payload = serde_json::to_vec(&envelope).unwrap();
        let task = ProofValidationTask::try_new("snark-task", payload).unwrap();

        let coordinator = DistributedValidationCoordinator::new(
            vec![WorkerId::new_unchecked("w1"), WorkerId::new_unchecked("w2")],
            2,
        )
        .unwrap();

        let validator = ProofSystemValidator::new(SnarkBackend);
        let consensus = coordinator.validate_task(&validator, &task);

        assert!(consensus.accepted);
        assert_eq!(consensus.approvals, 2);
        assert!(consensus.reports.iter().all(|r| {
            r.reason == ValidationReason::SemanticProofVerified
        }));
    }

    #[test]
    fn snark_validator_rejects_valid_payload_invalid_proof() {
        let proof = SnarkProof {
            proof_a: b"a".to_vec(),
            proof_b: b"b".to_vec(),
            proof_c: b"c".to_vec(),
        };
        let inputs = SnarkPublicInput {
            field_elements: vec![1],
        };
        let vk = SnarkVerificationKey {
            circuit_hash: "0".repeat(64),
        };

        let envelope = ProofEnvelope {
            proof,
            verification_key: vk,
            public_inputs: inputs,
        };

        let payload = serde_json::to_vec(&envelope).unwrap();
        let task = ProofValidationTask::try_new("snark-task", payload).unwrap();

        let validator = ProofSystemValidator::new(SnarkBackend);
        let report = validator.validate(&WorkerId::new_unchecked("w1"), &task);

        assert!(!report.accepted);
        assert_eq!(report.reason, ValidationReason::SemanticProofRejected);
        assert_eq!(report.backend_reason.as_deref(), Some("CommitmentMismatch"));
    }

    #[test]
    fn proof_system_validator_rejects_malformed_payload() {
        let task = ProofValidationTask::try_new("bad-task", b"not json".to_vec()).unwrap();
        let validator = ProofSystemValidator::new(SnarkBackend);

        let report = validator.validate(&WorkerId::new_unchecked("w1"), &task);

        assert!(!report.accepted);
        assert_eq!(report.reason, ValidationReason::DeserializationFailed);
    }

    #[test]
    fn proof_system_validator_rejects_malformed_expected_hash() {
        use crate::obstruction_engine::distributed::proof_validation::TaskId;
        let task = ProofValidationTask {
            task_id: TaskId("bad-hash-task".into()),
            payload: b"{}".to_vec(),
            expected_blake3: Blake3Hex("banana".into()),
        };

        let validator = ProofSystemValidator::new(SnarkBackend);
        let report = validator.validate(&WorkerId::new_unchecked("w1"), &task);

        assert!(!report.accepted);
        assert_eq!(report.reason, ValidationReason::MalformedExpectedHash);
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__distributed__proof_backends.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__runtime__proof_backends.rs bytes=281 sha256=bff491f87d55cacbe0176801c7f827eef56a91b39110ca5d18cec0ab0490bb2b
"//! SNARK/STARK/Halo2/Nova proof backend contracts.\n//!\n//! Extends the existing `ProofValidator` trait with typed proof-system\n//! backends that model ZK verification semantics. Each backend defines:\n//!   - a typed proof representation\n//!   - a ve
<truncated 27421 bytes>
// --- end source: omega_engine_v0.1.0__obstruction_engine__runtime__proof_backends.rs
