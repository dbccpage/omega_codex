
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
