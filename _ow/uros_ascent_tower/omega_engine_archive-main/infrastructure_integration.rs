//! Integration tests: woland + traits + macros cross-module composition.
//!
//! These tests verify that the three infrastructure modules (woland, traits,
//! macros) compose correctly when used together, which is the primary
//! operational requirement for engine registration and validation.

use anomalon_core::compiler::eager_validator::{
    EagerValidator, ProofHash, SentinelTear, WitnessedInstruction, PCIR,
};
use anomalon_core::compiler::phase_wiring::GeometricOpCode;
use std::collections::HashSet;
use std::sync::Arc;

pub trait AtpSubstrate {
    fn check_contractibility(&self) -> bool;
    fn measure_descent_dimension(&self) -> f64;
    fn is_irreversible(&self) -> bool;
    fn validate_fundamental_group(&self) -> Result<(), String>;
}

// ============================================================================
// Helper functions (mirrored from unit tests for integration context)
// ============================================================================

fn proof_hash(seed: &str) -> ProofHash {
    blake3::hash(seed.as_bytes())
}

fn encode_opcode(op: &GeometricOpCode) -> Vec<u8> {
    match op {
        GeometricOpCode::InstantiateManifold(id) => {
            [b"INSTANTIATE".as_ref(), id.as_bytes()].concat()
        }
        GeometricOpCode::ExecuteManifold(id) => [b"EXECUTE".as_ref(), id.as_bytes()].concat(),
        GeometricOpCode::CollapseManifold(id) => [b"COLLAPSE".as_ref(), id.as_bytes()].concat(),
    }
}

fn compute_stalk_hash(
    morphism_id: &str,
    h1_witness: &ProofHash,
    opcode: &GeometricOpCode,
) -> ProofHash {
    let mut hasher = blake3::Hasher::new();
    hasher.update(morphism_id.as_bytes());
    hasher.update(h1_witness.as_bytes());
    hasher.update(&encode_opcode(opcode));
    hasher.finalize()
}

fn good_instruction(
    opcode: GeometricOpCode,
    morphism_id: &str,
    h1_witness: ProofHash,
    entropy_witness: ProofHash,
) -> WitnessedInstruction {
    let stalk_hash = compute_stalk_hash(morphism_id, &h1_witness, &opcode);
    WitnessedInstruction {
        opcode,
        morphism_id: morphism_id.to_string(),
        h1_witness,
        entropy_witness,
        stalk_hash,
    }
}

// ============================================================================
// 1. Macro-generated engine satisfies AtpSubstrate trait
// ============================================================================

// Use the macro from the crate root (it is #[macro_export])
anomalon_core::define_atp_engine!(
    Name: IntegrationTestEngine,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);
impl AtpSubstrate for IntegrationTestEngine {
    fn check_contractibility(&self) -> bool {
        self.check_contractibility()
    }
    fn measure_descent_dimension(&self) -> f64 {
        self.measure_descent_dimension()
    }
    fn is_irreversible(&self) -> bool {
        self.is_irreversible()
    }
    fn validate_fundamental_group(&self) -> Result<(), String> {
        self.validate_fundamental_group()
    }
}

#[test]
fn macro_generated_engine_satisfies_atp_substrate() {
    let engine = IntegrationTestEngine::new();

    // All four stalks should pass for the canonical configuration
    assert!(engine.check_contractibility(), "Stalk 1: contractibility");
    assert!(
        (engine.measure_descent_dimension() - 0.6309).abs() < 1e-12,
        "Stalk 2: descent dimension"
    );
    assert!(engine.is_irreversible(), "Stalk 3: irreversibility");
    engine
        .validate_fundamental_group()
        .expect("Stalk 4: fundamental group validation should pass for canonical engine");
}

// ============================================================================
// 2. Macro engine usable as dyn AtpSubstrate (trait object)
// ============================================================================

#[test]
fn macro_engine_as_trait_object() {
    let engine: Box<dyn AtpSubstrate> = Box::new(IntegrationTestEngine::new());
    assert!(engine.check_contractibility());
    engine
        .validate_fundamental_group()
        .expect("Trait object should validate fundamental group");
}

// ============================================================================
// 3. Woland validates a PCIR produced from a simulated engine execution
// ============================================================================

/// Simulates: engine produces instructions -> woland validates the tape.
/// This is the core operational flow: phase_wiring produces instructions,
/// woland validates them before execution.
#[test]
fn sentinel_validates_engine_produced_pcir() {
    let h1 = proof_hash("engine_h1");
    let ent = proof_hash("engine_entropy");
    let betti = proof_hash("engine_betti");

    let trusted = Arc::new([h1, ent, betti].iter().cloned().collect::<HashSet<_>>());

    let validator = EagerValidator::new(trusted);

    // Simulate an engine producing a 3-instruction tape:
    // 1. Instantiate manifold
    // 2. Execute morphism
    // 3. Collapse manifold
    let inst = good_instruction(
        GeometricOpCode::InstantiateManifold("engine_A".into()),
        "morph_inst_A",
        h1,
        ent,
    );
    let exec = good_instruction(
        GeometricOpCode::ExecuteManifold("engine_A".into()),
        "morph_exec_A",
        h1,
        ent,
    );
    let collapse = good_instruction(
        GeometricOpCode::CollapseManifold("engine_A".into()),
        "morph_collapse_A",
        h1,
        ent,
    );

    let pcir = PCIR {
        instruction_tape: vec![inst, exec, collapse],
        global_betti_certificate: betti,
        fundamental_group_order: Some(1),
        heyting_tainted: HashSet::new(),
    };

    validator
        .validate(&pcir)
        .expect("Sentinel should accept well-formed engine-produced PCIR");
}

// ============================================================================
// 4. Woland rejects PCIR from a non-contractible (torn) engine
// ============================================================================

anomalon_core::define_atp_engine!(
    Name: TornTestEngine,
    Tier: Tier0,
    Contractibility: false,
    DescentDimension: 0.0,
    Irreversible: true
);
impl AtpSubstrate for TornTestEngine {
    fn check_contractibility(&self) -> bool {
        self.check_contractibility()
    }
    fn measure_descent_dimension(&self) -> f64 {
        self.measure_descent_dimension()
    }
    fn is_irreversible(&self) -> bool {
        self.is_irreversible()
    }
    fn validate_fundamental_group(&self) -> Result<(), String> {
        self.validate_fundamental_group()
    }
}

#[test]
fn torn_engine_detected_by_trait() {
    let engine = TornTestEngine::new();

    // The engine itself reports a tear via AtpSubstrate
    assert!(
        !engine.check_contractibility(),
        "Torn engine should not be contractible"
    );

    // The tear message names the engine
    let msg = engine.validate_fundamental_group().unwrap_err();
    assert!(
        msg.contains("TornTestEngine"),
        "Tear should name engine: {msg}"
    );
}

// ============================================================================
// 5. Multiple macro-generated engines can serve as a heterogeneous collection
// ============================================================================

anomalon_core::define_atp_engine!(
    Name: EngineAlpha,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);
impl AtpSubstrate for EngineAlpha {
    fn check_contractibility(&self) -> bool {
        self.check_contractibility()
    }
    fn measure_descent_dimension(&self) -> f64 {
        self.measure_descent_dimension()
    }
    fn is_irreversible(&self) -> bool {
        self.is_irreversible()
    }
    fn validate_fundamental_group(&self) -> Result<(), String> {
        self.validate_fundamental_group()
    }
}

anomalon_core::define_atp_engine!(
    Name: EngineBeta,
    Tier: Tier1,
    Contractibility: false,
    DescentDimension: 1.0,
    Irreversible: false
);
impl AtpSubstrate for EngineBeta {
    fn check_contractibility(&self) -> bool {
        self.check_contractibility()
    }
    fn measure_descent_dimension(&self) -> f64 {
        self.measure_descent_dimension()
    }
    fn is_irreversible(&self) -> bool {
        self.is_irreversible()
    }
    fn validate_fundamental_group(&self) -> Result<(), String> {
        self.validate_fundamental_group()
    }
}

#[test]
fn heterogeneous_engine_collection() {
    let engines: Vec<Box<dyn AtpSubstrate>> = vec![
        Box::new(EngineAlpha::new()),
        Box::new(EngineBeta::new()),
        Box::new(IntegrationTestEngine::new()),
    ];

    // Count how many engines pass all four stalks
    let passing = engines
        .iter()
        .filter(|e| {
            e.check_contractibility()
                && e.measure_descent_dimension() > 0.0
                && e.is_irreversible()
                && e.validate_fundamental_group().is_ok()
        })
        .count();

    assert_eq!(
        passing, 2,
        "EngineAlpha and IntegrationTestEngine should pass all stalks"
    );
}

// ============================================================================
// 6. Woland validation with multiple proof sets (isolation test)
// ============================================================================

#[test]
fn sentinel_proof_sets_are_isolated() {
    let h1_a = proof_hash("set_a_h1");
    let ent_a = proof_hash("set_a_entropy");
    let betti_a = proof_hash("set_a_betti");

    let h1_b = proof_hash("set_b_h1");
    let ent_b = proof_hash("set_b_entropy");
    let betti_b = proof_hash("set_b_betti");

    let trusted_a = Arc::new(
        [h1_a, ent_a, betti_a]
            .iter()
            .cloned()
            .collect::<HashSet<_>>(),
    );
    let trusted_b = Arc::new(
        [h1_b, ent_b, betti_b]
            .iter()
            .cloned()
            .collect::<HashSet<_>>(),
    );

    let validator_a = EagerValidator::new(trusted_a);
    let validator_b = EagerValidator::new(trusted_b);

    // PCIR valid for set A
    let inst_a = good_instruction(
        GeometricOpCode::ExecuteManifold("M".into()),
        "morph_M",
        h1_a,
        ent_a,
    );
    let pcir_a = PCIR {
        instruction_tape: vec![inst_a],
        global_betti_certificate: betti_a,
        fundamental_group_order: Some(1),
        heyting_tainted: std::collections::HashSet::new(),
    };

    // PCIR valid for set B
    let inst_b = good_instruction(
        GeometricOpCode::ExecuteManifold("M".into()),
        "morph_M",
        h1_b,
        ent_b,
    );
    let pcir_b = PCIR {
        instruction_tape: vec![inst_b],
        global_betti_certificate: betti_b,
        fundamental_group_order: Some(1),
        heyting_tainted: std::collections::HashSet::new(),
    };

    // A validates A, B validates B
    assert!(
        validator_a.validate(&pcir_a).is_ok(),
        "Validator A should accept PCIR A"
    );
    assert!(
        validator_b.validate(&pcir_b).is_ok(),
        "Validator B should accept PCIR B"
    );

    // A rejects B's PCIR — cross-proof set produces a structural tear
    match validator_a.validate(&pcir_b) {
        Err(SentinelTear::H2Structural(msg) | SentinelTear::CertificateMismatch(msg)) => {
            assert!(!msg.is_empty(), "Tear should carry a diagnostic message");
        }
        Err(other) => panic!(
            "Cross-proof rejection should be H2Structural or CertificateMismatch, got: {other:?}"
        ),
        Ok(()) => panic!("Validator A should reject PCIR B (different proof set)"),
    }

    // B rejects A's PCIR — same invariant in the other direction
    match validator_b.validate(&pcir_a) {
        Err(SentinelTear::H2Structural(msg) | SentinelTear::CertificateMismatch(msg)) => {
            assert!(!msg.is_empty(), "Tear should carry a diagnostic message");
        }
        Err(other) => panic!(
            "Cross-proof rejection should be H2Structural or CertificateMismatch, got: {other:?}"
        ),
        Ok(()) => panic!("Validator B should reject PCIR A (different proof set)"),
    }
}

// ============================================================================
// 7. End-to-end: macro engine -> substrate check -> woland validation
// ============================================================================

#[test]
fn end_to_end_engine_substrate_sentinel() {
    // Step 1: Create engine via macro
    let engine = IntegrationTestEngine::new();

    // Step 2: Verify engine passes AtpSubstrate checks (pre-condition for execution)
    assert!(
        engine.check_contractibility(),
        "Engine must be contractible"
    );
    assert!(
        engine.validate_fundamental_group().is_ok(),
        "Engine must have valid fundamental group"
    );

    // Step 3: Build a PCIR as if the engine executed
    let h1 = proof_hash("e2e_h1");
    let ent = proof_hash("e2e_entropy");
    let betti = proof_hash("e2e_betti");

    let trusted = Arc::new([h1, ent, betti].iter().cloned().collect::<HashSet<_>>());
    let validator = EagerValidator::new(trusted);

    let exec = good_instruction(
        GeometricOpCode::ExecuteManifold("workflow".into()),
        "morph_workflow",
        h1,
        ent,
    );

    let pcir = PCIR {
        instruction_tape: vec![exec],
        global_betti_certificate: betti,
        fundamental_group_order: Some(1),
        heyting_tainted: std::collections::HashSet::new(),
    };

    // Step 4: Woland validates the execution record
    validator
        .validate(&pcir)
        .expect("Sentinel should validate well-formed PCIR from verified engine");
}
