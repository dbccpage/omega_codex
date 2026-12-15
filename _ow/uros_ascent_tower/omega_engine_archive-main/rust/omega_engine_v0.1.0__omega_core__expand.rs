#![feature(prelude_import)]
//! Integration tests: woland + traits + macros cross-module composition.
//!
//! These tests verify that the three infrastructure modules (woland, traits,
//! macros) compose correctly when used together, which is the primary
//! operational requirement for engine registration and validation.
extern crate std;
#[prelude_import]
use std::prelude::rust_2021::*;
use anomalon_core::compiler::phase_wiring::GeometricOpCode;
use anomalon_core::compiler::eager_validator::{
    EagerValidator, ProofHash, SentinelTear, WitnessedInstruction, PCIR,
};
use std::collections::HashSet;
use std::sync::Arc;
pub trait AtpSubstrate {
    fn check_contractibility(&self) -> bool;
    fn measure_descent_dimension(&self) -> f64;
    fn is_irreversible(&self) -> bool;
    fn validate_fundamental_group(&self) -> Result<(), String>;
}
fn proof_hash(seed: &str) -> ProofHash {
    blake3::hash(seed.as_bytes())
}
fn encode_opcode(op: &GeometricOpCode) -> Vec<u8> {
    match op {
        GeometricOpCode::InstantiateManifold(id) => {
            [b"INSTANTIATE".as_ref(), id.as_bytes()].concat()
        }
        GeometricOpCode::ExecuteManifold(id) => {
            [b"EXECUTE".as_ref(), id.as_bytes()].concat()
        }
        GeometricOpCode::CollapseManifold(id) => {
            [b"COLLAPSE".as_ref(), id.as_bytes()].concat()
        }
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
pub struct IntegrationTestEngine {
    pub tier: String,
    pub contractibility: bool,
    pub descent_dimension: f64,
    pub irreversible: bool,
}
impl IntegrationTestEngine {
    pub fn new() -> Self {
        Self {
            tier: "Tier0".to_string(),
            contractibility: true,
            descent_dimension: 0.6309,
            irreversible: true,
        }
    }
    pub fn check_contractibility(&self) -> bool {
        self.contractibility
    }
    pub fn measure_descent_dimension(&self) -> f64 {
        self.descent_dimension
    }
}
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
extern crate test;
#[rustc_test_marker = "macro_generated_engine_satisfies_atp_substrate"]
#[doc(hidden)]
pub const macro_generated_engine_satisfies_atp_substrate: test::TestDescAndFn = test::TestDescAndFn {
    desc: test::TestDesc {
        name: test::StaticTestName("macro_generated_engine_satisfies_atp_substrate"),
        ignore: false,
        ignore_message: ::core::option::Option::None,
        source_file: "anomalon_kernel/omega_core/tests/infrastructure_integration.rs",
        start_line: 88usize,
        start_col: 4usize,
        end_line: 88usize,
        end_col: 50usize,
        compile_fail: false,
        no_run: false,
        should_panic: test::ShouldPanic::No,
        test_type: test::TestType::IntegrationTest,
    },
    testfn: test::StaticTestFn(
        #[coverage(off)]
        || test::assert_test_result(macro_generated_engine_satisfies_atp_substrate()),
    ),
};
fn macro_generated_engine_satisfies_atp_substrate() {
    let engine = IntegrationTestEngine::new();
    if !engine.check_contractibility() {
        {
            ::core::panicking::panic_fmt(format_args!("Stalk 1: contractibility"));
        }
    }
    if !((engine.measure_descent_dimension() - 0.6309).abs() < 1e-12) {
        {
            ::core::panicking::panic_fmt(format_args!("Stalk 2: descent dimension"));
        }
    }
    if !engine.is_irreversible() {
        {
            ::core::panicking::panic_fmt(format_args!("Stalk 3: irreversibility"));
        }
    }
    engine
        .validate_fundamental_group()
        .expect(
            "Stalk 4: fundamental group validation should pass for canonical engine",
        );
}
extern crate test;
#[rustc_test_marker = "macro_engine_as_trait_object"]
#[doc(hidden)]
pub const macro_engine_as_trait_object: test::TestDescAndFn = test::TestDescAndFn {
    desc: test::TestDesc {
        name: test::StaticTestName("macro_engine_as_trait_object"),
        ignore: false,
        ignore_message: ::core::option::Option::None,
        source_file: "anomalon_kernel/omega_core/tests/infrastructure_integration.rs",
        start_line: 108usize,
        start_col: 4usize,
        end_line: 108usize,
        end_col: 32usize,
        compile_fail: false,
        no_run: false,
        should_panic: test::ShouldPanic::No,
        test_type: test::TestType::IntegrationTest,
    },
    testfn: test::StaticTestFn(
        #[coverage(off)]
        || test::assert_test_result(macro_engine_as_trait_object()),
    ),
};
fn macro_engine_as_trait_object() {
    let engine: Box<dyn AtpSubstrate> = Box::new(IntegrationTestEngine::new());
    if !engine.check_contractibility() {
        ::core::panicking::panic("assertion failed: engine.check_contractibility()")
    }
    engine
        .validate_fundamental_group()
        .expect("Trait object should validate fundamental group");
}
extern crate test;
#[rustc_test_marker = "sentinel_validates_engine_produced_pcir"]
#[doc(hidden)]
pub const sentinel_validates_engine_produced_pcir: test::TestDescAndFn = test::TestDescAndFn {
    desc: test::TestDesc {
        name: test::StaticTestName("sentinel_validates_engine_produced_pcir"),
        ignore: false,
        ignore_message: ::core::option::Option::None,
        source_file: "anomalon_kernel/omega_core/tests/infrastructure_integration.rs",
        start_line: 124usize,
        start_col: 4usize,
        end_line: 124usize,
        end_col: 43usize,
        compile_fail: false,
        no_run: false,
        should_panic: test::ShouldPanic::No,
        test_type: test::TestType::IntegrationTest,
    },
    testfn: test::StaticTestFn(
        #[coverage(off)]
        || test::assert_test_result(sentinel_validates_engine_produced_pcir()),
    ),
};
/// Simulates: engine produces instructions -> woland validates the tape.
/// This is the core operational flow: phase_wiring produces instructions,
/// woland validates them before execution.
fn sentinel_validates_engine_produced_pcir() {
    let h1 = proof_hash("engine_h1");
    let ent = proof_hash("engine_entropy");
    let betti = proof_hash("engine_betti");
    let trusted = Arc::new([h1, ent, betti].iter().cloned().collect::<HashSet<_>>());
    let validator = EagerValidator::new(trusted);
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
        instruction_tape: ::alloc::boxed::box_assume_init_into_vec_unsafe(
            ::alloc::intrinsics::write_box_via_move(
                ::alloc::boxed::Box::new_uninit(),
                [inst, exec, collapse],
            ),
        ),
        global_betti_certificate: betti,
        fundamental_group_order: Some(1),
        heyting_tainted: HashSet::new(),
    };
    validator
        .validate(&pcir)
        .expect("Sentinel should accept well-formed engine-produced PCIR");
}
pub struct TornTestEngine {
    pub tier: String,
    pub contractibility: bool,
    pub descent_dimension: f64,
    pub irreversible: bool,
}
impl TornTestEngine {
    pub fn new() -> Self {
        Self {
            tier: "Tier0".to_string(),
            contractibility: false,
            descent_dimension: 0.0,
            irreversible: true,
        }
    }
    pub fn check_contractibility(&self) -> bool {
        self.contractibility
    }
    pub fn measure_descent_dimension(&self) -> f64 {
        self.descent_dimension
    }
}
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
extern crate test;
#[rustc_test_marker = "torn_engine_detected_by_trait"]
#[doc(hidden)]
pub const torn_engine_detected_by_trait: test::TestDescAndFn = test::TestDescAndFn {
    desc: test::TestDesc {
        name: test::StaticTestName("torn_engine_detected_by_trait"),
        ignore: false,
        ignore_message: ::core::option::Option::None,
        source_file: "anomalon_kernel/omega_core/tests/infrastructure_integration.rs",
        start_line: 188usize,
        start_col: 4usize,
        end_line: 188usize,
        end_col: 33usize,
        compile_fail: false,
        no_run: false,
        should_panic: test::ShouldPanic::No,
        test_type: test::TestType::IntegrationTest,
    },
    testfn: test::StaticTestFn(
        #[coverage(off)]
        || test::assert_test_result(torn_engine_detected_by_trait()),
    ),
};
fn torn_engine_detected_by_trait() {
    let engine = TornTestEngine::new();
    if !!engine.check_contractibility() {
        {
            ::core::panicking::panic_fmt(
                format_args!("Torn engine should not be contractible"),
            );
        }
    }
    let msg = engine.validate_fundamental_group().unwrap_err();
    if !msg.contains("TornTestEngine") {
        {
            ::core::panicking::panic_fmt(
                format_args!("Tear should name engine: {0}", msg),
            );
        }
    }
}
pub struct EngineAlpha {
    pub tier: String,
    pub contractibility: bool,
    pub descent_dimension: f64,
    pub irreversible: bool,
}
impl EngineAlpha {
    pub fn new() -> Self {
        Self {
            tier: "Tier0".to_string(),
            contractibility: true,
            descent_dimension: 0.6309,
            irreversible: true,
        }
    }
    pub fn check_contractibility(&self) -> bool {
        self.contractibility
    }
    pub fn measure_descent_dimension(&self) -> f64 {
        self.descent_dimension
    }
}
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
pub struct EngineBeta {
    pub tier: String,
    pub contractibility: bool,
    pub descent_dimension: f64,
    pub irreversible: bool,
}
impl EngineBeta {
    pub fn new() -> Self {
        Self {
            tier: "Tier1".to_string(),
            contractibility: false,
            descent_dimension: 1.0,
            irreversible: false,
        }
    }
    pub fn check_contractibility(&self) -> bool {
        self.contractibility
    }
    pub fn measure_descent_dimension(&self) -> f64 {
        self.descent_dimension
    }
}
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
extern crate test;
#[rustc_test_marker = "heterogeneous_engine_collection"]
#[doc(hidden)]
pub const heterogeneous_engine_collection: test::TestDescAndFn = test::TestDescAndFn {
    desc: test::TestDesc {
        name: test::StaticTestName("heterogeneous_engine_collection"),
        ignore: false,
        ignore_message: ::core::option::Option::None,
        source_file: "anomalon_kernel/omega_core/tests/infrastructure_integration.rs",
        start_line: 237usize,
        start_col: 4usize,
        end_line: 237usize,
        end_col: 35usize,
        compile_fail: false,
        no_run: false,
        should_panic: test::ShouldPanic::No,
        test_type: test::TestType::IntegrationTest,
    },
    testfn: test::StaticTestFn(
        #[coverage(off)]
        || test::assert_test_result(heterogeneous_engine_collection()),
    ),
};
fn heterogeneous_engine_collection() {
    let engines: Vec<Box<dyn AtpSubstrate>> = ::alloc::boxed::box_assume_init_into_vec_unsafe(
        ::alloc::intrinsics::write_box_via_move(
            ::alloc::boxed::Box::new_uninit(),
            [
                Box::new(EngineAlpha::new()),
                Box::new(EngineBeta::new()),
                Box::new(IntegrationTestEngine::new()),
            ],
        ),
    );
    let passing = engines
        .iter()
        .filter(|e| {
            e.check_contractibility() && e.measure_descent_dimension() > 0.0
                && e.is_irreversible() && e.validate_fundamental_group().is_ok()
        })
        .count();
    match (&passing, &2) {
        (left_val, right_val) => {
            if !(*left_val == *right_val) {
                let kind = ::core::panicking::AssertKind::Eq;
                ::core::panicking::assert_failed(
                    kind,
                    &*left_val,
                    &*right_val,
                    ::core::option::Option::Some(
                        format_args!(
                            "EngineAlpha and IntegrationTestEngine should pass all stalks",
                        ),
                    ),
                );
            }
        }
    };
}
extern crate test;
#[rustc_test_marker = "sentinel_proof_sets_are_isolated"]
#[doc(hidden)]
pub const sentinel_proof_sets_are_isolated: test::TestDescAndFn = test::TestDescAndFn {
    desc: test::TestDesc {
        name: test::StaticTestName("sentinel_proof_sets_are_isolated"),
        ignore: false,
        ignore_message: ::core::option::Option::None,
        source_file: "anomalon_kernel/omega_core/tests/infrastructure_integration.rs",
        start_line: 266usize,
        start_col: 4usize,
        end_line: 266usize,
        end_col: 36usize,
        compile_fail: false,
        no_run: false,
        should_panic: test::ShouldPanic::No,
        test_type: test::TestType::IntegrationTest,
    },
    testfn: test::StaticTestFn(
        #[coverage(off)]
        || test::assert_test_result(sentinel_proof_sets_are_isolated()),
    ),
};
fn sentinel_proof_sets_are_isolated() {
    let h1_a = proof_hash("set_a_h1");
    let ent_a = proof_hash("set_a_entropy");
    let betti_a = proof_hash("set_a_betti");
    let h1_b = proof_hash("set_b_h1");
    let ent_b = proof_hash("set_b_entropy");
    let betti_b = proof_hash("set_b_betti");
    let trusted_a = Arc::new(
        [h1_a, ent_a, betti_a].iter().cloned().collect::<HashSet<_>>(),
    );
    let trusted_b = Arc::new(
        [h1_b, ent_b, betti_b].iter().cloned().collect::<HashSet<_>>(),
    );
    let validator_a = EagerValidator::new(trusted_a);
    let validator_b = EagerValidator::new(trusted_b);
    let inst_a = good_instruction(
        GeometricOpCode::ExecuteManifold("M".into()),
        "morph_M",
        h1_a,
        ent_a,
    );
    let pcir_a = PCIR {
        instruction_tape: ::alloc::boxed::box_assume_init_into_vec_unsafe(
            ::alloc::intrinsics::write_box_via_move(
                ::alloc::boxed::Box::new_uninit(),
                [inst_a],
            ),
        ),
        global_betti_certificate: betti_a,
        fundamental_group_order: Some(1),
        heyting_tainted: std::collections::HashSet::new(),
    };
    let inst_b = good_instruction(
        GeometricOpCode::ExecuteManifold("M".into()),
        "morph_M",
        h1_b,
        ent_b,
    );
    let pcir_b = PCIR {
        instruction_tape: ::alloc::boxed::box_assume_init_into_vec_unsafe(
            ::alloc::intrinsics::write_box_via_move(
                ::alloc::boxed::Box::new_uninit(),
                [inst_b],
            ),
        ),
        global_betti_certificate: betti_b,
        fundamental_group_order: Some(1),
        heyting_tainted: std::collections::HashSet::new(),
    };
    if !validator_a.validate(&pcir_a).is_ok() {
        {
            ::core::panicking::panic_fmt(
                format_args!("Validator A should accept PCIR A"),
            );
        }
    }
    if !validator_b.validate(&pcir_b).is_ok() {
        {
            ::core::panicking::panic_fmt(
                format_args!("Validator B should accept PCIR B"),
            );
        }
    }
    match validator_a.validate(&pcir_b) {
        Err(
            SentinelTear::H2Structural(msg) | SentinelTear::CertificateMismatch(msg),
        ) => {
            if !!msg.is_empty() {
                {
                    ::core::panicking::panic_fmt(
                        format_args!("Tear should carry a diagnostic message"),
                    );
                }
            }
        }
        Err(other) => {
            ::core::panicking::panic_fmt(
                format_args!(
                    "Cross-proof rejection should be H2Structural or CertificateMismatch, got: {0:?}",
                    other,
                ),
            );
        }
        Ok(()) => {
            ::core::panicking::panic_fmt(
                format_args!("Validator A should reject PCIR B (different proof set)"),
            );
        }
    }
    match validator_b.validate(&pcir_a) {
        Err(
            SentinelTear::H2Structural(msg) | SentinelTear::CertificateMismatch(msg),
        ) => {
            if !!msg.is_empty() {
                {
                    ::core::panicking::panic_fmt(
                        format_args!("Tear should carry a diagnostic message"),
                    );
                }
            }
        }
        Err(other) => {
            ::core::panicking::panic_fmt(
                format_args!(
                    "Cross-proof rejection should be H2Structural or CertificateMismatch, got: {0:?}",
                    other,
                ),
            );
        }
        Ok(()) => {
            ::core::panicking::panic_fmt(
                format_args!("Validator B should reject PCIR A (different proof set)"),
            );
        }
    }
}
extern crate test;
#[rustc_test_marker = "end_to_end_engine_substrate_sentinel"]
#[doc(hidden)]
pub const end_to_end_engine_substrate_sentinel: test::TestDescAndFn = test::TestDescAndFn {
    desc: test::TestDesc {
        name: test::StaticTestName("end_to_end_engine_substrate_sentinel"),
        ignore: false,
        ignore_message: ::core::option::Option::None,
        source_file: "anomalon_kernel/omega_core/tests/infrastructure_integration.rs",
        start_line: 351usize,
        start_col: 4usize,
        end_line: 351usize,
        end_col: 40usize,
        compile_fail: false,
        no_run: false,
        should_panic: test::ShouldPanic::No,
        test_type: test::TestType::IntegrationTest,
    },
    testfn: test::StaticTestFn(
        #[coverage(off)]
        || test::assert_test_result(end_to_end_engine_substrate_sentinel()),
    ),
};
fn end_to_end_engine_substrate_sentinel() {
    let engine = IntegrationTestEngine::new();
    if !engine.check_contractibility() {
        {
            ::core::panicking::panic_fmt(format_args!("Engine must be contractible"));
        }
    }
    if !engine.validate_fundamental_group().is_ok() {
        {
            ::core::panicking::panic_fmt(
                format_args!("Engine must have valid fundamental group"),
            );
        }
    }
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
        instruction_tape: ::alloc::boxed::box_assume_init_into_vec_unsafe(
            ::alloc::intrinsics::write_box_via_move(
                ::alloc::boxed::Box::new_uninit(),
                [exec],
            ),
        ),
        global_betti_certificate: betti,
        fundamental_group_order: Some(1),
        heyting_tainted: std::collections::HashSet::new(),
    };
    validator
        .validate(&pcir)
        .expect("Sentinel should validate well-formed PCIR from verified engine");
}
#[rustc_main]
#[coverage(off)]
#[doc(hidden)]
pub fn main() -> () {
    extern crate test;
    test::test_main_static(
        &[
            &end_to_end_engine_substrate_sentinel,
            &heterogeneous_engine_collection,
            &macro_engine_as_trait_object,
            &macro_generated_engine_satisfies_atp_substrate,
            &sentinel_proof_sets_are_isolated,
            &sentinel_validates_engine_produced_pcir,
            &torn_engine_detected_by_trait,
        ],
    )
}
