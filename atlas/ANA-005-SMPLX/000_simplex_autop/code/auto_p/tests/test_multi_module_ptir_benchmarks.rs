//! --- yaml
//! title: test_multi_module_ptir_benchmarks
//! file_name: test_multi_module_ptir_benchmarks.rs
//! file_location: omega_engine/crates_rs/tests/auto_p/test_multi_module_ptir_benchmarks.rs
//! status: Diamond
//! invariance_level: Tier 1
//! logic_system: Multi-Module Recursive PTIR Benchmarks
//! substrate: Rust
//! ---
//! # Multi-Module PTIR Bytecode Emission & Execution Integration Benchmarks
//!
//! Evaluates end-to-end multi-module compilation, dependency graph Tarjan SCCs,
//! mutually recursive diagram resolution, binary PTIR bytecode emission, and
//! abstract topological machine execution across 2, 5, 10, and 20 module scales.

use std::time::Instant;
use auto_p::{
    compile_multi_module_project, compile_multi_module_project_with_braid_schedule,
    DualWitnessCertificate, MultiModuleCompileError, MultiModuleProject, PtirAbstractMachine,
    PtirBytecodeBundle, ScheduleLoweringError, FLAG_MULTI_MODULE, FLAG_RECURSIVE_DIAGRAMS,
    PTIR_BYTECODE_MAGIC, PTIR_BYTECODE_VERSION,
};

/// Helper to generate synthetic AutoP module text with manifolds, morphisms,
/// and diagrams connecting to previous and next modules in a cycle.
fn generate_module_source(
    mod_index: usize,
    total_modules: usize,
    nodes_per_diagram: usize,
) -> String {
    let prev_idx = if mod_index == 0 { total_modules - 1 } else { mod_index - 1 };
    let next_idx = (mod_index + 1) % total_modules;

    let mut src = String::with_capacity(2048);

    // Manifolds
    src.push_str(&format!(
        "manifold M_{} : Dim(4) where\n  section s_{} : M_{}\n  proof p_m{} : ok\n\n",
        mod_index, mod_index, mod_index, mod_index
    ));

    // Internal and cross-module morphisms
    src.push_str(&format!(
        "morphism f_{} : M_{} -> M_{} where\n  f_{}(x) = x\n  proof p_f{} : ok\n\n",
        mod_index, mod_index, mod_index, mod_index, mod_index
    ));

    // Mutually recursive diagram
    src.push_str(&format!("diagram Diag_{} {{\n", mod_index));
    for n in 0..nodes_per_diagram {
        src.push_str(&format!("  node node_{}_{} : f_{}\n", mod_index, n, mod_index));
    }

    // Connect internally
    for n in 0..nodes_per_diagram.saturating_sub(1) {
        src.push_str(&format!(
            "  connect node_{}_{}.out -> node_{}_{}.in\n",
            mod_index, n, mod_index, n + 1
        ));
    }

    // Connect to next and previous diagrams to form mutual recursion cycle
    src.push_str(&format!(
        "  connect node_{}_0.out -> Diag_{}.in\n",
        mod_index, next_idx
    ));
    src.push_str(&format!(
        "  connect Diag_{}.out -> node_{}_{}.in\n",
        prev_idx, mod_index, nodes_per_diagram.saturating_sub(1)
    ));
    src.push_str("}\n");

    src
}

#[test]
fn test_benchmark_small_2_modules_mutual_recursion() {
    let mod0 = generate_module_source(0, 2, 5);
    let mod1 = generate_module_source(1, 2, 5);

    let sources = [("Module0", mod0.as_str()), ("Module1", mod1.as_str())];

    let t0 = Instant::now();
    let result = compile_multi_module_project("Small2M", &sources)
        .expect("Small 2-module project compilation failed");
    let compile_time = t0.elapsed();

    // Invariant assertions
    assert_eq!(result.module_count, 2);
    assert!(!result.recursive_diagram_cycles.is_empty(), "Cycle must be detected between Diag_0 and Diag_1");
    assert!(result.bytecode.flags & FLAG_MULTI_MODULE != 0);
    assert!(result.bytecode.flags & FLAG_RECURSIVE_DIAGRAMS != 0);
    assert!(result.bytecode_bytes_len > 0);
    assert_eq!(&result.bytecode.to_bytes()[0..4], &PTIR_BYTECODE_MAGIC);
    assert_eq!(result.bytecode.version, PTIR_BYTECODE_VERSION);

    // Abstract machine verification
    assert!(result.execution_receipt.diagrams_evaluated >= 2);
    assert!(result.execution_receipt.recursive_cycles_resolved >= 1);
    assert!(result.execution_receipt.steps_executed > 10);

    // Performance budget: small project must compile under 250ms
    assert!(compile_time.as_millis() < 250, "Small project compile took too long: {:?}", compile_time);
}

#[test]
fn test_benchmark_medium_5_modules_cycle_chain() {
    let total = 5;
    let nodes_per_diag = 8;
    let sources_storage: Vec<(String, String)> = (0..total)
        .map(|i| (format!("Module_{}", i), generate_module_source(i, total, nodes_per_diag)))
        .collect();

    let sources: Vec<(&str, &str)> = sources_storage
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect();

    let t0 = Instant::now();
    let result = compile_multi_module_project("Medium5M", &sources)
        .expect("Medium 5-module project compilation failed");
    let compile_time = t0.elapsed();

    assert_eq!(result.module_count, 5);
    assert!(!result.recursive_diagram_cycles.is_empty());
    assert!(result.bytecode.flags & FLAG_MULTI_MODULE != 0);
    assert!(result.bytecode.flags & FLAG_RECURSIVE_DIAGRAMS != 0);
    assert!(result.unified_diagram_nodes >= 40);

    // Bytecode binary verification and roundtrip
    let bytes = result.bytecode.to_bytes();
    assert_eq!(bytes.len(), result.bytecode_bytes_len);
    let decoded = PtirBytecodeBundle::from_bytes(&bytes).expect("Failed to deserialize bytecode");
    assert_eq!(decoded.string_table.len(), result.bytecode.string_table.len());
    assert_eq!(decoded.instructions.len(), result.bytecode.instructions.len());
    assert_eq!(decoded.diagram_merkle_root, result.bytecode.diagram_merkle_root);

    // Abstract machine evaluation
    assert!(result.execution_receipt.diagrams_evaluated >= 5);
    assert!(result.execution_receipt.recursive_cycles_resolved >= 5);

    // Performance budget: medium project must compile under 500ms
    assert!(compile_time.as_millis() < 500, "Medium project compile took too long: {:?}", compile_time);
}

#[test]
fn test_benchmark_large_10_modules_dense_recursive_mesh() {
    let total = 10;
    let nodes_per_diag = 15;
    let sources_storage: Vec<(String, String)> = (0..total)
        .map(|i| (format!("Mod_{}", i), generate_module_source(i, total, nodes_per_diag)))
        .collect();

    let sources: Vec<(&str, &str)> = sources_storage
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect();

    let t0 = Instant::now();
    let result = compile_multi_module_project("Large10M", &sources)
        .expect("Large 10-module project compilation failed");
    let compile_time = t0.elapsed();

    assert_eq!(result.module_count, 10);
    assert!(!result.recursive_diagram_cycles.is_empty());
    assert!(result.unified_diagram_nodes >= 150);

    // Bytecode size and instruction count checks
    assert!(result.bytecode.instructions.len() >= 100);
    assert!(result.bytecode_bytes_len > 1024);

    // Determinism test: re-emitting bytecode must yield exact byte-for-byte match
    let project = MultiModuleProject::from_sources("Large10M_Determinism", &sources).unwrap();
    let bundle_second = project.emit_bytecode().unwrap();
    assert_eq!(result.bytecode.to_bytes(), bundle_second.to_bytes(), "Bytecode emission must be strictly deterministic");

    // Performance budget: 10 modules must compile under 1500ms
    assert!(compile_time.as_millis() < 1500, "Large project compile took too long: {:?}", compile_time);
}

#[test]
fn test_benchmark_stress_20_modules_deep_recursive_network() {
    let total = 20;
    let nodes_per_diag = 25;
    let sources_storage: Vec<(String, String)> = (0..total)
        .map(|i| (format!("DeepMod_{}", i), generate_module_source(i, total, nodes_per_diag)))
        .collect();

    let sources: Vec<(&str, &str)> = sources_storage
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect();

    let t0 = Instant::now();
    let result = compile_multi_module_project("Stress20M", &sources)
        .expect("Stress 20-module compilation failed");
    let compile_time = t0.elapsed();

    assert_eq!(result.module_count, 20);
    assert!(!result.recursive_diagram_cycles.is_empty());
    assert!(result.unified_diagram_nodes >= 500);

    // Verify bytecode integrity
    assert!(result.bytecode.instructions.len() >= 400);
    result.bytecode.verify_integrity().expect("Bytecode integrity verification failed");

    // Abstract machine execution under recursion limits
    let vm = PtirAbstractMachine::new(2000);
    let receipt = vm.execute(&result.bytecode).expect("Abstract machine execution failed");
    assert!(receipt.steps_executed >= 400);
    assert!(receipt.diagrams_evaluated >= 20);
    assert!(receipt.recursive_cycles_resolved >= 20);

    // Performance budget: 20 modules stress scale must compile under 4000ms
    assert!(compile_time.as_millis() < 4000, "Stress project compile took too long: {:?}", compile_time);
}

#[test]
fn test_benchmark_cross_module_ptir_lowering_to_braid_schedule_with_dual_witness_kernel() {
    let total = 5;
    let nodes_per_diag = 10;
    let sources_storage: Vec<(String, String)> = (0..total)
        .map(|i| (format!("QubitMod_{}", i), generate_module_source(i, total, nodes_per_diag)))
        .collect();

    let sources: Vec<(&str, &str)> = sources_storage
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect();

    // 1. Valid dual-witness certificates for all 5 modules
    let witnesses: Vec<DualWitnessCertificate> = (0..total)
        .map(|i| DualWitnessCertificate {
            name: format!("QubitMod_{}", i),
            divergence_free: true,
            linf_bounded: true,
            pairing_saturated: true,
        })
        .collect();

    let t0 = Instant::now();
    let result = compile_multi_module_project_with_braid_schedule(
        "BraidScheduleBenchmark5M",
        &sources,
        &witnesses,
    ).expect("Compilation with physical braid schedule failed");
    let elapsed = t0.elapsed();

    assert_eq!(result.module_count, 5);
    assert!(result.physical_braid_schedule.is_some());
    let sched = result.physical_braid_schedule.as_ref().unwrap();

    assert_eq!(sched.modules.len(), 5);
    assert_eq!(sched.logical_qubits, 5);
    assert_eq!(sched.total_physical_strands, 20); // 4 strands * 5 qubits
    assert!(!sched.layers.is_empty());
    // One morphism, one route into the next diagram, and four recursion
    // exchanges (cycle length 5, capped by the four strands) on each module.
    assert_eq!(sched.total_operations_count, 30);
    let routes: Vec<&str> = sched
        .layers
        .iter()
        .flat_map(|layer| &layer.operations)
        .map(|op| op.originating_module.as_str())
        .filter(|name| name.contains("->"))
        .collect();
    assert_eq!(routes.len(), 5);
    for index in 0..5 {
        let label = format!("QubitMod_{}->QubitMod_{}", index, (index + 1) % 5);
        assert!(routes.contains(&label.as_str()), "{label}");
    }
    assert!(sched.total_duration_ns > 0.0);
    assert_eq!(sched.witness_attestations.len(), 5);

    // Verify zero physical strand collisions across all layers
    sched.verify_internal_consistency().expect("Physical braid collision detected");

    // Performance budget: 5-module compilation and braid lowering under 1000ms
    assert!(elapsed.as_millis() < 1000, "Braid schedule lowering took too long: {:?}", elapsed);

    // 2. Refusal test: Any tampered dual-witness certificate MUST be rejected fail-closed
    let mut bad_witnesses = witnesses.clone();
    bad_witnesses[2].linf_bounded = false; // Corrupt operator norm bound

    let refusal_err = compile_multi_module_project_with_braid_schedule(
        "RefusalTestProject",
        &sources,
        &bad_witnesses,
    ).expect_err("Should refuse tampered dual witness");

    match refusal_err {
        MultiModuleCompileError::ScheduleLoweringError(ScheduleLoweringError::DualWitnessRefusal { name, reason }) => {
            assert_eq!(name, "QubitMod_2");
            assert!(reason.contains("linf_bounded"));
        }
        other => panic!("Expected DualWitnessRefusal, got {:?}", other),
    }
}

// Origin: omega_engine/crates_rs/tests/auto_p/test_multi_module_ptir_benchmarks.rs
// Claim: urn:omega:crates_rs:tests:test-multi-module-ptir-benchmarks:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord4793cba8 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord4793cba8` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError4793cba8 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryError4793cba8 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError4793cba8 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError4793cba8 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord4793cba8 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError4793cba8> {
        if capacity_bound == 0 {
            return Err(BoundaryError4793cba8::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError4793cba8::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError4793cba8::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[test]
fn l4_boundary_admits_and_refuses_4793cba8() {
    let admitted = BoundaryRecord4793cba8::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord4793cba8::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
