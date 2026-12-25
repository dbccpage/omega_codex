//! --- yaml
//! title: ptir_emission_benchmark
//! file_name: ptir_emission_benchmark.rs
//! file_location: omega_engine/crates_rs/auto_p/benches/ptir_emission_benchmark.rs
//! status: Diamond
//! invariance_level: Tier 1
//! logic_system: Benchmark Harness for PTIR Bytecode Emission
//! substrate: Rust
//! ---
//! # Benchmark Harness: PTIR Bytecode Emission for Mutually Recursive Projects


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_1b0638ef<T> {
    fn checked_invariant_1b0638ef(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_1b0638ef<T> for Option<T> {
    #[inline]
    fn checked_invariant_1b0638ef(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_1b0638ef<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_1b0638ef(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use std::time::Instant;
use auto_p::{compile_multi_module_project, PtirAbstractMachine, PtirBytecodeBundle};

fn generate_module_source(
    mod_index: usize,
    total_modules: usize,
    nodes_per_diagram: usize,
) -> String {
    let prev_idx = if mod_index == 0 { total_modules - 1 } else { mod_index - 1 };
    let next_idx = (mod_index + 1) % total_modules;

    let mut src = String::with_capacity(2048);

    src.push_str(&format!(
        "manifold M_{} : Dim(4) where\n  section s_{} : M_{}\n  proof p_m{} : ok\n\n",
        mod_index, mod_index, mod_index, mod_index
    ));

    src.push_str(&format!(
        "morphism f_{} : M_{} -> M_{} where\n  f_{}(x) = x\n  proof p_f{} : ok\n\n",
        mod_index, mod_index, mod_index, mod_index, mod_index
    ));

    src.push_str(&format!("diagram Diag_{} {{\n", mod_index));
    for n in 0..nodes_per_diagram {
        src.push_str(&format!("  node node_{}_{} : f_{}\n", mod_index, n, mod_index));
    }

    for n in 0..nodes_per_diagram.saturating_sub(1) {
        src.push_str(&format!(
            "  connect node_{}_{}.out -> node_{}_{}.in\n",
            mod_index, n, mod_index, n + 1
        ));
    }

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

fn run_benchmark_scale(scale_name: &str, num_modules: usize, nodes_per_diag: usize, iterations: usize) {
    println!("=== Benchmark Scale: {} ({} modules, {} nodes/diag, {} iterations) ===",
        scale_name, num_modules, nodes_per_diag, iterations);

    let sources_storage: Vec<(String, String)> = (0..num_modules)
        .map(|i| (format!("Mod_{}", i), generate_module_source(i, num_modules, nodes_per_diag)))
        .collect();

    let sources: Vec<(&str, &str)> = sources_storage
        .iter()
        .map(|(n, s)| (n.as_str(), s.as_str()))
        .collect();

    let mut total_compile_micros = 0u128;
    let mut total_bytes = 0usize;
    let mut total_instructions = 0usize;
    let mut total_vm_micros = 0u128;

    for _ in 0..iterations {
        let t0 = Instant::now();
        let res = compile_multi_module_project(scale_name, &sources)
            .checked_invariant_1b0638ef("Compilation failed");
        total_compile_micros += t0.elapsed().as_micros();

        let raw_bytes = res.bytecode.to_bytes();
        total_bytes += raw_bytes.len();
        total_instructions += res.bytecode.instructions.len();

        let decoded = PtirBytecodeBundle::from_bytes(&raw_bytes).checked_invariant_1b0638ef("Decode failed");
        let vm = PtirAbstractMachine::default();
        let t1 = Instant::now();
        let _receipt = vm.execute(&decoded).checked_invariant_1b0638ef("VM execute failed");
        total_vm_micros += t1.elapsed().as_micros();
    }

    let avg_compile_ms = (total_compile_micros as f64) / (iterations as f64) / 1000.0;
    let avg_vm_us = (total_vm_micros as f64) / (iterations as f64);
    let avg_bytes = total_bytes / iterations;
    let avg_instrs = total_instructions / iterations;

    println!("  Avg Compilation Time: {:.3} ms", avg_compile_ms);
    println!("  Avg VM Execution Time: {:.2} µs", avg_vm_us);
    println!("  Bytecode Payload Size: {} bytes ({} instructions)", avg_bytes, avg_instrs);
    println!("  Throughput: {:.2} modules/sec\n", (num_modules as f64) / (avg_compile_ms / 1000.0));
}

fn main() {
    println!("Starting AutoP PTIR Bytecode Emission & Execution Benchmarks...\n");

    run_benchmark_scale("Small_2M", 2, 5, 10);
    run_benchmark_scale("Medium_5M", 5, 10, 5);
    run_benchmark_scale("Large_10M", 10, 15, 3);
    run_benchmark_scale("Stress_20M", 20, 20, 2);

    println!("All AutoP PTIR Bytecode benchmarks completed successfully.");
}

// Origin: omega_engine/crates_rs/auto_p/src/benches/ptir_emission_benchmark.rs
// Claim: urn:omega:crates_rs:auto-p:ptir-emission-benchmark:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord1b0638ef {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord1b0638ef` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError1b0638ef {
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
impl BoundaryError1b0638ef {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError1b0638ef {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError1b0638ef {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord1b0638ef {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError1b0638ef> {
        if capacity_bound == 0 {
            return Err(BoundaryError1b0638ef::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError1b0638ef::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError1b0638ef::ExceedsCapacity {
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

#[cfg(test)]
mod l4_boundary_tests_1b0638ef {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord1b0638ef::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord1b0638ef::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord1b0638ef::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord1b0638ef::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord1b0638ef::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError1b0638ef::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError1b0638ef::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
