//! Kernel test target for spine rung module `src/spine/succession/`: compiles each mirror file again
//! inside this test crate so its unit tests run as the [[test]] target `spine_succession`, which
//! DAG nodes can name in `artifacts.rust_checks`. Finite checks on bounded instances, not proofs;
//! each file's own header states its DAG ids, Lean statements and bounds.

#![allow(dead_code, unused_imports)]

// Crate-root names that some mirror files reach through `crate::`.
pub use omega_codex_kernels::{gcd_u128, ExactRat};

#[path = "../../src/spine/succession"]
mod succession {
pub mod regime4_no_return;
pub mod relational_retention;
pub mod naturals;
pub mod additive_reach_containment;
pub mod additive_tensor_completion;
pub mod succession_paths;
pub mod semiring_lumpability;
pub mod finite_carrier_core;
pub mod rejection_reuse;
pub mod relation_laws;
pub mod retention_choices;
pub mod finite_distinction;
pub mod pair_quotient;
pub mod demand_closure;
pub mod history_compression;
pub mod certified_progress;
pub mod finite_process_composition;
pub mod cancellation;
pub mod prefix_endpoint;
pub mod prefix_threads;
pub mod generator_trace;
pub mod primitive_passage;
pub mod sink_totalised;
pub mod simulation_cycle;
pub mod rung_counts;
pub mod two_ness_floor;
pub mod carrying_map;
pub mod path_action;
pub mod path_sum;
pub mod quadratic_path_sum;
}
