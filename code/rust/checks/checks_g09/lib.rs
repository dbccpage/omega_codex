//! Repository checks, group 09.
//!
//! - [`lean_mutation`]: the harness behind the `tests/*_mutations.rs` files. Each
//!   of those compiles a Lean module and a list of one-edit mutants with `lean`
//!   and requires the original to compile and every mutant to fail.
//! - [`pyjson`]: an insertion-ordered JSON value, written in the layout of
//!   Python's `json.dumps`, so regenerated artifacts keep their bytes.
//! - [`build_registry`]: builds or checks the legacy claim registry.
//! - [`admission_replay_checks`]: a finite oracle for the AdmissionReplay walk.
//! - [`priced_observation_digests`]: statement digests of `PricedObservation`.
//! - [`register_m5`]: the one-time registration of nodes TFQ-0615..TFQ-0678.
//! - [`textscan`]: the few fixed text patterns the checks search for.

pub mod admission_replay_checks;
pub mod build_registry;
pub mod lean_mutation;
pub mod priced_observation_digests;
pub mod pyjson;
pub mod register_m5;
pub mod textscan;

pub mod activation_density;

pub mod activation_foc;

pub mod product_of_experts;

pub mod expert_aggregation;

pub mod lggr_synthetic_figures;

pub mod lggr_synthetic_render;

pub mod lggr_epk;
