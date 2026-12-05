//! Witnessed Difference Programme (WDP): exact rational and integer finite checks.
//!
//! Port of `code/python/src/wdp/` (core modules and `chapters/`), made on 2026-11-12,
//! consolidated together with `genesis_bridges` and `standalone_calculi` directly under
//! `code/rust/wdp/`. `wdp.quantum_supplements` lives under physics and is re-exported on the root crate.
//!
//! Arithmetic is exact: `num_rational::BigRational` for Python `Fraction`, and integer
//! types elsewhere. No API takes or returns a float. Python's `Accepted`/`Refused` is
//! `Result<T, Refused>` with the same refusal codes ([`core_types::RefusalCode`]).
//! Each module documents what it reconstructs, what it changes, and what it drops.
//! A passing check here is a statement about the finite inputs it evaluated.
//! AuthorityEffect: None.

pub mod canonical_chapters;
pub mod chapters;
pub mod clock_comparison;
pub mod cochains;
pub mod core_types;
pub mod digest;
pub mod discrete_gauge_and_topology;
pub mod genesis_and_sn;
pub mod genesis_bridges;
pub mod linalg;
pub mod observer_completion;
pub mod obstruction;
pub mod quantum_foundations;
pub mod rejection_and_compression;
pub mod sameness_and_refinement;
pub mod standalone_calculi;
pub mod swap_coherence;
pub mod witness;

pub use canonical_chapters::{
    evaluate_all_canonical_chapters, evaluate_canonical_chapter, CANONICAL_CHAPTER_REGISTRY,
};
pub use cochains::{
    check_nilpotence_d1_d0, check_nilpotence_d2_d1, complete_graph_cycle_rank,
    complete_graph_edges, d0_adjoint, d0_matrix, d1_matrix, d1_operator_norm_1to1, d2_matrix,
    FiniteComplex,
};
pub use core_types::{
    rat, rint, AuthorityEffect, GaussianRational, Matrix, Outcome, Rat, RefusalCode, Refused,
    Value,
};
pub use digest::payload_digest;
pub use obstruction::{
    classify_signature, compute_obstruction_signature, exact_quotient_l1, solve_standard_lp,
    verify_quotient_certificate, verify_standard_lp, DiagnosticClass, LinearProgramSolution,
    ObstructionSignature, QuotientCertificate,
};
pub use witness::{make_witness, verify_witness, ReaccessReceipt, Registration, WitnessReceipt};
