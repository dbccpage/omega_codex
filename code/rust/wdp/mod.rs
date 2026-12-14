//! # RETIREMENT / REFERENCE BANNER — UNCOMPILED ORPHAN TREE
//!
//! **This `mod.rs` is not declared by `lib.rs` or by any Cargo target, and
//! must not be wired into the crate without a fresh decision.** Its static
//! `mod` closure is 73 files / 10,159 lines (this file, 15 other root files,
//! `chapters/` ×23, `genesis_bridges/` ×25, `standalone_calculi/` ×9) with
//! zero overlap with the 316 files reachable from `lib.rs` and zero
//! mirror-internal consumers outside the tree itself. It is the 2026-11-12
//! port of `code/python/src/wdp/`, retained here only as reference pending
//! Jeremy's keep-as-reference-or-delete decision; see `DELETION_LIST.md`
//! in the consolidation workspace for the file-by-file list and evidence.
//! Nothing in this tree is compiled, tested, or part of the public API of
//! `engine_wdp`, and no claim in it is checked by the crate's test suite
//! (its only 2 `#[test]`s, in `linalg.rs`, never run).
//!
//! Competing live owners — this tree must not be treated as an owner of
//! any of these concepts, and re-wiring it would collide with them:
//! - `cochains.rs` (`FiniteComplex` over `i64`, tetrahedra, d0/d1/d2) vs
//!   live `engine_cochains.rs`, exposed as `crate::cochains` via `#[path]`
//!   in `lib.rs` (`FiniteComplex` over named `String` vertices, validated).
//! - `obstruction.rs` (self-contained LP / obstruction-signature stack) vs
//!   live `engine_obstruction.rs`, exposed as `crate::obstruction` via
//!   `#[path]` (exact ℚ quotient delegated to `engine_solvers`).
//! - `core_types.rs` (`AuthorityEffect`, `rat`/`rint`, `Outcome`/`Refused`,
//!   `Value`, `GaussianRational`) vs live `types.rs` + `error.rs`
//!   (`WdpError`).
//! - `digest.rs` (hand-rolled SHA-256, Python-style canonical JSON) vs
//!   live `types.rs` digests (`sha2`/`blake3`); do not revive the
//!   hand-rolled hash.
//! - `linalg.rs` (exact `Rat` linear algebra) vs the external
//!   `linear_algebra` crate the live code delegates to.
//! - `witness.rs` and `standalone_calculi/witnessed_reasoning.rs` vs live
//!   `witnessed_reasoning.rs` / `witnessed_reasoning_replay.rs` (disjoint
//!   APIs under the same concept name).
//!
//! Deletion, if Jeremy chooses it, is a separate reviewable change; this
//! banner deletes nothing and grants no authority. AuthorityEffect: None.
//!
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
