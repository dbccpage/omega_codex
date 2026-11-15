//! Rung 5 completion, dyadic and character kernels.
//!
//! One submodule per group of DAG nodes. Every section names the node id(s), the
//! Lean module and theorem names it mirrors, and its provenance. All arithmetic is
//! exact (`u128`/`i128` with checked operations and `ExactRat`); there is no
//! floating point. Each function decides or computes the content of a Lean
//! statement on a concrete finite instance; none of them is a proof of the
//! universally quantified Lean theorem, and none claims a minimum or a bound.
//!
//! Legacy revision consulted (read-only):
//! theory_of_finite_quantum_mechanics @ e45ed2e133920aa3790af8c5e072ee9829898490
//! (`code/rust/src/number_theory/dyadic_presentation.rs`,
//! `code/rust/src/wdp/dyadic_character_adapter.rs`,
//! `code/rust/src/wdp/distinct_image_completion.rs`).
//! Claims listed in `dag/derivations/integration/tfqm_pfprust_2026-11-11/ERRATA.md` are
//! not carried; none of the three files above is named there.
//!
//! Open obligations that are NOT implemented here: OWE-47 (selecting the integer
//! threads of the dyadic dual and their topology), OWE-48 (the circle dual U(1)
//! and the Haar integral of characters), OWE-49 (one scalar ring with a primitive
//! `2^n`-th root of unity for every `n`). See `characters` for where they bite.

pub mod protected;
pub mod constraints;
pub mod dyadic;
pub mod component;
pub mod characters;
