//! Rung 5 observer, quotient and normal-form kernels.
//!
//! Each submodule mirrors one group of rung-5 DAG nodes; every section names
//! the node id(s), the Lean module and theorems it mirrors, and its provenance.
//! Everything here is a finite, exact check (usize/u64/i128, Bool): the Lean
//! theorems are general, these functions decide their content on declared
//! finite carriers and refuse (`Err`) malformed input or arithmetic overflow.
//! A passing check is evidence about the instance, not a proof of the theorem.
//!
//! Legacy references are read-only. Revisions consulted:
//! * TFQM `theory_of_finite_quantum_mechanics` @ e45ed2e133920aa3790af8c5e072ee9829898490
//! * anomalon `omega_engine/crates_rs` @ cdbd787a9f011d6e3391db12a04d3c9e5436e8a5
//!   (its `omega_category_theory/src/{finite_moore,rewriting}.rs` are the same
//!   kernels as the TFQM files; the TFQM copies are the ones ported)
//! * 19L57G1 @ 45bb09864f9b52ed5ecf66e977ca81f0ed623de7 (no Rust source for
//!   these nodes; the Lean module of DER-89 cites its revision 217130a)
//! No claim listed in `dag/derivations/integration/tfqm_pfprust_2026-11-11/ERRATA.md`
//! is carried; none of the ported files appears there.

pub mod finite;
pub mod behavioral;
pub mod reflection;
pub mod faithful;
pub mod rewriting;
pub mod kernels;
pub mod adapters;
pub mod genesis;
pub mod pair_transport;
pub mod histories;
