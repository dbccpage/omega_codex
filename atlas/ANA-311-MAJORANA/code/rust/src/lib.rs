//! Paper-local byte copies of the Rust witnesses named by the finite readout note.
//!
//! AuthorityEffect: None. This package is not a workspace member.
//! Edit `code/rust/sciences/physics/quantum_physics/majorana`, then refresh these files.
//! `readout_replay.rs` stays a separate `rustc` file and does not link this package.

pub mod complexes;
pub mod gf2_terminalizer;
pub mod harmonic;
pub mod lp_dual;
pub mod majorana_fock_algebra;
pub mod repair_limit;
pub mod tetron;
