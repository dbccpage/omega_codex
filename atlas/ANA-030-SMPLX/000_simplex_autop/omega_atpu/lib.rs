//! ATPU v0: an exact boundary-algebra engine with certificates.
//!
//! AuthorityEffect: None. Every engine here, CPU or GPU, is a *proposer*: it
//! returns a result together with a certificate. The host checker in
//! [`modp::check_rank_certificate`], [`rational::check_rational_rank`] and
//! [`persistence::check_persistence`] accepts or rejects that certificate by
//! comparison (matrix products and structural inspection). It never re-runs the
//! elimination. [`vm::execute`] reports `Certified` only after the check passes.
//!
//! Arithmetic is exact throughout: residues mod a prime `p < 2^31` held in
//! `u32` with `u64` products, integers in `i64`/`BigInt`, rationals in
//! `BigRational`. There are no floats in this crate.
//!
//! Design note: `/mnt/project-files/reports/atpu_rough_design_2026-11-11/design.md`
//! (project files), NF draft section 16 (`AtpuOp`), and the archived analog
//! prototype `omega_engine_archive/omega_engine_v0.0.1/src/compiler/tqc_atpu.rs`,
//! which this crate does not reuse because it is float-based and uncertified.

pub mod complex;
pub mod error;
pub mod fixtures;
pub mod matrix;
pub mod modp;
pub mod persistence;
pub mod rational;
pub mod receipt;
pub mod verify;
pub mod vm;

#[cfg(feature = "cuda")]
pub mod cuda;

pub use complex::SimplicialComplex;
pub use error::{AtpuError, CertificateRejection, RefusalReason};
pub use matrix::IntMatrix;
pub use modp::{
    check_rank_certificate, check_rank_certificate_for, CpuEngine, ModPRankCertificate, RankEngine,
};
pub use verify::{verify, VerifyError, VerifyRejection};
pub use vm::{execute, AtpuBudget, AtpuOp, AtpuOutcome, AtpuResult, AtpuRun};
