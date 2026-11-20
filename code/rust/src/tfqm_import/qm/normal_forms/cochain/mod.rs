//! BQNF incremental repair over the sales cochains, and the BQNF-FSIGN
//! fermion-sign certificate gate. AuthorityEffect: None.
//!
//! Copied from omega_codex code/rust/checks/normal_forms/src/cochain/ (the
//! Rust port of simplex-normal-forms 17a9adf, checked there against pinned
//! Python reference outputs). Only the module paths changed.
//!
//! Python source -> Rust module:
//! - sales_cochain.py -> [`sales_cochain`] (extremum and dyadic quantile cochains, CDC)
//! - bqnf_extrema.py -> [`bqnf_extrema`]
//! - bqnf_repair.py -> [`bqnf_repair`]
//! - domain/bqnf_fsign.py -> [`bqnf_fsign`]
//! - normal_forms_schema.sql and schema_totality.py tables -> [`store`]
//!
//! [`pyval`] holds the Python value semantics the dynamic fixtures need.
//!
//! `crate::fsp::bqnf` routes a sign-obstruction packet by its measured
//! metrics; [`bqnf_fsign`] checks a fermion-sign certificate proposal against
//! a host. They read different inputs and share no code.

pub mod bqnf_extrema;
pub mod bqnf_fsign;
pub mod bqnf_repair;
pub mod pyval;
pub mod sales_cochain;
pub mod store;

pub use bqnf_extrema::{
    accumulate_delta, apply_addition, apply_removal, ensure_extrema_repair_log_table, RegionCache, RegionDelta,
    RegionState, RepairTally,
};
pub use bqnf_fsign::{
    exp_minus_rational_bounds, verify_bqnf_fsign, verify_c3_exact_gap, BqnfFsignCertificateGate, BqnfFsignResult,
    FsignError, TERMINAL_ACTION_MAP,
};
pub use bqnf_repair::{process_bqnf_incremental_repair, RepairOptions, RepairReport};
pub use pyval::{PyError, PyErrorKind};
pub use sales_cochain::{
    apply_sales_cdc, base_cell, cochain_add, cochain_remove, compute_true_median, estimate_quantile,
    quantile_cochain_add, quantile_cochain_remove, rebalance_quantile_cochain, verify_quantile_cochain_invariants,
    BucketSettings, CdcOptions, RebalanceReport, RebalanceTotals, SalesCdcEvent,
};
pub use store::{NormalFormsStore, QuantileBucketRow, RealKey};
