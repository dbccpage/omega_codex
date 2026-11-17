//! Cochain and BQNF layer of the simplex-normal-forms port.
//!
//! Python source -> Rust module:
//! - rop/result.py, rop/ok.py, rop/err.py, rop/refusal.py -> [`rop`]
//! - sales_cochain.py -> [`sales_cochain`] (extremum and dyadic quantile cochains, CDC)
//! - bqnf_extrema.py -> [`bqnf_extrema`]
//! - bqnf_repair.py -> [`bqnf_repair`]
//! - domain/fixture_ports.py, bqnf_fixture_loader.py -> [`fixture_ports`]
//! - domain/bqnf_validator.py -> [`bqnf_validator`]
//! - domain/bqnf_fsign.py -> [`bqnf_fsign`]
//! - sn_forms.py -> [`sn_forms`]; sn_dispatch.py -> [`sn_dispatch`]
//! - relational_eval.py -> [`relational_eval`]
//! - evaluator.py -> [`evaluator`], with the SQLite tables replaced by [`store`]
//!
//! [`pyval`] holds the Python value semantics the dynamic fixtures need.

pub mod bqnf_extrema;
pub mod bqnf_fsign;
pub mod bqnf_repair;
pub mod bqnf_validator;
pub mod evaluator;
pub mod fixture_ports;
pub mod pyval;
pub mod relational_eval;
pub mod rop;
pub mod sales_cochain;
pub mod sn_dispatch;
pub mod sn_forms;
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
pub use bqnf_validator::{AverageState, BqnfBoundary, BqnfCdcEvent, BqnfEvaluationResult, BqnfRepair, BqnfValidator};
pub use evaluator::NormalFormsEvaluator;
pub use fixture_ports::{parse_bqnf_fixture_payload, BqnfFixture, BqnfFixtureLoaderPort, BqnfFixtures, JsonYamlBqnfFixtureLoader};
pub use pyval::{PyError, PyErrorKind};
pub use relational_eval::{evaluate_5nf_project_join_integrity, normalize_0nf_to_1nf, FlatEnrollment, JoinWitness5nf};
pub use rop::{sequence, traverse, Refusal, RefusalFieldError, RopResult, RopResultExt, UnwrapError};
pub use sales_cochain::{
    apply_sales_cdc, base_cell, cochain_add, cochain_remove, compute_true_median, estimate_quantile,
    quantile_cochain_add, quantile_cochain_remove, rebalance_quantile_cochain, verify_quantile_cochain_invariants,
    BucketSettings, CdcOptions, RebalanceReport, RebalanceTotals, SalesCdcEvent,
};
pub use sn_dispatch::{
    checker_for, evaluate_rpcnf, evaluate_sn_state_transition, evaluate_sn_transition, lookup_form, resolve_contract,
    Atom, SnTransition, RPCNF_ID,
};
pub use sn_forms::{
    evaluate_sn_pdnf, evaluate_sn_pvnf, evaluate_sn_rpnf, evaluate_sn_scnf, evaluate_sn_state, Form, FormOutcome,
};
pub use store::{NormalFormsStore, QuantileBucketRow, RealKey};
