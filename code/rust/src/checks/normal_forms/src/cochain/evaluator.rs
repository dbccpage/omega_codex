//! Session object that delegates normal-form evaluation.
//!
//! Ports evaluator.py (`NormalFormsEvaluator`). The Python session owns a
//! SQLite connection with the golden schema installed; this one owns an
//! in-memory [`NormalFormsStore`] holding the same tables, and every method
//! delegates to the same function the Python method delegates to.
//! `transaction` commits on success and restores the state at entry on error.

use super::bqnf_repair::{process_bqnf_incremental_repair, RepairOptions, RepairReport};
use super::pyval::PyError;
use super::relational_eval::{evaluate_5nf_project_join_integrity, normalize_0nf_to_1nf, FlatEnrollment, JoinWitness5nf};
use super::sales_cochain::{
    apply_sales_cdc, compute_true_median, estimate_quantile, rebalance_quantile_cochain,
    verify_quantile_cochain_invariants, BucketSettings, CdcOptions, RebalanceReport, RebalanceTotals, SalesCdcEvent,
};
use super::sn_dispatch::{evaluate_sn_transition, resolve_contract, SnTransition};
use super::sn_forms::{evaluate_sn_pdnf, evaluate_sn_pvnf, evaluate_sn_rpnf, evaluate_sn_scnf, evaluate_sn_state, FormOutcome};
use super::store::NormalFormsStore;
use serde_json::{Map, Value};
use std::path::Path;

type Fixture = Map<String, Value>;

/// Own one normal-forms session.
#[derive(Clone, Debug, Default)]
pub struct NormalFormsEvaluator {
    store: NormalFormsStore,
}

impl NormalFormsEvaluator {
    /// An empty in-memory session (`NormalFormsEvaluator(in_memory=True)`).
    pub fn new() -> Self {
        Self::default()
    }

    /// A session over an existing store (`NormalFormsEvaluator(conn=...)`).
    pub fn with_store(store: NormalFormsStore) -> Self {
        NormalFormsEvaluator { store }
    }

    /// The session tables (the Python `evaluator.conn`).
    pub fn store(&self) -> &NormalFormsStore {
        &self.store
    }

    pub fn store_mut(&mut self) -> &mut NormalFormsStore {
        &mut self.store
    }

    /// Run `f` as one transaction: kept on `Ok`, rolled back to the entry state on `Err`.
    pub fn transaction<T, E>(&mut self, f: impl FnOnce(&mut NormalFormsStore) -> Result<T, E>) -> Result<T, E> {
        let snapshot = self.store.clone();
        let out = f(&mut self.store);
        if out.is_err() {
            self.store = snapshot;
        }
        out
    }

    /// End the session, returning its tables.
    pub fn close(self) -> NormalFormsStore {
        self.store
    }

    pub fn resolve_contract(contract_id: &str, contract_path: Option<&Path>) -> Result<Map<String, Value>, PyError> {
        resolve_contract(contract_id, contract_path)
    }

    pub fn normalize_0nf_to_1nf(&mut self, raw_records: &[(i64, &str, &str)]) -> Result<Vec<FlatEnrollment>, PyError> {
        normalize_0nf_to_1nf(&mut self.store, raw_records)
    }

    pub fn evaluate_5nf_project_join_integrity(
        &mut self,
        fill2_tuples: &[(&str, &str, &str)],
    ) -> Result<JoinWitness5nf, PyError> {
        evaluate_5nf_project_join_integrity(&mut self.store, fill2_tuples)
    }

    pub fn apply_sales_cdc(&mut self, event: &SalesCdcEvent, options: &CdcOptions) -> Result<RebalanceTotals, PyError> {
        apply_sales_cdc(&mut self.store, event, options)
    }

    pub fn rebalance_quantile_cochain(&mut self, region: &str, settings: &BucketSettings) -> Result<RebalanceReport, PyError> {
        rebalance_quantile_cochain(&mut self.store, region, settings)
    }

    pub fn verify_quantile_cochain_invariants(&self, region: Option<&str>) -> (bool, Vec<String>) {
        verify_quantile_cochain_invariants(&self.store, region)
    }

    pub fn estimate_quantile(&self, region: &str, q: f64) -> Option<f64> {
        estimate_quantile(&self.store, region, q)
    }

    pub fn compute_true_median(&self, region: &str) -> Option<f64> {
        compute_true_median(&self.store, region)
    }

    pub fn process_bqnf_incremental_repair(&mut self, options: &RepairOptions) -> Result<RepairReport, PyError> {
        process_bqnf_incremental_repair(&mut self.store, options)
    }

    /// Alias of `process_bqnf_incremental_repair`.
    pub fn incremental_cdc_cache_maintenance(&mut self, options: &RepairOptions) -> Result<RepairReport, PyError> {
        self.process_bqnf_incremental_repair(options)
    }

    pub fn evaluate_sn_transition(
        &self,
        contract_id: &str,
        fixture: &Fixture,
        contract_path: Option<&Path>,
    ) -> Result<SnTransition, PyError> {
        evaluate_sn_transition(contract_id, fixture, contract_path)
    }

    pub fn evaluate_sn_pdnf(&self, fixture: &Fixture, route_map: Option<&Fixture>) -> Result<FormOutcome, PyError> {
        evaluate_sn_pdnf(fixture, route_map)
    }

    pub fn evaluate_sn_rpnf(&self, fixture: &Fixture, route_map: Option<&Fixture>) -> Result<FormOutcome, PyError> {
        evaluate_sn_rpnf(fixture, route_map)
    }

    pub fn evaluate_sn_scnf(&self, fixture: &Fixture, route_map: Option<&Fixture>) -> Result<FormOutcome, PyError> {
        evaluate_sn_scnf(fixture, route_map)
    }

    pub fn evaluate_sn_state(&self, fixture: &Fixture, route_map: Option<&Fixture>) -> Result<FormOutcome, PyError> {
        evaluate_sn_state(fixture, route_map)
    }

    pub fn evaluate_sn_pvnf(&self, fixture: &Fixture, route_map: Option<&Fixture>) -> Result<FormOutcome, PyError> {
        evaluate_sn_pvnf(fixture, route_map)
    }
}
