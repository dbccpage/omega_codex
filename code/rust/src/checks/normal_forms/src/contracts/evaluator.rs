//! Relational normal forms and the BQNF incremental evaluator.
//!
//! Ports `normal_forms/nf_evaluator.py` (`NormalFormsEvaluator` and
//! `evaluate_sn_state_transition`). The Python keeps its state in an in-memory
//! SQLite database built from `normal_forms_schema.sql` with totality fences
//! installed. Here the tables the evaluator touches are plain Rust
//! collections that keep the SQLite behaviour the results depend on:
//!
//! - primary keys and `UNIQUE` errors (`UNIQUE constraint failed: ...`), the
//!   `CHECK` on `sales_cdc_log.op_type`, and the totality fences
//!   (`null protected fact`), raised at the same point of each method; as in
//!   Python, statements that ran before a failing one are not rolled back;
//! - rowid order for unordered `SELECT`s, `AUTOINCREMENT` keys for the logs;
//! - REAL columns: a NaN binds as NULL; `SUM` uses SQLite's
//!   Kahan-Babuska-Neumaier summation in rowid order;
//! - `EXCEPT` returns distinct rows in sorted order.
//!
//! Amounts stay `f64` because the Python stores them as SQLite REAL and
//! compares them with float equality on purpose (see the schema comments).
//!
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;

use super::model::load_json;
use super::paths;
use super::pyvalue::{py_eq, py_str, py_strip, PyDict, PyValue};
use super::schema_totality::{normal_forms_schema_declarations, SqlRow, SqlValue, TotalityFence};
use super::ContractError;

/// Errors raised where the Python evaluator raises.
#[derive(Clone, Debug, PartialEq)]
pub enum EvaluatorError {
    /// `sqlite3.IntegrityError` (constraint, `CHECK` or totality fence).
    Integrity(String),
    /// Python `ValueError`.
    Value(String),
    /// Python `OverflowError` (an amount whose bucket index has no integer).
    Overflow(String),
    /// Loading or reading a contract failed.
    Contract(ContractError),
}

impl fmt::Display for EvaluatorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EvaluatorError::Integrity(m) | EvaluatorError::Value(m) | EvaluatorError::Overflow(m) => f.write_str(m),
            EvaluatorError::Contract(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for EvaluatorError {}

impl From<ContractError> for EvaluatorError {
    fn from(e: ContractError) -> Self {
        EvaluatorError::Contract(e)
    }
}

const NULL_FACT: &str = "null protected fact";

/// One flattened 1NF row returned by [`NormalFormsEvaluator::normalize_0nf_to_1nf`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlatEnrollment {
    pub student_id: i64,
    pub student_name: String,
    pub course_code: String,
}

/// One row of `student_enrollments_1nf`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Enrollment1nf {
    pub student_id: i64,
    pub student_name: String,
    pub course_code: String,
    pub course_title: String,
    pub instructor_id: i64,
    pub instructor_office: String,
}

/// A `(consultant_id, company_id, product_id)` triple.
pub type ConsultingTuple = (String, String, String);

/// Result of [`NormalFormsEvaluator::evaluate_5nf_project_join_integrity`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProjectJoinWitness {
    pub fill2_count: usize,
    pub shell2_count: usize,
    pub spurious_tuples_count: usize,
    /// Rows of `consulting_spurious_tuples` (sorted, as `EXCEPT` returns them).
    pub spurious_tuples: Vec<ConsultingTuple>,
    pub instance_obeys_declared_ternary_join: bool,
    /// Always `None`: the method does not decide schema-level 5NF.
    pub schema_in_5nf: Option<bool>,
    /// Kept for the instance witness (equals `instance_obeys_declared_ternary_join`).
    pub is_5nf_compliant: bool,
}

/// One row of `sales_cdc_log`.
#[derive(Clone, Debug, PartialEq)]
pub struct CdcLogRow {
    pub cdc_id: i64,
    pub op_type: String,
    pub sale_id: i64,
    pub old_region: Option<String>,
    pub new_region: Option<String>,
    pub old_amount: Option<f64>,
    pub new_amount: Option<f64>,
    pub processed: bool,
}

/// One row of `extrema_repair_log`.
#[derive(Clone, Debug, PartialEq)]
pub struct ExtremaRepairLogRow {
    pub repair_id: i64,
    pub region: String,
    pub op_type: String,
    pub affected_amount: Option<f64>,
    pub is_destructive: bool,
    pub cochain_available: bool,
    pub terminal_route: String,
    pub old_min: Option<f64>,
    pub new_min: Option<f64>,
    pub old_max: Option<f64>,
    pub new_max: Option<f64>,
    pub recomputation_fallback_executed: bool,
}

/// One row of `quantile_repair_log`.
#[derive(Clone, Debug, PartialEq)]
pub struct QuantileRepairLogRow {
    pub repair_id: i64,
    pub region: String,
    pub op_type: String,
    pub affected_amount: Option<f64>,
    pub estimated_median: Option<f64>,
    pub true_median: Option<f64>,
    pub error_delta: Option<f64>,
    pub tolerance: Option<f64>,
    pub within_tolerance: bool,
    pub terminal_route: String,
    pub recomputation_fallback_executed: bool,
}

/// One bucket of `region_quantile_cochain`.
#[derive(Clone, Debug, PartialEq)]
pub struct QuantileBucket {
    pub lower_bound: f64,
    pub upper_bound: f64,
    pub count: i64,
}

/// One row of `region_sales_cache`.
#[derive(Clone, Debug, PartialEq)]
pub struct CacheRow {
    pub total_sales: f64,
    pub sale_count: i64,
    pub min_amount: Option<f64>,
    pub max_amount: Option<f64>,
    pub median_amount: Option<f64>,
}

/// Additive delta per region (`deltas_applied`).
#[derive(Clone, Debug, PartialEq)]
pub struct RegionDelta {
    pub amount: f64,
    pub count: i64,
}

/// Result of [`NormalFormsEvaluator::process_bqnf_incremental_repair`].
#[derive(Clone, Debug, PartialEq)]
pub struct BqnfRepairReport {
    /// `Preserve`, `Repair`, `Recompute` or `Unsupported`.
    pub terminal: String,
    pub events_processed: usize,
    /// Present only when events were processed.
    pub deltas_applied: Option<BTreeMap<String, RegionDelta>>,
    pub verified_consistent: bool,
    /// Present only on the `Unsupported` route.
    pub error: Option<String>,
    pub cached_state: BTreeMap<String, (f64, i64)>,
    pub cached_extrema: BTreeMap<String, (Option<f64>, Option<f64>)>,
    pub cached_medians: BTreeMap<String, Option<f64>>,
    pub extrema_repairs: i64,
    pub fallback_recomputations: i64,
    pub quantile_repairs: i64,
    pub quantile_fallback_recomputations: i64,
}

/// SQLite binds a NaN as NULL.
fn bind_real(x: Option<f64>) -> Option<f64> {
    x.filter(|v| !v.is_nan())
}

/// SQLite `sum()` over REAL values (Kahan-Babuska-Neumaier, SQLite 3.43+).
pub fn sqlite_sum(values: &[f64]) -> Option<f64> {
    if values.is_empty() {
        return None;
    }
    let (mut sum, mut err) = (0.0f64, 0.0f64);
    for &r in values {
        let s = sum;
        let t = s + r;
        if s.abs() > r.abs() {
            err += (s - t) + r;
        } else {
            err += (r - t) + s;
        }
        sum = t;
    }
    Some(if err.is_finite() { sum + err } else { sum })
}

fn sql_min(values: &[f64]) -> Option<f64> {
    values.iter().copied().fold(None, |acc, v| match acc {
        Some(m) if !(v < m) => Some(m),
        _ => Some(v),
    })
}

fn sql_max(values: &[f64]) -> Option<f64> {
    values.iter().copied().fold(None, |acc, v| match acc {
        Some(m) if !(v > m) => Some(m),
        _ => Some(v),
    })
}

/// `int(math.floor(amount / bucket_width))`, with Python's errors, then the
/// SQLite INTEGER range check.
fn bucket_of(amount: f64, bucket_width: f64) -> Result<i64, EvaluatorError> {
    let q = (amount / bucket_width).floor();
    if q.is_nan() {
        return Err(EvaluatorError::Value("cannot convert float NaN to integer".into()));
    }
    if q.is_infinite() {
        return Err(EvaluatorError::Overflow("cannot convert float infinity to integer".into()));
    }
    if q < -9.223372036854775808e18 || q >= 9.223372036854775808e18 {
        return Err(EvaluatorError::Overflow("Python int too large to convert to SQLite INTEGER".into()));
    }
    Ok(q as i64)
}

/// The in-memory normal-forms session (`NormalFormsEvaluator`).
#[derive(Clone, Debug)]
pub struct NormalFormsEvaluator {
    fences: BTreeMap<String, TotalityFence>,
    records_0nf: BTreeMap<i64, (String, String)>,
    enrollments_1nf: Vec<Enrollment1nf>,
    fill2: BTreeSet<ConsultingTuple>,
    base_sales: BTreeMap<i64, (String, f64)>,
    cache: Vec<(i64, String, CacheRow)>,
    cdc_log: Vec<CdcLogRow>,
    next_cdc_id: i64,
    extremum_cochain: BTreeMap<String, Vec<(f64, i64)>>,
    quantile_cochain: BTreeMap<(String, i64), QuantileBucket>,
    extrema_log: Vec<ExtremaRepairLogRow>,
    next_extrema_id: i64,
    quantile_log: Vec<QuantileRepairLogRow>,
    next_quantile_id: i64,
}

impl Default for NormalFormsEvaluator {
    fn default() -> Self {
        Self::new()
    }
}

fn text(s: &Option<String>) -> SqlValue {
    s.as_ref().map(|t| SqlValue::Text(t.clone())).unwrap_or(SqlValue::Null)
}

fn real(x: Option<f64>) -> SqlValue {
    bind_real(x).map(SqlValue::Real).unwrap_or(SqlValue::Null)
}

impl NormalFormsEvaluator {
    /// A fresh session: empty tables, totality fences installed.
    pub fn new() -> Self {
        let fences = normal_forms_schema_declarations()
            .into_iter()
            .map(|(t, info)| (t.clone(), TotalityFence { table: t, info }))
            .collect();
        NormalFormsEvaluator {
            fences,
            records_0nf: BTreeMap::new(),
            enrollments_1nf: Vec::new(),
            fill2: BTreeSet::new(),
            base_sales: BTreeMap::new(),
            cache: Vec::new(),
            cdc_log: Vec::new(),
            next_cdc_id: 1,
            extremum_cochain: BTreeMap::new(),
            quantile_cochain: BTreeMap::new(),
            extrema_log: Vec::new(),
            next_extrema_id: 1,
            quantile_log: Vec::new(),
            next_quantile_id: 1,
        }
    }

    fn fence(&self, table: &str, row: SqlRow) -> Result<(), EvaluatorError> {
        match self.fences.get(table) {
            Some(f) => f.admit(&row).map_err(EvaluatorError::Integrity),
            None => Ok(()),
        }
    }

    // ------------------------------------------------------------------
    // 0NF -> 1NF
    // ------------------------------------------------------------------

    /// `normalize_0nf_to_1nf(raw_records)`: split comma-separated course lists
    /// into atomic 1NF rows, in student key order.
    pub fn normalize_0nf_to_1nf(
        &mut self,
        raw_records: &[(i64, &str, &str)],
    ) -> Result<Vec<FlatEnrollment>, EvaluatorError> {
        self.records_0nf.clear();
        self.enrollments_1nf.clear();
        for &(sid, name, csv) in raw_records {
            if self.records_0nf.contains_key(&sid) {
                return Err(EvaluatorError::Integrity(
                    "UNIQUE constraint failed: student_records_0nf.student_id".into(),
                ));
            }
            self.records_0nf.insert(sid, (name.to_string(), csv.to_string()));
        }
        let mut flattened = Vec::new();
        let records: Vec<(i64, String, String)> =
            self.records_0nf.iter().map(|(k, (n, c))| (*k, n.clone(), c.clone())).collect();
        for (sid, name, csv) in records {
            for course in csv.split(',').map(py_strip).filter(|c| !c.is_empty()) {
                if self.enrollments_1nf.iter().any(|e| e.student_id == sid && e.course_code == course) {
                    return Err(EvaluatorError::Integrity(
                        "UNIQUE constraint failed: student_enrollments_1nf.student_id, student_enrollments_1nf.course_code"
                            .into(),
                    ));
                }
                self.enrollments_1nf.push(Enrollment1nf {
                    student_id: sid,
                    student_name: name.clone(),
                    course_code: course.to_string(),
                    course_title: format!("Title of {course}"),
                    instructor_id: 101,
                    instructor_office: "Hall 302".to_string(),
                });
                flattened.push(FlatEnrollment {
                    student_id: sid,
                    student_name: name.clone(),
                    course_code: course.to_string(),
                });
            }
        }
        Ok(flattened)
    }

    /// Rows of `student_enrollments_1nf`, in insertion order.
    pub fn enrollments_1nf(&self) -> &[Enrollment1nf] {
        &self.enrollments_1nf
    }

    // ------------------------------------------------------------------
    // 5NF project-join witness
    // ------------------------------------------------------------------

    /// `evaluate_5nf_project_join_integrity(fill2_tuples)`.
    ///
    /// Compares one body with the join of its three binary projections. An
    /// empty spurious set with equal counts means this body obeys the ternary
    /// join dependency; that is an instance witness, not a schema-level 5NF
    /// decision, so `schema_in_5nf` is `None`.
    pub fn evaluate_5nf_project_join_integrity(
        &mut self,
        fill2_tuples: &[(&str, &str, &str)],
    ) -> Result<ProjectJoinWitness, EvaluatorError> {
        self.fill2.clear();
        for &(c, co, p) in fill2_tuples {
            if !self.fill2.insert((c.to_string(), co.to_string(), p.to_string())) {
                return Err(EvaluatorError::Integrity(
                    "UNIQUE constraint failed: consulting_fill2.consultant_id, consulting_fill2.company_id, consulting_fill2.product_id"
                        .into(),
                ));
            }
        }
        let shell = self.consulting_shell2();
        let spurious: Vec<ConsultingTuple> = shell.difference(&self.fill2).cloned().collect();
        let obeys = spurious.is_empty() && shell.len() == self.fill2.len();
        Ok(ProjectJoinWitness {
            fill2_count: self.fill2.len(),
            shell2_count: shell.len(),
            spurious_tuples_count: spurious.len(),
            spurious_tuples: spurious,
            instance_obeys_declared_ternary_join: obeys,
            schema_in_5nf: None,
            is_5nf_compliant: obeys,
        })
    }

    /// The `consulting_shell2` view: the join of the three binary projections.
    pub fn consulting_shell2(&self) -> BTreeSet<ConsultingTuple> {
        let cc: BTreeSet<(&str, &str)> = self.fill2.iter().map(|(c, co, _)| (c.as_str(), co.as_str())).collect();
        let cp: BTreeSet<(&str, &str)> = self.fill2.iter().map(|(_, co, p)| (co.as_str(), p.as_str())).collect();
        let prod: BTreeSet<(&str, &str)> = self.fill2.iter().map(|(c, _, p)| (c.as_str(), p.as_str())).collect();
        let mut out = BTreeSet::new();
        for &(c, co) in &cc {
            for &(co2, p) in &cp {
                if co == co2 && prod.contains(&(c, p)) {
                    out.insert((c.to_string(), co.to_string(), p.to_string()));
                }
            }
        }
        out
    }

    // ------------------------------------------------------------------
    // BQNF cochains
    // ------------------------------------------------------------------

    fn cochain_add(&mut self, region: &str, amount: f64) {
        let entries = self.extremum_cochain.entry(region.to_string()).or_default();
        match entries.iter_mut().find(|(a, _)| *a == amount) {
            Some(slot) => slot.1 += 1,
            None => {
                let at = entries.iter().position(|(a, _)| *a > amount).unwrap_or(entries.len());
                entries.insert(at, (amount, 1));
            }
        }
    }

    fn cochain_remove(&mut self, region: &str, amount: f64) {
        if let Some(entries) = self.extremum_cochain.get_mut(region) {
            if let Some(at) = entries.iter().position(|(a, _)| *a == amount) {
                if entries[at].1 <= 1 {
                    entries.remove(at);
                } else {
                    entries[at].1 -= 1;
                }
            }
            if entries.is_empty() {
                self.extremum_cochain.remove(region);
            }
        }
    }

    fn quantile_cochain_add(&mut self, region: &str, amount: f64, bucket_width: f64) -> Result<(), EvaluatorError> {
        let bucket_id = bucket_of(amount, bucket_width)?;
        let lower = bucket_id as f64 * bucket_width;
        let upper = (bucket_id as f64 + 1.0) * bucket_width;
        let key = (region.to_string(), bucket_id);
        match self.quantile_cochain.get_mut(&key) {
            Some(b) => b.count += 1,
            None => {
                if lower.is_nan() || upper.is_nan() {
                    return Err(EvaluatorError::Integrity(NULL_FACT.into()));
                }
                self.quantile_cochain.insert(key, QuantileBucket { lower_bound: lower, upper_bound: upper, count: 1 });
            }
        }
        Ok(())
    }

    fn quantile_cochain_remove(&mut self, region: &str, amount: f64, bucket_width: f64) -> Result<(), EvaluatorError> {
        let key = (region.to_string(), bucket_of(amount, bucket_width)?);
        if let Some(b) = self.quantile_cochain.get_mut(&key) {
            if b.count <= 1 {
                self.quantile_cochain.remove(&key);
            } else {
                b.count -= 1;
            }
        }
        Ok(())
    }

    /// `estimate_quantile(region, q)`: piecewise-linear read of the sketch.
    pub fn estimate_quantile(&self, region: &str, q: f64) -> Option<f64> {
        let buckets: Vec<&QuantileBucket> = self
            .quantile_cochain
            .iter()
            .filter(|((r, _), b)| r == region && b.count > 0)
            .map(|(_, b)| b)
            .collect();
        if buckets.is_empty() {
            return None;
        }
        let total: i64 = buckets.iter().map(|b| b.count).sum();
        if total == 0 {
            return None;
        }
        let target_rank = q * total as f64;
        let mut cum: i64 = 0;
        for b in &buckets {
            let cnt = b.count;
            if (cum + cnt) as f64 >= target_rank {
                let frac = if cnt > 0 { (target_rank - cum as f64) / cnt as f64 } else { 0.0 };
                return Some(b.lower_bound + frac * (b.upper_bound - b.lower_bound));
            }
            cum += cnt;
        }
        buckets.last().map(|b| b.upper_bound)
    }

    fn region_amounts(&self, region: &str) -> Vec<f64> {
        self.base_sales.values().filter(|(r, _)| r == region).map(|(_, a)| *a).collect()
    }

    /// `compute_true_median(region)` from `base_sales`.
    pub fn compute_true_median(&self, region: &str) -> Option<f64> {
        let mut amounts = self.region_amounts(region);
        if amounts.is_empty() {
            return None;
        }
        amounts.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        let n = amounts.len();
        if n % 2 == 1 {
            Some(amounts[n / 2])
        } else {
            Some((amounts[n / 2 - 1] + amounts[n / 2]) / 2.0)
        }
    }

    /// `apply_sales_cdc(...)`: log one CDC event, apply it to `base_sales`, and
    /// optionally maintain the extremum and quantile cochains (bucket width 10).
    #[allow(clippy::too_many_arguments)]
    pub fn apply_sales_cdc(
        &mut self,
        op_type: &str,
        sale_id: i64,
        old_region: Option<&str>,
        new_region: Option<&str>,
        old_amount: Option<f64>,
        new_amount: Option<f64>,
        maintain_cochain: bool,
    ) -> Result<(), EvaluatorError> {
        let mut old_region = old_region.map(str::to_string);
        let new_region = new_region.map(str::to_string);
        let mut old_amount = old_amount;
        let new_amount_bound = bind_real(new_amount);
        if (op_type == "UPDATE" || op_type == "DELETE") && (old_region.is_none() || old_amount.is_none()) {
            if let Some((r, a)) = self.base_sales.get(&sale_id) {
                if old_region.is_none() {
                    old_region = Some(r.clone());
                }
                if old_amount.is_none() {
                    old_amount = Some(*a);
                }
            }
        }
        match op_type {
            "INSERT" => {
                let row: SqlRow = [
                    ("sale_id".to_string(), SqlValue::Integer(sale_id)),
                    ("region".to_string(), text(&new_region)),
                    ("amount".to_string(), real(new_amount)),
                ]
                .into_iter()
                .collect();
                self.fence("base_sales", row)?;
                if self.base_sales.contains_key(&sale_id) {
                    return Err(EvaluatorError::Integrity("UNIQUE constraint failed: base_sales.sale_id".into()));
                }
                let (r, a) = (new_region.clone().unwrap_or_default(), new_amount_bound.unwrap_or_default());
                self.base_sales.insert(sale_id, (r.clone(), a));
                if maintain_cochain {
                    self.cochain_add(&r, a);
                    self.quantile_cochain_add(&r, a, 10.0)?;
                }
            }
            "DELETE" => {
                self.base_sales.remove(&sale_id);
                if maintain_cochain {
                    if let (Some(r), Some(a)) = (&old_region, old_amount) {
                        if !a.is_nan() {
                            self.cochain_remove(r, a);
                        }
                        self.quantile_cochain_remove(r, a, 10.0)?;
                    }
                }
            }
            "UPDATE" => {
                if self.base_sales.contains_key(&sale_id) {
                    let row: SqlRow = [
                        ("sale_id".to_string(), SqlValue::Integer(sale_id)),
                        ("region".to_string(), text(&new_region)),
                        ("amount".to_string(), real(new_amount)),
                    ]
                    .into_iter()
                    .collect();
                    self.fence("base_sales", row)?;
                    let (r, a) = (new_region.clone().unwrap_or_default(), new_amount_bound.unwrap_or_default());
                    self.base_sales.insert(sale_id, (r, a));
                }
                if maintain_cochain {
                    if let (Some(r), Some(a)) = (&old_region, old_amount) {
                        if !a.is_nan() {
                            self.cochain_remove(r, a);
                        }
                        self.quantile_cochain_remove(r, a, 10.0)?;
                    }
                    if let (Some(r), Some(a)) = (&new_region, new_amount) {
                        if a.is_nan() {
                            return Err(EvaluatorError::Integrity(NULL_FACT.into()));
                        }
                        self.cochain_add(r, a);
                        self.quantile_cochain_add(r, a, 10.0)?;
                    }
                }
            }
            _ => {}
        }
        let log = CdcLogRow {
            cdc_id: self.next_cdc_id,
            op_type: op_type.to_string(),
            sale_id,
            old_region: old_region.clone(),
            new_region: new_region.clone(),
            old_amount: bind_real(old_amount),
            new_amount: new_amount_bound,
            processed: false,
        };
        let row: SqlRow = [
            ("op_type".to_string(), SqlValue::Text(log.op_type.clone())),
            ("sale_id".to_string(), SqlValue::Integer(sale_id)),
            ("old_region".to_string(), text(&log.old_region)),
            ("new_region".to_string(), text(&log.new_region)),
            ("old_amount".to_string(), real(log.old_amount)),
            ("new_amount".to_string(), real(log.new_amount)),
            ("processed".to_string(), SqlValue::Integer(0)),
        ]
        .into_iter()
        .collect();
        self.fence("sales_cdc_log", row)?;
        if !["INSERT", "UPDATE", "DELETE"].contains(&op_type) {
            return Err(EvaluatorError::Integrity(
                "CHECK constraint failed: op_type IN ('INSERT', 'UPDATE', 'DELETE')".into(),
            ));
        }
        self.cdc_log.push(log);
        self.next_cdc_id += 1;
        Ok(())
    }

    fn log_extrema(&mut self, mut row: ExtremaRepairLogRow) {
        row.repair_id = self.next_extrema_id;
        self.next_extrema_id += 1;
        row.affected_amount = bind_real(row.affected_amount);
        row.old_min = bind_real(row.old_min);
        row.new_min = bind_real(row.new_min);
        row.old_max = bind_real(row.old_max);
        row.new_max = bind_real(row.new_max);
        self.extrema_log.push(row);
    }

    fn log_quantile(&mut self, mut row: QuantileRepairLogRow) {
        row.repair_id = self.next_quantile_id;
        self.next_quantile_id += 1;
        row.estimated_median = bind_real(row.estimated_median);
        row.true_median = bind_real(row.true_median);
        row.error_delta = bind_real(row.error_delta);
        row.tolerance = bind_real(row.tolerance);
        self.quantile_log.push(row);
    }

    fn cached_views(
        &self,
    ) -> (
        BTreeMap<String, (f64, i64)>,
        BTreeMap<String, (Option<f64>, Option<f64>)>,
        BTreeMap<String, Option<f64>>,
    ) {
        let mut state = BTreeMap::new();
        let mut extrema = BTreeMap::new();
        let mut medians = BTreeMap::new();
        for (_, region, row) in &self.cache {
            state.insert(region.clone(), (row.total_sales, row.sale_count));
            extrema.insert(region.clone(), (row.min_amount, row.max_amount));
            medians.insert(region.clone(), row.median_amount);
        }
        (state, extrema, medians)
    }

    fn base_regions(&self) -> Vec<String> {
        let set: BTreeSet<&String> = self.base_sales.values().map(|(r, _)| r).collect();
        set.into_iter().cloned().collect()
    }

    /// `process_bqnf_incremental_repair(use_cochain, track_quantiles, quantile_tolerance)`.
    ///
    /// Additive aggregates move by the exact delta of each event. A deletion of
    /// a current extremum is destructive: with the cochain it is repaired from
    /// the extremum cochain (`Repair`), otherwise recomputed from `base_sales`
    /// (`Recompute`). Medians come from the quantile sketch when the error is
    /// within `quantile_tolerance`, else they are recomputed (which sets the
    /// batch route to `Recompute` only when `track_quantiles`). The cache is
    /// then audited against a full recomputation.
    pub fn process_bqnf_incremental_repair(
        &mut self,
        use_cochain: bool,
        track_quantiles: bool,
        quantile_tolerance: f64,
    ) -> Result<BqnfRepairReport, EvaluatorError> {
        let unprocessed: Vec<CdcLogRow> = self.cdc_log.iter().filter(|r| !r.processed).cloned().collect();
        if unprocessed.is_empty() {
            return Ok(self.idle_audit());
        }

        let mut current: Vec<(String, CacheRow)> = {
            let mut rows = self.cache.clone();
            rows.sort_by_key(|(rowid, _, _)| *rowid);
            rows.into_iter().map(|(_, r, c)| (r, c)).collect()
        };
        let mut deltas: BTreeMap<String, RegionDelta> = BTreeMap::new();
        let mut extrema_repairs = 0i64;
        let mut fallback_recomputations = 0i64;
        let mut quantile_repairs = 0i64;
        let mut quantile_fallbacks = 0i64;
        let mut batch_terminal = "Repair".to_string();

        for row in &unprocessed {
            let op = row.op_type.as_str();
            if !["INSERT", "UPDATE", "DELETE"].contains(&op) {
                let state = current.iter().map(|(k, v)| (k.clone(), (v.total_sales, v.sale_count))).collect();
                let extrema = current.iter().map(|(k, v)| (k.clone(), (v.min_amount, v.max_amount))).collect();
                let medians = current.iter().map(|(k, v)| (k.clone(), v.median_amount)).collect();
                return Ok(BqnfRepairReport {
                    terminal: "Unsupported".into(),
                    events_processed: 0,
                    deltas_applied: None,
                    verified_consistent: false,
                    error: Some(format!(
                        "Unsupported CDC operator '{op}' cannot be incrementally maintained without recomputation"
                    )),
                    cached_state: state,
                    cached_extrema: extrema,
                    cached_medians: medians,
                    extrema_repairs: 0,
                    fallback_recomputations: 1,
                    quantile_repairs: 0,
                    quantile_fallback_recomputations: 0,
                });
            }
            let (old_reg, new_reg, old_amt, new_amt) =
                (row.old_region.clone(), row.new_region.clone(), row.old_amount, row.new_amount);
            let mut bump = |reg: &str, amount: f64, count: i64| {
                let d = deltas.entry(reg.to_string()).or_insert(RegionDelta { amount: 0.0, count: 0 });
                d.amount += amount;
                d.count += count;
            };
            let show = |r: &Option<String>| r.clone().unwrap_or_else(|| "None".into());
            let showf = |a: Option<f64>| a.map(|x| py_str(&PyValue::Float(x))).unwrap_or_else(|| "None".into());
            match op {
                "INSERT" => {
                    let (Some(r), Some(a)) = (&new_reg, new_amt) else {
                        return Err(EvaluatorError::Value(format!(
                            "INSERT event missing required new image: region={}, amount={}",
                            show(&new_reg),
                            showf(new_amt)
                        )));
                    };
                    bump(r, a, 1);
                }
                "DELETE" => {
                    let (Some(r), Some(a)) = (&old_reg, old_amt) else {
                        return Err(EvaluatorError::Value(format!(
                            "DELETE event missing required old image: region={}, amount={}",
                            show(&old_reg),
                            showf(old_amt)
                        )));
                    };
                    bump(r, -a, -1);
                }
                _ => {
                    let (Some(or), Some(nr), Some(oa), Some(na)) = (&old_reg, &new_reg, old_amt, new_amt) else {
                        return Err(EvaluatorError::Value(format!(
                            "UPDATE event missing required images: old=({}, {}), new=({}, {})",
                            show(&old_reg),
                            showf(old_amt),
                            show(&new_reg),
                            showf(new_amt)
                        )));
                    };
                    if or == nr {
                        bump(nr, na - oa, 0);
                    } else {
                        bump(or, -oa, -1);
                        bump(nr, na, 1);
                    }
                }
            }

            let removal = |me: &mut Self,
                           current: &mut Vec<(String, CacheRow)>,
                           reg: &str,
                           amt: f64,
                           extrema_repairs: &mut i64,
                           fallbacks: &mut i64,
                           batch_terminal: &mut String| {
                let Some(at) = current.iter().position(|(r, _)| r == reg) else {
                    return;
                };
                let state = &mut current[at].1;
                let (old_min, old_max) = (state.min_amount, state.max_amount);
                state.total_sales -= amt;
                state.sale_count -= 1;
                if state.sale_count <= 0 {
                    current.remove(at);
                    me.log_extrema(ExtremaRepairLogRow {
                        repair_id: 0,
                        region: reg.to_string(),
                        op_type: "DELETE".into(),
                        affected_amount: Some(amt),
                        is_destructive: true,
                        cochain_available: use_cochain,
                        terminal_route: "Repair".into(),
                        old_min,
                        new_min: None,
                        old_max,
                        new_max: None,
                        recomputation_fallback_executed: false,
                    });
                    return;
                }
                let destructive = old_min.is_some_and(|m| amt == m) || old_max.is_some_and(|m| amt == m);
                if !destructive {
                    *extrema_repairs += 1;
                    me.log_extrema(ExtremaRepairLogRow {
                        repair_id: 0,
                        region: reg.to_string(),
                        op_type: "DELETE".into(),
                        affected_amount: Some(amt),
                        is_destructive: false,
                        cochain_available: use_cochain,
                        terminal_route: "Repair".into(),
                        old_min,
                        new_min: old_min,
                        old_max,
                        new_max: old_max,
                        recomputation_fallback_executed: false,
                    });
                    return;
                }
                let mut repaired = false;
                if use_cochain {
                    let entries = me.extremum_cochain.get(reg);
                    let lo = entries.and_then(|e| e.first()).map(|(a, _)| *a);
                    let hi = entries.and_then(|e| e.last()).map(|(a, _)| *a);
                    if let (Some(new_min), Some(new_max)) = (lo, hi) {
                        state.min_amount = Some(new_min);
                        state.max_amount = Some(new_max);
                        *extrema_repairs += 1;
                        repaired = true;
                        me.log_extrema(ExtremaRepairLogRow {
                            repair_id: 0,
                            region: reg.to_string(),
                            op_type: "DELETE".into(),
                            affected_amount: Some(amt),
                            is_destructive: true,
                            cochain_available: true,
                            terminal_route: "Repair".into(),
                            old_min,
                            new_min: Some(new_min),
                            old_max,
                            new_max: Some(new_max),
                            recomputation_fallback_executed: false,
                        });
                    }
                }
                if !repaired {
                    let amounts = me.region_amounts(reg);
                    let (new_min, new_max) = (sql_min(&amounts), sql_max(&amounts));
                    state.min_amount = new_min;
                    state.max_amount = new_max;
                    *fallbacks += 1;
                    *batch_terminal = "Recompute".into();
                    me.log_extrema(ExtremaRepairLogRow {
                        repair_id: 0,
                        region: reg.to_string(),
                        op_type: "DELETE".into(),
                        affected_amount: Some(amt),
                        is_destructive: true,
                        cochain_available: false,
                        terminal_route: "Recompute".into(),
                        old_min,
                        new_min,
                        old_max,
                        new_max,
                        recomputation_fallback_executed: true,
                    });
                }
            };

            let addition = |me: &mut Self,
                            current: &mut Vec<(String, CacheRow)>,
                            reg: &str,
                            amt: f64,
                            label: &str,
                            extrema_repairs: &mut i64| {
                match current.iter().position(|(r, _)| r == reg) {
                    None => {
                        current.push((
                            reg.to_string(),
                            CacheRow {
                                total_sales: amt,
                                sale_count: 1,
                                min_amount: Some(amt),
                                max_amount: Some(amt),
                                median_amount: Some(amt),
                            },
                        ));
                        me.log_extrema(ExtremaRepairLogRow {
                            repair_id: 0,
                            region: reg.to_string(),
                            op_type: label.to_string(),
                            affected_amount: Some(amt),
                            is_destructive: false,
                            cochain_available: use_cochain,
                            terminal_route: "Repair".into(),
                            old_min: None,
                            new_min: Some(amt),
                            old_max: None,
                            new_max: Some(amt),
                            recomputation_fallback_executed: false,
                        });
                    }
                    Some(at) => {
                        let state = &mut current[at].1;
                        let (old_min, old_max) = (state.min_amount, state.max_amount);
                        state.total_sales += amt;
                        state.sale_count += 1;
                        // Python min(a, b) / max(a, b) keep the first argument on ties.
                        let new_min = match old_min {
                            Some(m) if !(amt < m) => m,
                            _ => amt,
                        };
                        let new_max = match old_max {
                            Some(m) if !(amt > m) => m,
                            _ => amt,
                        };
                        state.min_amount = Some(new_min);
                        state.max_amount = Some(new_max);
                        *extrema_repairs += 1;
                        me.log_extrema(ExtremaRepairLogRow {
                            repair_id: 0,
                            region: reg.to_string(),
                            op_type: label.to_string(),
                            affected_amount: Some(amt),
                            is_destructive: false,
                            cochain_available: use_cochain,
                            terminal_route: "Repair".into(),
                            old_min,
                            new_min: Some(new_min),
                            old_max,
                            new_max: Some(new_max),
                            recomputation_fallback_executed: false,
                        });
                    }
                }
            };

            let present = |r: &Option<String>| r.as_ref().filter(|s| !s.is_empty()).cloned();
            match op {
                "INSERT" => {
                    if let (Some(r), Some(a)) = (present(&new_reg), new_amt) {
                        addition(self, &mut current, &r, a, "INSERT", &mut extrema_repairs);
                    }
                }
                "DELETE" => {
                    if let (Some(r), Some(a)) = (present(&old_reg), old_amt) {
                        removal(self, &mut current, &r, a, &mut extrema_repairs, &mut fallback_recomputations, &mut batch_terminal);
                    }
                }
                _ => {
                    if let (Some(r), Some(a)) = (present(&old_reg), old_amt) {
                        removal(self, &mut current, &r, a, &mut extrema_repairs, &mut fallback_recomputations, &mut batch_terminal);
                    }
                    if let (Some(r), Some(a)) = (present(&new_reg), new_amt) {
                        addition(self, &mut current, &r, a, "UPDATE", &mut extrema_repairs);
                    }
                }
            }
        }

        // Quantile sketch read per active region.
        let tol = Some(quantile_tolerance);
        for at in 0..current.len() {
            let reg = current[at].0.clone();
            let true_med = self.compute_true_median(&reg);
            let est_med = if use_cochain { self.estimate_quantile(&reg, 0.5) } else { None };
            match (est_med, true_med) {
                (Some(est), Some(tru)) => {
                    let err = (est - tru).abs();
                    if err <= quantile_tolerance {
                        current[at].1.median_amount = Some(est);
                        quantile_repairs += 1;
                        self.log_quantile(QuantileRepairLogRow {
                            repair_id: 0,
                            region: reg,
                            op_type: "BATCH".into(),
                            affected_amount: None,
                            estimated_median: Some(est),
                            true_median: Some(tru),
                            error_delta: Some(err),
                            tolerance: tol,
                            within_tolerance: true,
                            terminal_route: "Repair".into(),
                            recomputation_fallback_executed: false,
                        });
                    } else {
                        current[at].1.median_amount = Some(tru);
                        quantile_fallbacks += 1;
                        if track_quantiles {
                            batch_terminal = "Recompute".into();
                        }
                        self.log_quantile(QuantileRepairLogRow {
                            repair_id: 0,
                            region: reg,
                            op_type: "BATCH".into(),
                            affected_amount: None,
                            estimated_median: Some(est),
                            true_median: Some(tru),
                            error_delta: Some(err),
                            tolerance: tol,
                            within_tolerance: false,
                            terminal_route: "Recompute".into(),
                            recomputation_fallback_executed: true,
                        });
                    }
                }
                _ => {
                    current[at].1.median_amount = true_med;
                    if true_med.is_some() {
                        quantile_fallbacks += 1;
                        if track_quantiles {
                            batch_terminal = "Recompute".into();
                        }
                        self.log_quantile(QuantileRepairLogRow {
                            repair_id: 0,
                            region: reg,
                            op_type: "BATCH".into(),
                            affected_amount: None,
                            estimated_median: None,
                            true_median: true_med,
                            error_delta: None,
                            tolerance: tol,
                            within_tolerance: false,
                            terminal_route: "Recompute".into(),
                            recomputation_fallback_executed: true,
                        });
                    }
                }
            }
        }

        // Persist: drop regions no longer cached, then upsert in cache order.
        self.cache.retain(|(_, r, _)| current.iter().any(|(c, _)| c == r));
        for (reg, st) in &current {
            if st.total_sales.is_nan() {
                return Err(EvaluatorError::Integrity(NULL_FACT.into()));
            }
            let stored = CacheRow {
                total_sales: st.total_sales,
                sale_count: st.sale_count,
                min_amount: bind_real(st.min_amount),
                max_amount: bind_real(st.max_amount),
                median_amount: bind_real(st.median_amount),
            };
            match self.cache.iter_mut().find(|(_, r, _)| r == reg) {
                Some(slot) => slot.2 = stored,
                None => {
                    let rowid = self.cache.iter().map(|(id, _, _)| *id).max().unwrap_or(0) + 1;
                    self.cache.push((rowid, reg.clone(), stored));
                }
            }
        }
        for r in self.cdc_log.iter_mut() {
            r.processed = true;
        }

        // Audit against a full recomputation from base_sales.
        let mut consistent = true;
        let regions = self.base_regions();
        let cached_regions: BTreeSet<&String> = self.cache.iter().map(|(_, r, _)| r).collect();
        if regions.len() != cached_regions.len() || regions.iter().any(|r| !cached_regions.contains(r)) {
            consistent = false;
        } else {
            for (_, reg, row) in &self.cache {
                let amounts = self.region_amounts(reg);
                let same = sqlite_sum(&amounts) == Some(row.total_sales)
                    && amounts.len() as i64 == row.sale_count
                    && sql_min(&amounts) == row.min_amount
                    && sql_max(&amounts) == row.max_amount;
                if !same {
                    consistent = false;
                }
            }
        }
        let (state, extrema, medians) = self.cached_views();
        Ok(BqnfRepairReport {
            terminal: batch_terminal,
            events_processed: unprocessed.len(),
            deltas_applied: Some(deltas),
            verified_consistent: consistent,
            error: None,
            cached_state: state,
            cached_extrema: extrema,
            cached_medians: medians,
            extrema_repairs,
            fallback_recomputations,
            quantile_repairs,
            quantile_fallback_recomputations: quantile_fallbacks,
        })
    }

    /// The idle branch: audit the cache against `base_sales` with no events.
    fn idle_audit(&self) -> BqnfRepairReport {
        let mut base_totals = BTreeMap::new();
        let mut base_extrema = BTreeMap::new();
        for reg in self.base_regions() {
            let amounts = self.region_amounts(&reg);
            base_totals.insert(reg.clone(), (sqlite_sum(&amounts).unwrap_or(0.0), amounts.len() as i64));
            base_extrema.insert(reg, (sql_min(&amounts), sql_max(&amounts)));
        }
        let (cached, cached_extrema, cached_medians) = self.cached_views();
        let all: BTreeSet<&String> = cached.keys().chain(base_totals.keys()).collect();
        let consistent =
            cached == base_totals && all.iter().all(|r| cached_extrema.get(*r) == base_extrema.get(*r));
        BqnfRepairReport {
            terminal: if consistent { "Preserve" } else { "Recompute" }.into(),
            events_processed: 0,
            deltas_applied: None,
            verified_consistent: consistent,
            error: None,
            cached_state: cached,
            cached_extrema,
            cached_medians,
            extrema_repairs: 0,
            fallback_recomputations: if consistent { 0 } else { 1 },
            quantile_repairs: 0,
            quantile_fallback_recomputations: 0,
        }
    }

    /// `incremental_cdc_cache_maintenance`: the canonical alias of
    /// [`Self::process_bqnf_incremental_repair`].
    pub fn incremental_cdc_cache_maintenance(
        &mut self,
        use_cochain: bool,
        track_quantiles: bool,
        quantile_tolerance: f64,
    ) -> Result<BqnfRepairReport, EvaluatorError> {
        self.process_bqnf_incremental_repair(use_cochain, track_quantiles, quantile_tolerance)
    }

    /// Rows of `base_sales` by sale key: `(region, amount)`.
    pub fn base_sales(&self) -> &BTreeMap<i64, (String, f64)> {
        &self.base_sales
    }

    /// Rows of `region_sales_cache`, by region.
    pub fn region_sales_cache(&self) -> BTreeMap<String, CacheRow> {
        self.cache.iter().map(|(_, r, c)| (r.clone(), c.clone())).collect()
    }

    /// Rows of `sales_cdc_log`.
    pub fn sales_cdc_log(&self) -> &[CdcLogRow] {
        &self.cdc_log
    }

    /// Rows of `region_extremum_cochain`: `(region, amount, frequency)` by region then amount.
    pub fn region_extremum_cochain(&self) -> Vec<(String, f64, i64)> {
        self.extremum_cochain
            .iter()
            .flat_map(|(r, es)| es.iter().map(move |(a, f)| (r.clone(), *a, *f)))
            .collect()
    }

    /// Rows of `region_quantile_cochain` by `(region, bucket_id)`.
    pub fn region_quantile_cochain(&self) -> &BTreeMap<(String, i64), QuantileBucket> {
        &self.quantile_cochain
    }

    /// Rows of `extrema_repair_log`.
    pub fn extrema_repair_log(&self) -> &[ExtremaRepairLogRow] {
        &self.extrema_log
    }

    /// Rows of `quantile_repair_log`.
    pub fn quantile_repair_log(&self) -> &[QuantileRepairLogRow] {
        &self.quantile_log
    }

    // ------------------------------------------------------------------
    // S(n) state transition forms
    // ------------------------------------------------------------------

    /// `_resolve_contract(contract_id, contract_path)`: the given path when it is
    /// a file, else `<contracts>/<contract_id>.json`.
    pub fn resolve_contract(contract_id: &str, contract_path: Option<&Path>) -> Result<PyDict, EvaluatorError> {
        let target = match contract_path {
            Some(p) if p.is_file() => p.to_path_buf(),
            _ => {
                let p = paths::normal_forms_dir().join(format!("{contract_id}.json"));
                if !p.is_file() {
                    return Err(ContractError::FileNotFound(format!("Cannot resolve contract JSON for {contract_id}")).into());
                }
                p
            }
        };
        match load_json(&target)? {
            PyValue::Dict(d) => Ok(d),
            _ => Err(EvaluatorError::Value(format!(
                "Contract {} does not parse to a dictionary",
                target.display()
            ))),
        }
    }

    /// `evaluate_sn_transition(contract_id, fixture, contract_path)`: run the
    /// form named by the contract and map its local route to the canonical
    /// terminal through the contract's `terminal_route_map`.
    pub fn evaluate_sn_transition(
        &self,
        contract_id: &str,
        fixture: &PyDict,
        contract_path: Option<&Path>,
    ) -> Result<SnTransition, EvaluatorError> {
        let contract = Self::resolve_contract(contract_id, contract_path)?;
        let empty_list = PyValue::List(Vec::new());
        let empty_dict = PyValue::Dict(PyDict::new());
        let routes = contract.get("terminal_routes").unwrap_or(&empty_list).clone();
        let route_map = contract.get("terminal_route_map").unwrap_or(&empty_dict).clone();
        let fallback = PyValue::from(contract_id);
        let cid = contract
            .get("identity")
            .unwrap_or(&empty_dict)
            .attr_get_or("id", &fallback)?
            .clone();
        let is = |names: [&str; 2]| names.iter().any(|n| py_eq(&cid, &PyValue::from(*n)));
        let outcome = if is(["nf.derivation.pdnf", "pdnf"]) {
            self.evaluate_sn_pdnf(fixture)?
        } else if is(["nf.derivation.rpnf", "rpnf"]) {
            self.evaluate_sn_rpnf(fixture)?
        } else if is(["nf.derivation.scnf", "scnf"]) {
            self.evaluate_sn_scnf(fixture)?
        } else if is(["nf.epistemic.state", "state"]) {
            self.evaluate_sn_state(fixture)?
        } else if is(["nf.epistemic.pvnf", "pvnf"]) {
            self.evaluate_sn_pvnf(fixture)?
        } else {
            return Err(EvaluatorError::Value(format!("Unsupported S(n) normal form contract: {}", py_str(&cid))));
        };
        let local = PyValue::from(outcome.local_terminal.as_str());
        if !routes.py_contains(&local)? {
            return Err(EvaluatorError::Value(format!(
                "Evaluator returned route '{}' not declared in terminal_routes: {}",
                outcome.local_terminal,
                py_str(&routes)
            )));
        }
        if !route_map.py_contains(&local)? {
            return Err(EvaluatorError::Value(format!(
                "Local route '{}' not mapped in terminal_route_map: {}",
                outcome.local_terminal,
                py_str(&route_map)
            )));
        }
        let canonical = match &route_map {
            PyValue::Dict(d) => d.get_or_none(&outcome.local_terminal).clone(),
            other => {
                return Err(ContractError::Type(format!(
                    "{} indices must be integers or slices, not str",
                    other.type_name()
                ))
                .into())
            }
        };
        let admitted = py_eq(&canonical, &PyValue::from("Preserve"));
        Ok(SnTransition { outcome, contract_id: cid, canonical_terminal: canonical, terminal_route_map: route_map, admitted })
    }

    /// `evaluate_sn_pdnf(fixture)`: witnessed irreflexive difference.
    pub fn evaluate_sn_pdnf(&self, fixture: &PyDict) -> Result<SnOutcome, EvaluatorError> {
        let carrier = fixture.get_or_none("carrier");
        if carrier.is_none() || py_len(carrier)? < 2 {
            return Ok(SnOutcome::new(
                "RequireCarrierDeclaration",
                "Carrier must be declared with at least two distinct elements.",
            ));
        }
        if !get_or(fixture, "irreflexivity_declared", &PyValue::Bool(false)).truthy() {
            return Ok(SnOutcome::new(
                "RequireIrreflexivityDeclaration",
                "Irreflexivity law must be declared before asserting differences.",
            ));
        }
        let empty_list = PyValue::List(Vec::new());
        let empty_dict = PyValue::Dict(PyDict::new());
        let asserted = get_or(fixture, "asserted_relation", &empty_list);
        let witness_map = get_or(fixture, "witness_map", &empty_dict);
        let pairs = asserted.py_iter()?;
        for pair in &pairs {
            let (x, y) = (py_index(pair, 0)?, py_index(pair, 1)?);
            if py_eq(&x, &y) {
                return Ok(SnOutcome::new(
                    "RejectSelfDifference",
                    format!("Term '{}' asserted different from itself; violates irreflexivity.", py_str(&x)),
                )
                .with("offending_pair", PyValue::List(vec![x.clone(), y.clone()])));
            }
        }
        for pair in &pairs {
            let (x, y) = (py_index(pair, 0)?, py_index(pair, 1)?);
            let count = witness_count(witness_map, &x, &y)?;
            let unwitnessed = match &count {
                None | Some(PyValue::None) => true,
                Some(c) => py_le_zero(c)?,
            };
            if unwitnessed {
                return Ok(SnOutcome::new(
                    "RejectUnwitnessedAssertion",
                    format!("Asserted difference ({}, {}) has no positive witness count.", py_str(&x), py_str(&y)),
                )
                .with("offending_pair", PyValue::List(vec![x, y])));
            }
        }
        if !get_or(fixture, "scope_declared", &PyValue::Bool(true)).truthy() {
            return Ok(SnOutcome::new(
                "Undetermined",
                "Scope of search undeclared; minimality cannot be determined.",
            ));
        }
        Ok(SnOutcome::new(
            "AcceptWitnessedIrreflexive",
            "Asserted differences are witnessed and irreflexive on declared carrier.",
        )
        .with("carrier_size", PyValue::Int(py_len(carrier)? as i128))
        .with("asserted_pairs_count", PyValue::Int(py_len(asserted)? as i128)))
    }

    /// `evaluate_sn_rpnf(fixture)`: regime certified by a fold over admitted history.
    pub fn evaluate_sn_rpnf(&self, fixture: &PyDict) -> Result<SnOutcome, EvaluatorError> {
        if !get_or(fixture, "history_declared", &PyValue::Bool(true)).truthy()
            || fixture.get_or_none("history").is_none()
        {
            return Ok(SnOutcome::new(
                "RequireHistoryDeclaration",
                "History declaration missing or external state dependence detected.",
            ));
        }
        let history = fixture.get_or_none("history");
        let quiescent = get_or(fixture, "genesis_quiescent", &PyValue::Bool(true));
        if py_len(history)? == 0 && !quiescent.truthy() {
            return Ok(SnOutcome::new(
                "Recompute",
                "Non-quiescent genesis produced nonempty regime without history; must recompute.",
            ));
        }
        if fixture.get_or_none("presentation_only").truthy()
            || fixture.get_or_none("presentation_without_admission").truthy()
        {
            return Ok(SnOutcome::new(
                "RejectPresentationAsChange",
                "Datum presented without an admission event cannot alter state.",
            ));
        }
        let target = fixture.get_or_none("target_regime").clone();
        let recomputed = fixture.get("recomputed_regime").cloned().unwrap_or_else(|| target.clone());
        let certified = get_or(fixture, "certified_fold", &PyValue::Bool(true));
        if !certified.truthy() || !py_eq(&target, &recomputed) {
            return Ok(SnOutcome::new("RejectUncertifiedRegime", "Regime assertion uncertified by historical fold.")
                .with("target_regime", target)
                .with("recomputed_regime", recomputed));
        }
        Ok(SnOutcome::new(
            "AcceptCertifiedRegime",
            "Regime certified by deterministic fold along admitted history.",
        )
        .with("history_length", PyValue::Int(py_len(history)? as i128))
        .with("certified_regime", target))
    }

    /// `evaluate_sn_scnf(fixture)`: unique minimizer under a declared measure.
    pub fn evaluate_sn_scnf(&self, fixture: &PyDict) -> Result<SnOutcome, EvaluatorError> {
        if !get_or(fixture, "measure_declared", &PyValue::Bool(true)).truthy()
            || !fixture.get_or_none("measure_name").truthy()
        {
            return Ok(SnOutcome::new(
                "RejectUnmeasuredMinimum",
                "Cheapest separation asserted without declaring order or cost measure.",
            ));
        }
        if fixture.get_or_none("isomorphism_undeclared").truthy()
            || fixture.get_or_none("grammar_restatement_ambiguous").truthy()
        {
            return Ok(SnOutcome::new(
                "RequireMeasureDeclaration",
                "Measure declaration ambiguous under grammar restatement; isomorphism undeclared.",
            ));
        }
        let k = fixture.get_or_none("contraction_ratio");
        let escalate = fixture.get_or_none("obstruction_present").truthy() || (!k.is_none() && py_float(k)? >= 1.0);
        if escalate {
            return Ok(SnOutcome::new(
                "Escalate",
                format!("Contraction ratio k={} >= 1 or structural obstruction detected; escalated.", py_str(k)),
            ));
        }
        let tie = fixture.get_or_none("tie_resolved_arbitrarily").truthy()
            || py_gt(get_or(fixture, "tied_candidates_count", &PyValue::Int(0)), &PyValue::Int(1))?;
        if tie {
            return Ok(SnOutcome::new(
                "RecordTie",
                "Multiple minimizers achieve equal minimal cost; tie recorded.",
            ));
        }
        Ok(SnOutcome::new("AcceptUniqueMinimizer", "Unique minimizer certified under declared measure.")
            .with("measure", fixture.get_or_none("measure_name").clone()))
    }

    /// `evaluate_sn_state(fixture)`: complete, fresh, authoritative state claims.
    pub fn evaluate_sn_state(&self, fixture: &PyDict) -> Result<SnOutcome, EvaluatorError> {
        if fixture.get_or_none("malformed").truthy() || !fixture.contains_key("value") {
            return Ok(SnOutcome::new("Refuse", "Malformed epistemic state claim; missing value."));
        }
        let authority = fixture.get_or_none("authority_source");
        if !authority.truthy() || py_eq(authority, &PyValue::from("unknown")) {
            return Ok(SnOutcome::new("AuthorityUnknown", "State claim lacks explicit authority source."));
        }
        if !fixture.get_or_none("version").is_none()
            && (fixture.get_or_none("causal_context").is_none() || fixture.get_or_none("has_causal_gap").truthy())
        {
            return Ok(SnOutcome::new(
                "CausalGap",
                "Version served without causal context; scalar state flattening detected.",
            ));
        }
        let freshness = fixture.get_or_none("freshness");
        let stale = fixture.get_or_none("is_stale").truthy()
            || freshness.as_dict().is_some_and(|f| f.get_or_none("is_stale").truthy());
        if stale {
            return Ok(SnOutcome::new("Stale", "State claim freshness expired; labeled as stale."));
        }
        let conf = fixture.get_or_none("confidence");
        let threshold = get_or(fixture, "confidence_threshold", &PyValue::Float(0.8));
        if !conf.is_none() && py_lt(conf, threshold)? {
            return Ok(SnOutcome::new(
                "ConfidenceBelowThreshold",
                format!("State confidence {} below threshold {}.", py_str(conf), py_str(threshold)),
            ));
        }
        Ok(SnOutcome::new(
            "Accept",
            "Epistemic state carries complete value, version, causal context, freshness, and authority.",
        )
        .with("authority_source", authority.clone()))
    }

    /// `evaluate_sn_pvnf(fixture)`: provenance traced to source facts.
    pub fn evaluate_sn_pvnf(&self, fixture: &PyDict) -> Result<SnOutcome, EvaluatorError> {
        if fixture.get_or_none("refusal_requested").truthy() || !fixture.contains_key("model_version") {
            return Ok(SnOutcome::new("Refuse", "Untyped or uncertified provenance data product."));
        }
        let facts = fixture.get_or_none("source_facts");
        if !facts.truthy() || py_len(facts)? == 0 {
            return Ok(SnOutcome::new(
                "AuthorityHallucinationViolation",
                "Generated answer carries no traceable source facts; authority hallucination.",
            ));
        }
        if fixture.get_or_none("has_lineage_break").truthy() || fixture.get_or_none("lineage_parent_ids").is_none() {
            return Ok(SnOutcome::new("LineageLost", "Lineage chain broken or parent references missing."));
        }
        let steps = fixture.get_or_none("non_replayable_steps");
        if steps.truthy() && py_len(steps)? > 0 {
            let n = py_len(steps)?;
            return Ok(SnOutcome::new(
                "NonReplayableFlagged",
                format!("Non-replayable steps present ({n} steps); flagged for escalation."),
            )
            .with("non_replayable_count", PyValue::Int(n as i128)));
        }
        Ok(SnOutcome::new(
            "ProvenanceTraced",
            "Complete provenance chain traced to source facts with deterministic replayability.",
        )
        .with("facts_count", PyValue::Int(py_len(facts)? as i128)))
    }
}

/// The result of one S(n) form: the local route, a reason, and extra fields
/// in the order the Python dict lists them.
#[derive(Clone, Debug, PartialEq)]
pub struct SnOutcome {
    pub local_terminal: String,
    pub reason: String,
    pub details: PyDict,
}

impl SnOutcome {
    fn new(local: &str, reason: impl Into<String>) -> Self {
        SnOutcome { local_terminal: local.to_string(), reason: reason.into(), details: PyDict::new() }
    }

    fn with(mut self, key: &str, value: PyValue) -> Self {
        self.details.insert(key, value);
        self
    }
}

/// The result of [`NormalFormsEvaluator::evaluate_sn_transition`].
#[derive(Clone, Debug, PartialEq)]
pub struct SnTransition {
    pub outcome: SnOutcome,
    /// `identity.id` of the contract (or the key asked for).
    pub contract_id: PyValue,
    /// The canonical terminal the local route maps to.
    pub canonical_terminal: PyValue,
    /// The contract's `terminal_route_map`.
    pub terminal_route_map: PyValue,
    /// True when the canonical terminal is `Preserve`.
    pub admitted: bool,
}

/// `evaluate_sn_state_transition(contract_id, fixture, contract_path)`.
pub fn evaluate_sn_state_transition(
    contract_id: &str,
    fixture: &PyDict,
    contract_path: Option<&Path>,
) -> Result<SnTransition, EvaluatorError> {
    NormalFormsEvaluator::new().evaluate_sn_transition(contract_id, fixture, contract_path)
}

fn get_or<'a>(d: &'a PyDict, key: &str, default: &'a PyValue) -> &'a PyValue {
    d.get(key).unwrap_or(default)
}

fn type_error(m: String) -> EvaluatorError {
    EvaluatorError::Contract(ContractError::Type(m))
}

/// Python `len(v)`.
fn py_len(v: &PyValue) -> Result<usize, EvaluatorError> {
    match v {
        PyValue::List(l) => Ok(l.len()),
        PyValue::Str(s) => Ok(s.chars().count()),
        PyValue::Dict(d) => Ok(d.len()),
        other => Err(type_error(format!("object of type '{}' has no len()", other.type_name()))),
    }
}

/// Python `v[i]` for a small non-negative index.
fn py_index(v: &PyValue, i: usize) -> Result<PyValue, EvaluatorError> {
    match v {
        PyValue::List(l) => l
            .get(i)
            .cloned()
            .ok_or_else(|| EvaluatorError::Contract(ContractError::Index("list index out of range".into()))),
        PyValue::Str(s) => s
            .chars()
            .nth(i)
            .map(|c| PyValue::Str(c.to_string()))
            .ok_or_else(|| EvaluatorError::Contract(ContractError::Index("string index out of range".into()))),
        PyValue::Dict(_) => Err(EvaluatorError::Contract(ContractError::Key(i.to_string()))),
        other => Err(type_error(format!("'{}' object is not subscriptable", other.type_name()))),
    }
}

/// The witness count lookup over the six key spellings of a pair.
fn witness_count(map: &PyValue, x: &PyValue, y: &PyValue) -> Result<Option<PyValue>, EvaluatorError> {
    let (sx, sy) = (py_str(x), py_str(y));
    let spelled = [format!("{sx},{sy}"), format!("{sy},{sx}"), format!("({sx}, {sy})"), format!("({sy}, {sx})")];
    match map {
        PyValue::Dict(d) => {
            if !x.hashable() {
                return Err(super::pyvalue::unhashable(x).into());
            }
            if !y.hashable() {
                return Err(super::pyvalue::unhashable(y).into());
            }
            // Tuple keys cannot occur in a decoded mapping; only the strings can match.
            Ok(spelled.iter().find_map(|k| d.get(k).cloned()))
        }
        PyValue::List(_) | PyValue::Str(_) => {
            for k in &spelled {
                if map.py_contains(&PyValue::from(k.as_str()))? {
                    return Err(type_error(format!(
                        "{} indices must be integers or slices, not str",
                        map.type_name()
                    )));
                }
            }
            Ok(None)
        }
        other => Err(type_error(format!("argument of type '{}' is not iterable", other.type_name()))),
    }
}

fn as_f64(v: &PyValue) -> Option<f64> {
    match v {
        PyValue::Bool(b) => Some(*b as i64 as f64),
        PyValue::Int(i) => Some(*i as f64),
        PyValue::Float(f) => Some(*f),
        _ => None,
    }
}

/// Python `count <= 0`.
fn py_le_zero(v: &PyValue) -> Result<bool, EvaluatorError> {
    match v {
        PyValue::Bool(b) => Ok(!*b),
        PyValue::Int(i) => Ok(*i <= 0),
        PyValue::Float(f) => Ok(*f <= 0.0),
        other => Err(type_error(format!(
            "'<=' not supported between instances of '{}' and 'int'",
            other.type_name()
        ))),
    }
}

fn cmp_values(a: &PyValue, b: &PyValue, op: &str) -> Result<Option<std::cmp::Ordering>, EvaluatorError> {
    match (a, b) {
        (PyValue::Int(x), PyValue::Int(y)) => Ok(Some(x.cmp(y))),
        (PyValue::Str(x), PyValue::Str(y)) => Ok(Some(x.cmp(y))),
        _ => match (as_f64(a), as_f64(b)) {
            (Some(x), Some(y)) => Ok(x.partial_cmp(&y)),
            _ => Err(type_error(format!(
                "'{op}' not supported between instances of '{}' and '{}'",
                a.type_name(),
                b.type_name()
            ))),
        },
    }
}

/// Python `a < b` for numbers and strings.
fn py_lt(a: &PyValue, b: &PyValue) -> Result<bool, EvaluatorError> {
    Ok(cmp_values(a, b, "<")? == Some(std::cmp::Ordering::Less))
}

/// Python `a > b` for numbers and strings.
fn py_gt(a: &PyValue, b: &PyValue) -> Result<bool, EvaluatorError> {
    Ok(cmp_values(a, b, ">")? == Some(std::cmp::Ordering::Greater))
}

/// Python `float(v)`.
fn py_float(v: &PyValue) -> Result<f64, EvaluatorError> {
    if let Some(f) = as_f64(v) {
        return Ok(f);
    }
    match v {
        PyValue::Str(s) => {
            let t = py_strip(s).replace('_', "");
            t.parse::<f64>()
                .map_err(|_| EvaluatorError::Value(format!("could not convert string to float: {}", super::pyvalue::py_repr(v))))
        }
        other => Err(type_error(format!(
            "float() argument must be a string or a real number, not '{}'",
            other.type_name()
        ))),
    }
}
