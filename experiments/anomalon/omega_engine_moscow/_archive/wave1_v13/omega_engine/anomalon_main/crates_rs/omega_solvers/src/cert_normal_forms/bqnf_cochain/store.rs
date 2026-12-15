//! In-memory tables standing in for the SQLite schema the Python evaluator installs.
//!
//! Replaces the tables of normal_forms_schema.sql (and the null-totality
//! fences of schema_totality.py) that sales_cochain.py, bqnf_extrema.py,
//! bqnf_repair.py and relational_eval.py read and write. The SQL semantics the
//! Python relies on are kept: rowid and AUTOINCREMENT key allocation, scan
//! order, primary-key and CHECK constraints (raised as IntegrityError with the
//! SQLite message), REAL storage (NaN becomes NULL, -0.0 is read back as 0.0),
//! and SQLite's compensated `SUM` over REAL values.
//!
//! Tables are public so callers can inspect or edit rows the way the Python
//! tests run ad hoc SQL; edits made that way bypass the constraint checks.
//!
//! Copied from omega_codex code/rust/checks/normal_forms/src/cochain/store.rs
//! (port of simplex-normal-forms 17a9adf the tables of normal_forms/normal_forms_schema.sql and the fences of normal_forms/schema_totality.py).
//! AuthorityEffect: None.

use super::pyval::PyError;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

/// A REAL value as SQLite stores it: NaN is NULL, -0.0 reads back as 0.0.
pub fn real(x: f64) -> Option<f64> {
    if x.is_nan() {
        None
    } else if x == 0.0 {
        Some(0.0)
    } else {
        Some(x)
    }
}

/// A stored, non-NULL REAL used as part of a key (ordered as SQLite orders REALs).
#[derive(Clone, Copy, Debug)]
pub struct RealKey(f64);

impl RealKey {
    /// None when the value would be stored as NULL.
    pub fn new(x: f64) -> Option<RealKey> {
        real(x).map(RealKey)
    }
    pub fn get(self) -> f64 {
        self.0
    }
}

impl PartialEq for RealKey {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}
impl Eq for RealKey {}
impl PartialOrd for RealKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for RealKey {
    fn cmp(&self, other: &Self) -> Ordering {
        self.0.total_cmp(&other.0)
    }
}

/// SQLite `SUM()` over REAL values: Kahan-Babuska-Neumaier compensation
/// (SQLite 3.43 and later), NULL for no rows.
pub fn sqlite_sum(values: impl IntoIterator<Item = f64>) -> Option<f64> {
    let mut sum = 0.0f64;
    let mut err = 0.0f64;
    let mut count = 0usize;
    for r in values {
        count += 1;
        let s = sum;
        let t = s + r;
        if s.abs() > r.abs() {
            err += (s - t) + r;
        } else {
            err += (r - t) + s;
        }
        sum = t;
    }
    if count == 0 {
        return None;
    }
    if err.is_finite() {
        real(sum + err)
    } else {
        real(sum)
    }
}

fn not_null() -> PyError {
    PyError::integrity("null protected fact")
}

/// One row of `base_sales` (keyed by sale_id).
#[derive(Clone, Debug, PartialEq)]
pub struct SaleRow {
    pub region: String,
    pub amount: f64,
}

/// One row of `region_sales_cache`.
#[derive(Clone, Debug, PartialEq)]
pub struct RegionCacheRow {
    pub rowid: i64,
    pub region: String,
    pub total_sales: f64,
    pub sale_count: i64,
    pub min_amount: Option<f64>,
    pub max_amount: Option<f64>,
    pub median_amount: Option<f64>,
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

/// One row of `region_quantile_cochain`.
#[derive(Clone, Debug, PartialEq)]
pub struct QuantileBucketRow {
    pub rowid: i64,
    pub region: String,
    pub bucket_id: i64,
    pub lower_bound: f64,
    pub upper_bound: f64,
    pub count: i64,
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

/// One row of `student_enrollments_1nf` (keyed by student_id, course_code).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Enrollment1nf {
    pub student_name: String,
    pub course_title: String,
    pub instructor_id: i64,
    pub instructor_office: String,
}

/// The tables of one normal-forms session.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct NormalFormsStore {
    /// `base_sales`, in rowid (sale_id) order.
    pub base_sales: BTreeMap<i64, SaleRow>,
    /// `region_sales_cache`, in rowid order.
    pub region_sales_cache: Vec<RegionCacheRow>,
    /// `sales_cdc_log`, in cdc_id order.
    pub sales_cdc_log: Vec<CdcLogRow>,
    /// `region_extremum_cochain`: (region, amount) -> frequency.
    pub region_extremum_cochain: BTreeMap<(String, RealKey), i64>,
    /// `region_quantile_cochain`, in rowid order.
    pub region_quantile_cochain: Vec<QuantileBucketRow>,
    /// `extrema_repair_log`, in repair_id order.
    pub extrema_repair_log: Vec<ExtremaRepairLogRow>,
    /// `quantile_repair_log`, in repair_id order.
    pub quantile_repair_log: Vec<QuantileRepairLogRow>,
    /// `student_records_0nf`: student_id -> (student_name, course_list_csv).
    pub student_records_0nf: BTreeMap<i64, (String, String)>,
    /// `student_enrollments_1nf`: (student_id, course_code) -> row.
    pub student_enrollments_1nf: BTreeMap<(i64, String), Enrollment1nf>,
    /// `consulting_fill2`: (consultant_id, company_id, product_id).
    pub consulting_fill2: BTreeSet<(String, String, String)>,
    cdc_seq: i64,
    extrema_log_seq: i64,
    quantile_log_seq: i64,
}

fn next_rowid(max: Option<i64>) -> Result<i64, PyError> {
    match max {
        None => Ok(1),
        Some(m) => m.checked_add(1).ok_or_else(|| PyError::integrity("database or disk is full")),
    }
}

impl NormalFormsStore {
    pub fn new() -> Self {
        Self::default()
    }

    // ---- base_sales ----------------------------------------------------

    /// `INSERT INTO base_sales VALUES (?, ?, ?)`.
    pub fn insert_sale(&mut self, sale_id: i64, region: Option<&str>, amount: Option<f64>) -> Result<(), PyError> {
        let region = region.ok_or_else(not_null)?;
        let amount = amount.and_then(real).ok_or_else(not_null)?;
        if self.base_sales.contains_key(&sale_id) {
            return Err(PyError::integrity("UNIQUE constraint failed: base_sales.sale_id"));
        }
        self.base_sales.insert(sale_id, SaleRow { region: region.to_string(), amount });
        Ok(())
    }

    /// `DELETE FROM base_sales WHERE sale_id = ?`.
    pub fn delete_sale(&mut self, sale_id: i64) {
        self.base_sales.remove(&sale_id);
    }

    /// `UPDATE base_sales SET region = ?, amount = ? WHERE sale_id = ?`.
    pub fn update_sale(&mut self, sale_id: i64, region: Option<&str>, amount: Option<f64>) -> Result<(), PyError> {
        if !self.base_sales.contains_key(&sale_id) {
            return Ok(());
        }
        let region = region.ok_or_else(not_null)?;
        let amount = amount.and_then(real).ok_or_else(not_null)?;
        self.base_sales.insert(sale_id, SaleRow { region: region.to_string(), amount });
        Ok(())
    }

    /// `SELECT amount FROM base_sales WHERE region = ?` in scan order.
    pub fn sale_amounts(&self, region: &str) -> Vec<f64> {
        self.base_sales.values().filter(|r| r.region == region).map(|r| r.amount).collect()
    }

    /// Regions of base_sales with their amounts in scan order (`GROUP BY region`).
    pub fn sales_by_region(&self) -> BTreeMap<String, Vec<f64>> {
        let mut out: BTreeMap<String, Vec<f64>> = BTreeMap::new();
        for r in self.base_sales.values() {
            out.entry(r.region.clone()).or_default().push(r.amount);
        }
        out
    }

    // ---- sales_cdc_log -------------------------------------------------

    /// `INSERT INTO sales_cdc_log (...) VALUES (?, ?, ?, ?, ?, ?, 0)` with the
    /// totality fence and the CHECK constraints of the schema.
    pub fn append_cdc(
        &mut self,
        op_type: &str,
        sale_id: i64,
        old_region: Option<&str>,
        new_region: Option<&str>,
        old_amount: Option<f64>,
        new_amount: Option<f64>,
    ) -> Result<i64, PyError> {
        let old_amount = old_amount.and_then(real);
        let new_amount = new_amount.and_then(real);
        let missing = match op_type {
            "INSERT" => new_region.is_none() || new_amount.is_none(),
            "DELETE" => old_region.is_none() || old_amount.is_none(),
            "UPDATE" => {
                old_region.is_none() || old_amount.is_none() || new_region.is_none() || new_amount.is_none()
            }
            _ => false,
        };
        if missing {
            return Err(not_null());
        }
        if !matches!(op_type, "INSERT" | "UPDATE" | "DELETE") {
            return Err(PyError::integrity("CHECK constraint failed: op_type IN ('INSERT', 'UPDATE', 'DELETE')"));
        }
        let max = self.sales_cdc_log.iter().map(|r| r.cdc_id).max().unwrap_or(0).max(self.cdc_seq);
        let cdc_id = next_rowid(Some(max))?;
        self.cdc_seq = cdc_id;
        self.sales_cdc_log.push(CdcLogRow {
            cdc_id,
            op_type: op_type.to_string(),
            sale_id,
            old_region: old_region.map(str::to_string),
            new_region: new_region.map(str::to_string),
            old_amount,
            new_amount,
            processed: false,
        });
        Ok(cdc_id)
    }

    // ---- region_sales_cache -------------------------------------------

    /// `INSERT ... ON CONFLICT(region) DO UPDATE` on region_sales_cache.
    pub fn upsert_cache(
        &mut self,
        region: &str,
        total_sales: f64,
        sale_count: i64,
        min_amount: Option<f64>,
        max_amount: Option<f64>,
        median_amount: Option<f64>,
    ) -> Result<(), PyError> {
        let total_sales = real(total_sales).ok_or_else(not_null)?;
        let (min_amount, max_amount, median_amount) =
            (min_amount.and_then(real), max_amount.and_then(real), median_amount.and_then(real));
        if let Some(row) = self.region_sales_cache.iter_mut().find(|r| r.region == region) {
            row.total_sales = total_sales;
            row.sale_count = sale_count;
            row.min_amount = min_amount;
            row.max_amount = max_amount;
            row.median_amount = median_amount;
            return Ok(());
        }
        let rowid = next_rowid(self.region_sales_cache.iter().map(|r| r.rowid).max())?;
        self.region_sales_cache.push(RegionCacheRow {
            rowid,
            region: region.to_string(),
            total_sales,
            sale_count,
            min_amount,
            max_amount,
            median_amount,
        });
        Ok(())
    }

    // ---- region_quantile_cochain --------------------------------------

    /// `INSERT INTO region_quantile_cochain (...) VALUES (?, ?, ?, ?, ?)`.
    pub fn insert_bucket(&mut self, region: &str, bucket_id: i64, lower: f64, upper: f64, count: i64) -> Result<(), PyError> {
        let lower = real(lower).ok_or_else(not_null)?;
        let upper = real(upper).ok_or_else(not_null)?;
        if self.region_quantile_cochain.iter().any(|b| b.region == region && b.bucket_id == bucket_id) {
            return Err(PyError::integrity(
                "UNIQUE constraint failed: region_quantile_cochain.region, region_quantile_cochain.bucket_id",
            ));
        }
        let rowid = next_rowid(self.region_quantile_cochain.iter().map(|r| r.rowid).max())?;
        self.region_quantile_cochain.push(QuantileBucketRow {
            rowid,
            region: region.to_string(),
            bucket_id,
            lower_bound: lower,
            upper_bound: upper,
            count,
        });
        Ok(())
    }

    /// Buckets of a region, `ORDER BY lower_bound ASC, bucket_id ASC`, optionally only `count > 0`.
    pub fn ordered_buckets(&self, region: &str, positive_only: bool) -> Vec<QuantileBucketRow> {
        let mut rows: Vec<QuantileBucketRow> = self
            .region_quantile_cochain
            .iter()
            .filter(|b| b.region == region && (!positive_only || b.count > 0))
            .cloned()
            .collect();
        rows.sort_by(|a, b| {
            a.lower_bound
                .partial_cmp(&b.lower_bound)
                .unwrap_or(Ordering::Equal)
                .then(a.bucket_id.cmp(&b.bucket_id))
        });
        rows
    }

    // ---- logs ----------------------------------------------------------

    pub(crate) fn push_extrema_log(&mut self, mut row: ExtremaRepairLogRow) -> Result<(), PyError> {
        row.affected_amount = row.affected_amount.and_then(real);
        row.old_min = row.old_min.and_then(real);
        row.new_min = row.new_min.and_then(real);
        row.old_max = row.old_max.and_then(real);
        row.new_max = row.new_max.and_then(real);
        let max = self.extrema_repair_log.iter().map(|r| r.repair_id).max().unwrap_or(0).max(self.extrema_log_seq);
        row.repair_id = next_rowid(Some(max))?;
        self.extrema_log_seq = row.repair_id;
        self.extrema_repair_log.push(row);
        Ok(())
    }

    pub(crate) fn push_quantile_log(&mut self, mut row: QuantileRepairLogRow) -> Result<(), PyError> {
        row.estimated_median = row.estimated_median.and_then(real);
        row.true_median = row.true_median.and_then(real);
        row.error_delta = row.error_delta.and_then(real);
        row.tolerance = row.tolerance.and_then(real);
        let max = self.quantile_repair_log.iter().map(|r| r.repair_id).max().unwrap_or(0).max(self.quantile_log_seq);
        row.repair_id = next_rowid(Some(max))?;
        self.quantile_log_seq = row.repair_id;
        self.quantile_repair_log.push(row);
        Ok(())
    }
}
