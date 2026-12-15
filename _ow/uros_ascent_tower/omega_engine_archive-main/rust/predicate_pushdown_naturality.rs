// --- begin source: omega_engine_v0.1.0__omega_core__src__auto_p_db__predicate_pushdown_naturality.rs bytes=41515 sha256=5b830871ae0da914506088a40f0955203bd0ec7e47babf710ffd3f4d1b7e5345
//! Lambda 643: Predicate Pushdown as Natural Transformation Factoring -- Rust master
//!
//! Models predicate pushdown (pushing WHERE through JOIN) as a naturality
//! equation.  In Rel, the selection functor sigma_p and the join functor
//! Join_k are endofunctors.  Predicate pushdown is the equation:
//!
//!   sigma_p . Join_k  =  Join_k . (sigma_p x id)
//!
//! when predicate p references only columns from the left relation.
//! When p cross-references columns from both sides, the naturality
//! square does NOT commute.
//!
//! Python forge: predicate_pushdown_naturality.py

use pyo3::prelude::*;

use crate::define_atp_engine;

define_atp_engine!(
    Name: PredicatePushdownNaturality,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};

// ---------------------------------------------------------------------------
// 1. Schema and Row Representation
// ---------------------------------------------------------------------------

/// Atomic column types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ColumnType {
    Integer,
    Real,
    Text,
}

/// A typed column definition.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Column {
    pub name: String,
    pub col_type: ColumnType,
}

/// Relation schema: ordered tuple of typed columns.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Schema {
    pub columns: Vec<Column>,
}

impl Schema {
    pub fn column_names(&self) -> BTreeSet<String> {
        self.columns.iter().map(|c| c.name.clone()).collect()
    }

    /// Merge two schemas, deduplicating by column name (left takes priority).
    pub fn merge(&self, other: &Schema) -> Schema {
        let mut seen: BTreeSet<String> = BTreeSet::new();
        let mut merged: Vec<Column> = Vec::new();
        for c in &self.columns {
            if seen.insert(c.name.clone()) {
                merged.push(c.clone());
            }
        }
        for c in &other.columns {
            if seen.insert(c.name.clone()) {
                merged.push(c.clone());
            }
        }
        Schema { columns: merged }
    }
}

/// A row value: integer, float, or string.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum RowValue {
    Int(i64),
    Float(f64),
    Text(String),
}

impl Eq for RowValue {}

impl std::hash::Hash for RowValue {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            RowValue::Int(i) => {
                0u8.hash(state);
                i.hash(state);
            }
            RowValue::Float(f) => {
                1u8.hash(state);
                f.to_bits().hash(state);
            }
            RowValue::Text(s) => {
                2u8.hash(state);
                s.hash(state);
            }
        }
    }
}

impl PartialOrd for RowValue {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RowValue {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (RowValue::Int(a), RowValue::Int(b)) => a.cmp(b),
            (RowValue::Float(a), RowValue::Float(b)) => {
                a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal)
            }
            (RowValue::Text(a), RowValue::Text(b)) => a.cmp(b),
            (RowValue::Int(a), RowValue::Float(b)) => (*a as f64)
                .partial_cmp(b)
                .unwrap_or(std::cmp::Ordering::Equal),
            (RowValue::Float(a), RowValue::Int(b)) => a
                .partial_cmp(&(*b as f64))
                .unwrap_or(std::cmp::Ordering::Equal),
            _ => std::cmp::Ordering::Equal, // Text vs numeric: treat as equal
        }
    }
}

impl RowValue {
    pub fn as_f64(&self) -> f64 {
        match self {
            RowValue::Int(i) => *i as f64,
            RowValue::Float(f) => *f,
            RowValue::Text(_) => 0.0,
        }
    }

    pub fn as_str(&self) -> String {
        match self {
            RowValue::Int(i) => i.to_string(),
            RowValue::Float(f) => f.to_string(),
            RowValue::Text(s) => s.clone(),
        }
    }
}

/// A row is a sorted map of column name -> value.
pub type Row = BTreeMap<String, RowValue>;

fn make_row(pairs: &[(&str, RowValue)]) -> Row {
    pairs
        .iter()
        .map(|(k, v)| (k.to_string(), v.clone()))
        .collect()
}

fn row_get<'a>(row: &'a Row, key: &str) -> Result<&'a RowValue, String> {
    row.get(key)
        .ok_or_else(|| format!("Column '{}' not found in row", key))
}

// ---------------------------------------------------------------------------
// 2. Relation -- Objects in Rel
// ---------------------------------------------------------------------------

/// An object in Rel: a concrete multiset of typed rows.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Relation {
    pub schema: Schema,
    pub rows: Vec<Row>,
}

impl Relation {
    pub fn cardinality(&self) -> usize {
        self.rows.len()
    }
}

// ---------------------------------------------------------------------------
// 3. Predicates -- Parameters of the Selection Functor
// ---------------------------------------------------------------------------

/// Comparison operators.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CompareOp {
    Gt,
    Lt,
    Gte,
    Lte,
    Eq,
    Neq,
}

impl CompareOp {
    pub fn name(&self) -> &'static str {
        match self {
            CompareOp::Gt => "GT",
            CompareOp::Lt => "LT",
            CompareOp::Gte => "GTE",
            CompareOp::Lte => "LTE",
            CompareOp::Eq => "EQ",
            CompareOp::Neq => "NEQ",
        }
    }
}

fn cmp_f64(op: CompareOp, a: f64, b: f64) -> bool {
    match op {
        CompareOp::Gt => a > b,
        CompareOp::Lt => a < b,
        CompareOp::Gte => a >= b,
        CompareOp::Lte => a <= b,
        CompareOp::Eq => (a - b).abs() < 1e-12,
        CompareOp::Neq => (a - b).abs() >= 1e-12,
    }
}

fn cmp_str(op: CompareOp, a: &str, b: &str) -> bool {
    match op {
        CompareOp::Eq => a == b,
        CompareOp::Neq => a != b,
        CompareOp::Gt => a > b,
        CompareOp::Lt => a < b,
        CompareOp::Gte => a >= b,
        CompareOp::Lte => a <= b,
    }
}

/// Predicate on a single column: col <op> threshold.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SimplePredicate {
    pub column: String,
    pub op: CompareOp,
    pub threshold: RowValue,
}

impl SimplePredicate {
    /// Evaluate the predicate on a row.
    pub fn evaluate(&self, row: &Row) -> Result<bool, String> {
        let val = row_get(row, &self.column)?;
        match (&val, &self.threshold) {
            (RowValue::Text(_a), _) | (_, RowValue::Text(_a)) => {
                Ok(cmp_str(self.op, &val.as_str(), &self.threshold.as_str()))
            }
            _ => Ok(cmp_f64(self.op, val.as_f64(), self.threshold.as_f64())),
        }
    }

    /// Columns referenced by this predicate.
    pub fn referenced_columns(&self) -> BTreeSet<String> {
        let mut s = BTreeSet::new();
        s.insert(self.column.clone());
        s
    }

    pub fn desc(&self) -> String {
        format!("{} {} {:?}", self.column, self.op.name(), self.threshold)
    }
}

/// Predicate cross-referencing columns from BOTH join sides.
///
/// Example: l_extendedprice > o_totalprice.  Cannot be pushed down
/// because the naturality square does not commute.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct CrossPredicate {
    pub left_column: String,
    pub op: CompareOp,
    pub right_column: String,
}

impl CrossPredicate {
    /// Evaluate the cross-predicate on a joined row.
    pub fn evaluate(&self, row: &Row) -> Result<bool, String> {
        let lv = row_get(row, &self.left_column)?;
        let rv = row_get(row, &self.right_column)?;
        Ok(cmp_f64(self.op, lv.as_f64(), rv.as_f64()))
    }

    /// Columns referenced by this predicate.
    pub fn referenced_columns(&self) -> BTreeSet<String> {
        let mut s = BTreeSet::new();
        s.insert(self.left_column.clone());
        s.insert(self.right_column.clone());
        s
    }

    pub fn desc(&self) -> String {
        format!(
            "{} {} {}",
            self.left_column,
            self.op.name(),
            self.right_column
        )
    }
}

// ---------------------------------------------------------------------------
// 4. Selection and Join Functors
// ---------------------------------------------------------------------------

/// sigma_p(R) = { r in R | p(r) }.
pub fn apply_selection(rel: &Relation, pred: &SimplePredicate) -> Result<Relation, String> {
    let mut filtered: Vec<Row> = Vec::new();
    for r in &rel.rows {
        if pred.evaluate(r)? {
            filtered.push(r.clone());
        }
    }
    Ok(Relation {
        schema: rel.schema.clone(),
        rows: filtered,
    })
}

/// sigma_cross(R) -- only applicable after join.
pub fn apply_cross_selection(rel: &Relation, pred: &CrossPredicate) -> Result<Relation, String> {
    let mut filtered: Vec<Row> = Vec::new();
    for r in &rel.rows {
        if pred.evaluate(r)? {
            filtered.push(r.clone());
        }
    }
    Ok(Relation {
        schema: rel.schema.clone(),
        rows: filtered,
    })
}

/// Join_k(L, R) = { l ++ r | l.left_key = r.right_key }.
pub fn compute_join(
    left: &Relation,
    right: &Relation,
    left_key: &str,
    right_key: &str,
) -> Result<Relation, String> {
    let merged_schema = left.schema.merge(&right.schema);

    // Build index on right relation
    let mut idx: HashMap<String, Vec<&Row>> = HashMap::new();
    for r in &right.rows {
        let key_val = row_get(r, right_key)?;
        idx.entry(key_val.as_str()).or_default().push(r);
    }

    let mut result: Vec<Row> = Vec::new();
    for lr in &left.rows {
        let lk_val = row_get(lr, left_key)?;
        if let Some(matches) = idx.get(&lk_val.as_str()) {
            let left_cols: BTreeSet<String> = lr.keys().cloned().collect();
            for rr in matches {
                let mut merged = lr.clone();
                for (k, v) in rr.iter() {
                    if !left_cols.contains(k) {
                        merged.insert(k.clone(), v.clone());
                    }
                }
                result.push(merged);
            }
        }
    }

    Ok(Relation {
        schema: merged_schema,
        rows: result,
    })
}

// ---------------------------------------------------------------------------
// 5. Predicate Classification
// ---------------------------------------------------------------------------

/// Classification of a predicate for pushdown eligibility.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PredicateClassification {
    #[pyo3(get)]
    pub desc: String,
    pub referenced: BTreeSet<String>,
    #[pyo3(get)]
    pub pushable_left: bool,
    #[pyo3(get)]
    pub pushable_right: bool,
    #[pyo3(get)]
    pub is_cross: bool,
}

pub fn classify_simple(
    pred: &SimplePredicate,
    left: &Schema,
    right: &Schema,
) -> PredicateClassification {
    let refs = pred.referenced_columns();
    let left_names = left.column_names();
    let right_names = right.column_names();
    let pushable_left = refs.is_subset(&left_names);
    let pushable_right = refs.is_subset(&right_names);
    let is_cross = !pushable_left && !pushable_right;
    PredicateClassification {
        desc: pred.desc(),
        referenced: refs,
        pushable_left,
        pushable_right,
        is_cross,
    }
}

pub fn classify_cross(
    pred: &CrossPredicate,
    _left: &Schema,
    _right: &Schema,
) -> PredicateClassification {
    PredicateClassification {
        desc: pred.desc(),
        referenced: pred.referenced_columns(),
        pushable_left: false,
        pushable_right: false,
        is_cross: true,
    }
}

// ---------------------------------------------------------------------------
// 6. Naturality Verification
// ---------------------------------------------------------------------------

/// Result of checking the naturality equation on concrete data.
///
/// Path A (no pushdown):   sigma_p(Join_k(L, R))
/// Path B (with pushdown): Join_k(sigma_p(L), R)
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct NaturalityResult {
    #[pyo3(get)]
    pub predicate_desc: String,
    #[pyo3(get)]
    pub path_a_desc: String,
    #[pyo3(get)]
    pub path_a_card: usize,
    #[pyo3(get)]
    pub path_b_desc: String,
    #[pyo3(get)]
    pub path_b_card: usize,
    #[pyo3(get)]
    pub cards_match: bool,
    #[pyo3(get)]
    pub rows_match: bool,
    #[pyo3(get)]
    pub naturality_holds: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

/// Check sigma_p(Join(L,R)) = Join(sigma_p(L), R).
pub fn check_naturality_left(
    left: &Relation,
    right: &Relation,
    pred: &SimplePredicate,
    lk: &str,
    rk: &str,
) -> Result<NaturalityResult, String> {
    // Path A: sigma_p(Join(L,R))
    let joined = compute_join(left, right, lk, rk)?;
    let path_a = apply_selection(&joined, pred)?;

    // Path B: Join(sigma_p(L), R)
    let filtered_left = apply_selection(left, pred)?;
    let path_b = compute_join(&filtered_left, right, lk, rk)?;

    let cm = path_a.cardinality() == path_b.cardinality();

    // Compare row sets (as BTreeSet of serialized rows for determinism)
    let set_a: BTreeSet<String> = path_a.rows.iter().map(|r| format!("{:?}", r)).collect();
    let set_b: BTreeSet<String> = path_b.rows.iter().map(|r| format!("{:?}", r)).collect();
    let rm = set_a == set_b;
    let nat = cm && rm;

    let verdict = if nat {
        format!(
            "NATURALITY HOLDS: both paths -> {} rows. Predicate factors through left component.",
            path_a.cardinality()
        )
    } else {
        format!(
            "NATURALITY FAILS: A={}, B={}. Pushdown is ILLEGAL.",
            path_a.cardinality(),
            path_b.cardinality()
        )
    };

    Ok(NaturalityResult {
        predicate_desc: pred.desc(),
        path_a_desc: "sigma_p(Join(L,R))".to_string(),
        path_a_card: path_a.cardinality(),
        path_b_desc: "Join(sigma_p(L),R)".to_string(),
        path_b_card: path_b.cardinality(),
        cards_match: cm,
        rows_match: rm,
        naturality_holds: nat,
        h1_tear: if nat { 0.0 } else { 1.0 },
        verdict,
    })
}

/// Cross-predicate: naturality always fails.
pub fn check_naturality_cross(
    left: &Relation,
    right: &Relation,
    pred: &CrossPredicate,
    lk: &str,
    rk: &str,
) -> Result<NaturalityResult, String> {
    let joined = compute_join(left, right, lk, rk)?;
    let filtered = apply_cross_selection(&joined, pred)?;

    Ok(NaturalityResult {
        predicate_desc: pred.desc(),
        path_a_desc: "sigma_cross(Join(L,R))".to_string(),
        path_a_card: filtered.cardinality(),
        path_b_desc: "Join(L,R) [pushdown impossible]".to_string(),
        path_b_card: joined.cardinality(),
        cards_match: filtered.cardinality() == joined.cardinality(),
        rows_match: false,
        naturality_holds: false,
        h1_tear: 1.0,
        verdict: format!(
            "NATURALITY FAILS (cross-ref): {} references both sides. \
             Join={}, filtered={}. Cannot factor through either component.",
            pred.desc(),
            joined.cardinality(),
            filtered.cardinality()
        ),
    })
}

// ---------------------------------------------------------------------------
// 7. Cost Analysis
// ---------------------------------------------------------------------------

/// Cost comparison: pushdown vs non-pushdown.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CostComparison {
    #[pyo3(get)]
    pub pred_desc: String,
    #[pyo3(get)]
    pub cost_no_push: f64,
    #[pyo3(get)]
    pub cost_push: f64,
    #[pyo3(get)]
    pub reduction: f64,
    #[pyo3(get)]
    pub reduction_pct: f64,
    #[pyo3(get)]
    pub left_card_before: usize,
    #[pyo3(get)]
    pub left_card_after: usize,
    #[pyo3(get)]
    pub selectivity: f64,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

/// Compare costs with and without pushdown.
///
/// No push:   cost = |L| * |R| * (cpu_tuple + cpu_compare)
/// With push: cost = |L| * cpu_compare + |sigma(L)| * |R| * cpu_tuple
pub fn compute_cost(
    left: &Relation,
    right: &Relation,
    pred: &SimplePredicate,
) -> Result<CostComparison, String> {
    let lc = left.cardinality() as f64;
    let rc = right.cardinality() as f64;
    let filtered = apply_selection(left, pred)?;
    let fc = filtered.cardinality() as f64;
    let sel = if lc > 0.0 { fc / lc } else { 0.0 };
    let t = 0.01;
    let cmp_cost = 0.0025;

    let no_push = lc * rc * (t + cmp_cost);
    let push = lc * cmp_cost + fc * rc * t;
    let red = no_push - push;
    let pct = if no_push > 0.0 {
        red / no_push * 100.0
    } else {
        0.0
    };

    Ok(CostComparison {
        pred_desc: pred.desc(),
        cost_no_push: round4(no_push),
        cost_push: round4(push),
        reduction: round4(red),
        reduction_pct: round2(pct),
        left_card_before: left.cardinality(),
        left_card_after: filtered.cardinality(),
        selectivity: round4(sel),
        h1_tear: 0.0,
        verdict: format!(
            "COST REDUCTION: {:.1}% savings. Join input {}->{} (sel={:.2}). Cost: {:.4}->{:.4}.",
            pct,
            left.cardinality(),
            filtered.cardinality(),
            sel,
            no_push,
            push
        ),
    })
}

fn round4(x: f64) -> f64 {
    (x * 10000.0).round() / 10000.0
}
fn round2(x: f64) -> f64 {
    (x * 100.0).round() / 100.0
}

// ---------------------------------------------------------------------------
// 8. Selectivity Preservation
// ---------------------------------------------------------------------------

/// Verdict on selectivity preservation through pushdown.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SelectivityVerdict {
    #[pyo3(get)]
    pub pred_desc: String,
    #[pyo3(get)]
    pub base_selectivity: f64,
    #[pyo3(get)]
    pub card_a: usize,
    #[pyo3(get)]
    pub card_b: usize,
    #[pyo3(get)]
    pub preserved: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

pub fn verify_selectivity(
    nat: &NaturalityResult,
    base_card: usize,
    filt_card: usize,
) -> SelectivityVerdict {
    let bsel = if base_card > 0 {
        round4(filt_card as f64 / base_card as f64)
    } else {
        0.0
    };
    let ok = nat.cards_match && nat.rows_match;
    SelectivityVerdict {
        pred_desc: nat.predicate_desc.clone(),
        base_selectivity: bsel,
        card_a: nat.path_a_card,
        card_b: nat.path_b_card,
        preserved: ok,
        h1_tear: if ok { 0.0 } else { 1.0 },
        verdict: if ok {
            format!(
                "SELECTIVITY PRESERVED: sel={:.4}, both->{}",
                bsel, nat.path_a_card
            )
        } else {
            format!(
                "SELECTIVITY VIOLATED: A={}, B={}",
                nat.path_a_card, nat.path_b_card
            )
        },
    }
}

// ---------------------------------------------------------------------------
// 9. Verdict Structures
// ---------------------------------------------------------------------------

/// Verdict on a single pushable predicate.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PushdownVerdict {
    pub classification: PredicateClassification,
    pub naturality: NaturalityResult,
    pub cost: CostComparison,
    pub selectivity: SelectivityVerdict,
}

/// Verdict on a non-pushable cross-referencing predicate.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CrossVerdict {
    pub classification: PredicateClassification,
    pub naturality: NaturalityResult,
    pub verdict: String,
}

/// Top-level verdict.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FullPushdownVerdict {
    pub pushable: Vec<PushdownVerdict>,
    pub non_pushable: Vec<CrossVerdict>,
    #[pyo3(get)]
    pub invariant: String,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub total_preds: usize,
}

// ---------------------------------------------------------------------------
// 10. Concrete Data
// ---------------------------------------------------------------------------

/// Concrete orders relation (10 rows).
fn build_orders() -> Relation {
    let schema = Schema {
        columns: vec![
            Column {
                name: "o_orderkey".into(),
                col_type: ColumnType::Integer,
            },
            Column {
                name: "o_custkey".into(),
                col_type: ColumnType::Integer,
            },
            Column {
                name: "o_totalprice".into(),
                col_type: ColumnType::Real,
            },
            Column {
                name: "o_status".into(),
                col_type: ColumnType::Text,
            },
        ],
    };
    let rows = vec![
        make_row(&[
            ("o_orderkey", RowValue::Int(1)),
            ("o_custkey", RowValue::Int(101)),
            ("o_totalprice", RowValue::Float(75000.0)),
            ("o_status", RowValue::Text("F".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(2)),
            ("o_custkey", RowValue::Int(102)),
            ("o_totalprice", RowValue::Float(32000.0)),
            ("o_status", RowValue::Text("O".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(3)),
            ("o_custkey", RowValue::Int(103)),
            ("o_totalprice", RowValue::Float(91000.0)),
            ("o_status", RowValue::Text("F".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(4)),
            ("o_custkey", RowValue::Int(104)),
            ("o_totalprice", RowValue::Float(48000.0)),
            ("o_status", RowValue::Text("O".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(5)),
            ("o_custkey", RowValue::Int(105)),
            ("o_totalprice", RowValue::Float(120000.0)),
            ("o_status", RowValue::Text("F".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(6)),
            ("o_custkey", RowValue::Int(106)),
            ("o_totalprice", RowValue::Float(15000.0)),
            ("o_status", RowValue::Text("P".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(7)),
            ("o_custkey", RowValue::Int(107)),
            ("o_totalprice", RowValue::Float(88000.0)),
            ("o_status", RowValue::Text("F".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(8)),
            ("o_custkey", RowValue::Int(108)),
            ("o_totalprice", RowValue::Float(22000.0)),
            ("o_status", RowValue::Text("O".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(9)),
            ("o_custkey", RowValue::Int(101)),
            ("o_totalprice", RowValue::Float(65000.0)),
            ("o_status", RowValue::Text("F".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(10)),
            ("o_custkey", RowValue::Int(103)),
            ("o_totalprice", RowValue::Float(41000.0)),
            ("o_status", RowValue::Text("P".into())),
        ]),
    ];
    Relation { schema, rows }
}

/// Concrete lineitem relation (12 rows).
fn build_lineitem() -> Relation {
    let schema = Schema {
        columns: vec![
            Column {
                name: "l_orderkey".into(),
                col_type: ColumnType::Integer,
            },
            Column {
                name: "l_partkey".into(),
                col_type: ColumnType::Integer,
            },
            Column {
                name: "l_quantity".into(),
                col_type: ColumnType::Real,
            },
            Column {
                name: "l_extendedprice".into(),
                col_type: ColumnType::Real,
            },
        ],
    };
    let rows = vec![
        make_row(&[
            ("l_orderkey", RowValue::Int(1)),
            ("l_partkey", RowValue::Int(201)),
            ("l_quantity", RowValue::Float(10.0)),
            ("l_extendedprice", RowValue::Float(25000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(1)),
            ("l_partkey", RowValue::Int(202)),
            ("l_quantity", RowValue::Float(5.0)),
            ("l_extendedprice", RowValue::Float(15000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(2)),
            ("l_partkey", RowValue::Int(203)),
            ("l_quantity", RowValue::Float(20.0)),
            ("l_extendedprice", RowValue::Float(32000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(3)),
            ("l_partkey", RowValue::Int(204)),
            ("l_quantity", RowValue::Float(8.0)),
            ("l_extendedprice", RowValue::Float(40000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(3)),
            ("l_partkey", RowValue::Int(205)),
            ("l_quantity", RowValue::Float(12.0)),
            ("l_extendedprice", RowValue::Float(51000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(4)),
            ("l_partkey", RowValue::Int(201)),
            ("l_quantity", RowValue::Float(15.0)),
            ("l_extendedprice", RowValue::Float(30000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(5)),
            ("l_partkey", RowValue::Int(206)),
            ("l_quantity", RowValue::Float(25.0)),
            ("l_extendedprice", RowValue::Float(75000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(5)),
            ("l_partkey", RowValue::Int(207)),
            ("l_quantity", RowValue::Float(3.0)),
            ("l_extendedprice", RowValue::Float(12000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(7)),
            ("l_partkey", RowValue::Int(208)),
            ("l_quantity", RowValue::Float(18.0)),
            ("l_extendedprice", RowValue::Float(54000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(9)),
            ("l_partkey", RowValue::Int(201)),
            ("l_quantity", RowValue::Float(7.0)),
            ("l_extendedprice", RowValue::Float(21000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(9)),
            ("l_partkey", RowValue::Int(209)),
            ("l_quantity", RowValue::Float(9.0)),
            ("l_extendedprice", RowValue::Float(27000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(10)),
            ("l_partkey", RowValue::Int(210)),
            ("l_quantity", RowValue::Float(4.0)),
            ("l_extendedprice", RowValue::Float(16000.0)),
        ]),
    ];
    Relation { schema, rows }
}

// ---------------------------------------------------------------------------
// 11. The Engine
// ---------------------------------------------------------------------------

/// Evaluate the full predicate pushdown naturality analysis.
///
/// THE THEOREM: sigma_p(Join_k(L,R)) = Join_k(sigma_p(L), R) iff p
/// references only columns from L.  When p cross-references both L and R,
/// the naturality square does NOT commute and pushdown is illegal.
///
/// COST INVARIANT: Legal pushdown always reduces cost because join cost
/// is monotone in input cardinality.
pub fn evaluate_predicate_pushdown() -> Result<FullPushdownVerdict, String> {
    let orders = build_orders();
    let lineitem = build_lineitem();
    let lk = "o_orderkey";
    let rk = "l_orderkey";

    // Three predicates: two pushable, one cross-reference
    let p_price = SimplePredicate {
        column: "o_totalprice".into(),
        op: CompareOp::Gt,
        threshold: RowValue::Float(50000.0),
    };
    let p_status = SimplePredicate {
        column: "o_status".into(),
        op: CompareOp::Eq,
        threshold: RowValue::Text("F".into()),
    };
    let p_cross = CrossPredicate {
        left_column: "l_extendedprice".into(),
        op: CompareOp::Gt,
        right_column: "o_totalprice".into(),
    };

    // Classify
    let cl_price = classify_simple(&p_price, &orders.schema, &lineitem.schema);
    let cl_status = classify_simple(&p_status, &orders.schema, &lineitem.schema);
    let cl_cross = classify_cross(&p_cross, &orders.schema, &lineitem.schema);

    // Naturality checks
    let nat_price = check_naturality_left(&orders, &lineitem, &p_price, lk, rk)?;
    let nat_status = check_naturality_left(&orders, &lineitem, &p_status, lk, rk)?;
    let nat_cross = check_naturality_cross(&orders, &lineitem, &p_cross, lk, rk)?;

    // Cost
    let cost_price = compute_cost(&orders, &lineitem, &p_price)?;
    let cost_status = compute_cost(&orders, &lineitem, &p_status)?;

    // Selectivity
    let filt_price = apply_selection(&orders, &p_price)?;
    let filt_status = apply_selection(&orders, &p_status)?;
    let sel_price = verify_selectivity(&nat_price, orders.cardinality(), filt_price.cardinality());
    let sel_status =
        verify_selectivity(&nat_status, orders.cardinality(), filt_status.cardinality());

    // Build verdicts
    let pv_price = PushdownVerdict {
        classification: cl_price.clone(),
        naturality: nat_price,
        cost: cost_price,
        selectivity: sel_price,
    };
    let pv_status = PushdownVerdict {
        classification: cl_status.clone(),
        naturality: nat_status,
        cost: cost_status,
        selectivity: sel_status,
    };
    let cv_cross = CrossVerdict {
        classification: cl_cross.clone(),
        naturality: nat_cross,
        verdict: format!(
            "Cross-ref: {} references both sides. \
             Naturality square does NOT commute. Pushdown impossible.",
            p_cross.desc()
        ),
    };

    let h1: f64 = [&cl_price, &cl_status, &cl_cross]
        .iter()
        .filter(|c| c.is_cross)
        .count() as f64;

    Ok(FullPushdownVerdict {
        pushable: vec![pv_price, pv_status],
        non_pushable: vec![cv_cross],
        invariant: String::from(
            "Predicate pushdown is naturality: sigma_p . Join_k = Join_k . (sigma_p x id) \
             iff p factors through one component. Cross-references break the square. \
             Legal pushdown always reduces cost (monotonicity of join in cardinality).",
        ),
        h1_tear: h1,
        total_preds: 3,
    })
}

// ---------------------------------------------------------------------------
// 12. PyO3 Bridge
// ---------------------------------------------------------------------------

/// Evaluate predicate pushdown naturality and return JSON.
#[pyfunction]
pub fn evaluate_predicate_pushdown_py() -> PyResult<String> {
    let verdict =
        evaluate_predicate_pushdown().map_err(pyo3::exceptions::PyRuntimeError::new_err)?;
    serde_json::to_string(&verdict).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("Serialization failed: {e}"))
    })
}

// ---------------------------------------------------------------------------
// 13. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_orders_cardinality() {
        let orders = build_orders();
        assert_eq!(orders.cardinality(), 10);
    }

    #[test]
    fn test_lineitem_cardinality() {
        let lineitem = build_lineitem();
        assert_eq!(lineitem.cardinality(), 12);
    }

    #[test]
    fn test_schema_merge_no_duplicates() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let merged = orders.schema.merge(&lineitem.schema);
        // orders: 4 cols, lineitem: 4 cols, no overlap => 8
        assert_eq!(merged.columns.len(), 8);
    }

    #[test]
    fn test_join_cardinality() {
        // Each lineitem matches its order by l_orderkey=o_orderkey.
        // Orders 1,2,3,4,5,7,9,10 have lineitems; orders 6,8 do not.
        // o1->2 lineitems, o2->1, o3->2, o4->1, o5->2, o7->1, o9->2, o10->1 = 12
        let orders = build_orders();
        let lineitem = build_lineitem();
        let joined = compute_join(&orders, &lineitem, "o_orderkey", "l_orderkey")
            .expect("join should succeed");
        assert_eq!(joined.cardinality(), 12);
    }

    #[test]
    fn test_selection_price_gt_50000() {
        let orders = build_orders();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let filtered = apply_selection(&orders, &pred).expect("selection should succeed");
        // Orders with o_totalprice > 50000: 75000, 91000, 120000, 88000, 65000 => 5
        assert_eq!(filtered.cardinality(), 5);
    }

    #[test]
    fn test_selection_status_eq_f() {
        let orders = build_orders();
        let pred = SimplePredicate {
            column: "o_status".into(),
            op: CompareOp::Eq,
            threshold: RowValue::Text("F".into()),
        };
        let filtered = apply_selection(&orders, &pred).expect("selection should succeed");
        // Orders with status 'F': 1,3,5,7,9 => 5
        assert_eq!(filtered.cardinality(), 5);
    }

    #[test]
    fn test_classify_simple_pushable_left() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let cl = classify_simple(&pred, &orders.schema, &lineitem.schema);
        assert!(cl.pushable_left);
        assert!(!cl.pushable_right);
        assert!(!cl.is_cross);
    }

    #[test]
    fn test_classify_cross_not_pushable() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = CrossPredicate {
            left_column: "l_extendedprice".into(),
            op: CompareOp::Gt,
            right_column: "o_totalprice".into(),
        };
        let cl = classify_cross(&pred, &orders.schema, &lineitem.schema);
        assert!(!cl.pushable_left);
        assert!(!cl.pushable_right);
        assert!(cl.is_cross);
    }

    #[test]
    fn test_naturality_holds_for_price_predicate() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let nat = check_naturality_left(&orders, &lineitem, &pred, "o_orderkey", "l_orderkey")
            .expect("naturality check should succeed");
        assert!(nat.naturality_holds);
        assert!(nat.cards_match);
        assert!(nat.rows_match);
    }

    #[test]
    fn test_naturality_holds_for_status_predicate() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_status".into(),
            op: CompareOp::Eq,
            threshold: RowValue::Text("F".into()),
        };
        let nat = check_naturality_left(&orders, &lineitem, &pred, "o_orderkey", "l_orderkey")
            .expect("naturality check should succeed");
        assert!(nat.naturality_holds);
        assert!(nat.cards_match);
        assert!(nat.rows_match);
    }

    #[test]
    fn test_naturality_fails_for_cross_predicate() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = CrossPredicate {
            left_column: "l_extendedprice".into(),
            op: CompareOp::Gt,
            right_column: "o_totalprice".into(),
        };
        let nat = check_naturality_cross(&orders, &lineitem, &pred, "o_orderkey", "l_orderkey")
            .expect("naturality check should succeed");
        assert!(!nat.naturality_holds);
    }

    #[test]
    fn test_cost_reduction_positive() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let cc = compute_cost(&orders, &lineitem, &pred).expect("cost computation should succeed");
        assert!(cc.reduction > 0.0, "Pushdown should reduce cost");
        assert!(cc.cost_push < cc.cost_no_push);
    }

    #[test]
    fn test_cost_values_match_python() {
        // Python: lc=10, rc=12, t=0.01, cmp=0.0025
        // no_push = 10*12*(0.01+0.0025) = 120*0.0125 = 1.5
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let cc = compute_cost(&orders, &lineitem, &pred).expect("cost computation should succeed");
        assert!((cc.cost_no_push - 1.5).abs() < 1e-4);
        // push = 10*0.0025 + 5*12*0.01 = 0.025 + 0.6 = 0.625
        assert!((cc.cost_push - 0.625).abs() < 1e-4);
    }

    #[test]
    fn test_selectivity_preserved() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let nat = check_naturality_left(&orders, &lineitem, &pred, "o_orderkey", "l_orderkey")
            .expect("naturality check should succeed");
        let filt = apply_selection(&orders, &pred).expect("selection should succeed");
        let sv = verify_selectivity(&nat, orders.cardinality(), filt.cardinality());
        assert!(sv.preserved);
        assert!((sv.base_selectivity - 0.5).abs() < 1e-4); // 5/10 = 0.5
    }

    #[test]
    fn test_full_evaluation_h1() {
        let verdict = evaluate_predicate_pushdown().expect("evaluation should succeed");
        // 1 cross-reference predicate => h1 = 1
        assert_eq!(verdict.h1_tear, 1.0);
        assert_eq!(verdict.total_preds, 3);
    }

    #[test]
    fn test_full_evaluation_pushable_naturality_holds() {
        let verdict = evaluate_predicate_pushdown().expect("evaluation should succeed");
        for pv in &verdict.pushable {
            assert!(
                pv.naturality.naturality_holds,
                "Pushable predicate '{}' should satisfy naturality",
                pv.classification.desc
            );
        }
    }

    #[test]
    fn test_full_evaluation_cross_blocked() {
        let verdict = evaluate_predicate_pushdown().expect("evaluation should succeed");
        for cv in &verdict.non_pushable {
            assert!(
                !cv.naturality.naturality_holds,
                "Cross predicate should NOT satisfy naturality"
            );
        }
    }

    #[test]
    fn test_full_evaluation_cost_reductions_positive() {
        let verdict = evaluate_predicate_pushdown().expect("evaluation should succeed");
        for pv in &verdict.pushable {
            assert!(
                pv.cost.reduction > 0.0,
                "Pushdown for '{}' should have positive cost reduction",
                pv.classification.desc
            );
        }
    }

    #[test]
    fn test_full_evaluation_selectivities_preserved() {
        let verdict = evaluate_predicate_pushdown().expect("evaluation should succeed");
        for pv in &verdict.pushable {
            assert!(
                pv.selectivity.preserved,
                "Selectivity for '{}' should be preserved",
                pv.classification.desc
            );
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__auto_p_db__predicate_pushdown_naturality.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__database__predicate_pushdown_naturality.rs bytes=35183 sha256=0bfd29164e408adb268739595ea7ef2191dcdba02a3b8c2a58c6348e0fcc7ea4

use pyo3::prelude::*;

use crate::define_atp_engine;

define_atp_engine!(
    Name: PredicatePushdownNaturality,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum ColumnType {
    Integer,
    Real,
    Text,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Column {
    pub name: String,
    pub col_type: ColumnType,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Schema {
    pub columns: Vec<Column>,
}

impl Schema {
    pub fn column_names(&self) -> BTreeSet<String> {
        self.columns.iter().map(|c| c.name.clone()).collect()
    }

    pub fn merge(&self, other: &Schema) -> Schema {
        let mut seen: BTreeSet<String> = BTreeSet::new();
        let mut merged: Vec<Column> = Vec::new();
        for c in &self.columns {
            if seen.insert(c.name.clone()) {
                merged.push(c.clone());
            }
        }
        for c in &other.columns {
            if seen.insert(c.name.clone()) {
                merged.push(c.clone());
            }
        }
        Schema { columns: merged }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum RowValue {
    Int(i64),
    Float(f64),
    Text(String),
}

impl Eq for RowValue {}

impl std::hash::Hash for RowValue {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        match self {
            RowValue::Int(i) => {
                0u8.hash(state);
                i.hash(state);
            }
            RowValue::Float(f) => {
                1u8.hash(state);
                f.to_bits().hash(state);
            }
            RowValue::Text(s) => {
                2u8.hash(state);
                s.hash(state);
            }
        }
    }
}

impl PartialOrd for RowValue {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for RowValue {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (RowValue::Int(a), RowValue::Int(b)) => a.cmp(b),
            (RowValue::Float(a), RowValue::Float(b)) => {
                a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal)
            }
            (RowValue::Text(a), RowValue::Text(b)) => a.cmp(b),
            (RowValue::Int(a), RowValue::Float(b)) => (*a as f64)
                .partial_cmp(b)
                .unwrap_or(std::cmp::Ordering::Equal),
            (RowValue::Float(a), RowValue::Int(b)) => a
                .partial_cmp(&(*b as f64))
                .unwrap_or(std::cmp::Ordering::Equal),
            _ => std::cmp::Ordering::Equal, // Text vs numeric: treat as equal
        }
    }
}

impl RowValue {
    pub fn as_f64(&self) -> f64 {
        match self {
            RowValue::Int(i) => *i as f64,
            RowValue::Float(f) => *f,
            RowValue::Text(_) => 0.0,
        }
    }

    pub fn as_str(&self) -> String {
        match self {
            RowValue::Int(i) => i.to_string(),
            RowValue::Float(f) => f.to_string(),
            RowValue::Text(s) => s.clone(),
        }
    }
}

pub type Row = BTreeMap<String, RowValue>;

fn make_row(pairs: &[(&str, RowValue)]) -> Row {
    pairs
        .iter()
        .map(|(k, v)| (k.to_string(), v.clone()))
        .collect()
}

fn row_get<'a>(row: &'a Row, key: &str) -> Result<&'a RowValue, String> {
    row.get(key)
        .ok_or_else(|| format!("Column '{}' not found in row", key))
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Relation {
    pub schema: Schema,
    pub rows: Vec<Row>,
}

impl Relation {
    pub fn cardinality(&self) -> usize {
        self.rows.len()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum CompareOp {
    Gt,
    Lt,
    Gte,
    Lte,
    Eq,
    Neq,
}

impl CompareOp {
    pub fn name(&self) -> &'static str {
        match self {
            CompareOp::Gt => "GT",
            CompareOp::Lt => "LT",
            CompareOp::Gte => "GTE",
            CompareOp::Lte => "LTE",
            CompareOp::Eq => "EQ",
            CompareOp::Neq => "NEQ",
        }
    }
}

fn cmp_f64(op: CompareOp, a: f64, b: f64) -> bool {
    match op {
        CompareOp::Gt => a > b,
        CompareOp::Lt => a < b,
        CompareOp::Gte => a >= b,
        CompareOp::Lte => a <= b,
        CompareOp::Eq => (a - b).abs() < 1e-12,
        CompareOp::Neq => (a - b).abs() >= 1e-12,
    }
}

fn cmp_str(op: CompareOp, a: &str, b: &str) -> bool {
    match op {
        CompareOp::Eq => a == b,
        CompareOp::Neq => a != b,
        CompareOp::Gt => a > b,
        CompareOp::Lt => a < b,
        CompareOp::Gte => a >= b,
        CompareOp::Lte => a <= b,
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct SimplePredicate {
    pub column: String,
    pub op: CompareOp,
    pub threshold: RowValue,
}

impl SimplePredicate {
    pub fn evaluate(&self, row: &Row) -> Result<bool, String> {
        let val = row_get(row, &self.column)?;
        match (&val, &self.threshold) {
            (RowValue::Text(_a), _) | (_, RowValue::Text(_a)) => {
                Ok(cmp_str(self.op, &val.as_str(), &self.threshold.as_str()))
            }
            _ => Ok(cmp_f64(self.op, val.as_f64(), self.threshold.as_f64())),
        }
    }

    pub fn referenced_columns(&self) -> BTreeSet<String> {
        let mut s = BTreeSet::new();
        s.insert(self.column.clone());
        s
    }

    pub fn desc(&self) -> String {
        format!("{} {} {:?}", self.column, self.op.name(), self.threshold)
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct CrossPredicate {
    pub left_column: String,
    pub op: CompareOp,
    pub right_column: String,
}

impl CrossPredicate {
    pub fn evaluate(&self, row: &Row) -> Result<bool, String> {
        let lv = row_get(row, &self.left_column)?;
        let rv = row_get(row, &self.right_column)?;
        Ok(cmp_f64(self.op, lv.as_f64(), rv.as_f64()))
    }

    pub fn referenced_columns(&self) -> BTreeSet<String> {
        let mut s = BTreeSet::new();
        s.insert(self.left_column.clone());
        s.insert(self.right_column.clone());
        s
    }

    pub fn desc(&self) -> String {
        format!(
            "{} {} {}",
            self.left_column,
            self.op.name(),
            self.right_column
        )
    }
}

pub fn apply_selection(rel: &Relation, pred: &SimplePredicate) -> Result<Relation, String> {
    let mut filtered: Vec<Row> = Vec::new();
    for r in &rel.rows {
        if pred.evaluate(r)? {
            filtered.push(r.clone());
        }
    }
    Ok(Relation {
        schema: rel.schema.clone(),
        rows: filtered,
    })
}

pub fn apply_cross_selection(rel: &Relation, pred: &CrossPredicate) -> Result<Relation, String> {
    let mut filtered: Vec<Row> = Vec::new();
    for r in &rel.rows {
        if pred.evaluate(r)? {
            filtered.push(r.clone());
        }
    }
    Ok(Relation {
        schema: rel.schema.clone(),
        rows: filtered,
    })
}

pub fn compute_join(
    left: &Relation,
    right: &Relation,
    left_key: &str,
    right_key: &str,
) -> Result<Relation, String> {
    let merged_schema = left.schema.merge(&right.schema);

    let mut idx: HashMap<String, Vec<&Row>> = HashMap::new();
    for r in &right.rows {
        let key_val = row_get(r, right_key)?;
        idx.entry(key_val.as_str()).or_default().push(r);
    }

    let mut result: Vec<Row> = Vec::new();
    for lr in &left.rows {
        let lk_val = row_get(lr, left_key)?;
        if let Some(matches) = idx.get(&lk_val.as_str()) {
            let left_cols: BTreeSet<String> = lr.keys().cloned().collect();
            for rr in matches {
                let mut merged = lr.clone();
                for (k, v) in rr.iter() {
                    if !left_cols.contains(k) {
                        merged.insert(k.clone(), v.clone());
                    }
                }
                result.push(merged);
            }
        }
    }

    Ok(Relation {
        schema: merged_schema,
        rows: result,
    })
}

#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PredicateClassification {
    #[pyo3(get)]
    pub desc: String,
    pub referenced: BTreeSet<String>,
    #[pyo3(get)]
    pub pushable_left: bool,
    #[pyo3(get)]
    pub pushable_right: bool,
    #[pyo3(get)]
    pub is_cross: bool,
}

pub fn classify_simple(
    pred: &SimplePredicate,
    left: &Schema,
    right: &Schema,
) -> PredicateClassification {
    let refs = pred.referenced_columns();
    let left_names = left.column_names();
    let right_names = right.column_names();
    let pushable_left = refs.is_subset(&left_names);
    let pushable_right = refs.is_subset(&right_names);
    let is_cross = !pushable_left && !pushable_right;
    PredicateClassification {
        desc: pred.desc(),
        referenced: refs,
        pushable_left,
        pushable_right,
        is_cross,
    }
}

pub fn classify_cross(
    pred: &CrossPredicate,
    _left: &Schema,
    _right: &Schema,
) -> PredicateClassification {
    PredicateClassification {
        desc: pred.desc(),
        referenced: pred.referenced_columns(),
        pushable_left: false,
        pushable_right: false,
        is_cross: true,
    }
}

#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct NaturalityResult {
    #[pyo3(get)]
    pub predicate_desc: String,
    #[pyo3(get)]
    pub path_a_desc: String,
    #[pyo3(get)]
    pub path_a_card: usize,
    #[pyo3(get)]
    pub path_b_desc: String,
    #[pyo3(get)]
    pub path_b_card: usize,
    #[pyo3(get)]
    pub cards_match: bool,
    #[pyo3(get)]
    pub rows_match: bool,
    #[pyo3(get)]
    pub naturality_holds: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

pub fn check_naturality_left(
    left: &Relation,
    right: &Relation,
    pred: &SimplePredicate,
    lk: &str,
    rk: &str,
) -> Result<NaturalityResult, String> {
    let joined = compute_join(left, right, lk, rk)?;
    let path_a = apply_selection(&joined, pred)?;

    let filtered_left = apply_selection(left, pred)?;
    let path_b = compute_join(&filtered_left, right, lk, rk)?;

    let cm = path_a.cardinality() == path_b.cardinality();

    let set_a: BTreeSet<String> = path_a.rows.iter().map(|r| format!("{:?}", r)).collect();
    let set_b: BTreeSet<String> = path_b.rows.iter().map(|r| format!("{:?}", r)).collect();
    let rm = set_a == set_b;
    let nat = cm && rm;

    let verdict = if nat {
        format!(
            "NATURALITY HOLDS: both paths -> {} rows. Predicate factors through left component.",
            path_a.cardinality()
        )
    } else {
        format!(
            "NATURALITY FAILS: A={}, B={}. Pushdown is ILLEGAL.",
            path_a.cardinality(),
            path_b.cardinality()
        )
    };

    Ok(NaturalityResult {
        predicate_desc: pred.desc(),
        path_a_desc: "sigma_p(Join(L,R))".to_string(),
        path_a_card: path_a.cardinality(),
        path_b_desc: "Join(sigma_p(L),R)".to_string(),
        path_b_card: path_b.cardinality(),
        cards_match: cm,
        rows_match: rm,
        naturality_holds: nat,
        h1_tear: if nat { 0.0 } else { 1.0 },
        verdict,
    })
}

pub fn check_naturality_cross(
    left: &Relation,
    right: &Relation,
    pred: &CrossPredicate,
    lk: &str,
    rk: &str,
) -> Result<NaturalityResult, String> {
    let joined = compute_join(left, right, lk, rk)?;
    let filtered = apply_cross_selection(&joined, pred)?;

    Ok(NaturalityResult {
        predicate_desc: pred.desc(),
        path_a_desc: "sigma_cross(Join(L,R))".to_string(),
        path_a_card: filtered.cardinality(),
        path_b_desc: "Join(L,R) [pushdown impossible]".to_string(),
        path_b_card: joined.cardinality(),
        cards_match: filtered.cardinality() == joined.cardinality(),
        rows_match: false,
        naturality_holds: false,
        h1_tear: 1.0,
        verdict: format!(
            "NATURALITY FAILS (cross-ref): {} references both sides. \
             Join={}, filtered={}. Cannot factor through either component.",
            pred.desc(),
            joined.cardinality(),
            filtered.cardinality()
        ),
    })
}

#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CostComparison {
    #[pyo3(get)]
    pub pred_desc: String,
    #[pyo3(get)]
    pub cost_no_push: f64,
    #[pyo3(get)]
    pub cost_push: f64,
    #[pyo3(get)]
    pub reduction: f64,
    #[pyo3(get)]
    pub reduction_pct: f64,
    #[pyo3(get)]
    pub left_card_before: usize,
    #[pyo3(get)]
    pub left_card_after: usize,
    #[pyo3(get)]
    pub selectivity: f64,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

pub fn compute_cost(
    left: &Relation,
    right: &Relation,
    pred: &SimplePredicate,
) -> Result<CostComparison, String> {
    let lc = left.cardinality() as f64;
    let rc = right.cardinality() as f64;
    let filtered = apply_selection(left, pred)?;
    let fc = filtered.cardinality() as f64;
    let sel = if lc > 0.0 { fc / lc } else { 0.0 };
    let t = 0.01;
    let cmp_cost = 0.0025;

    let no_push = lc * rc * (t + cmp_cost);
    let push = lc * cmp_cost + fc * rc * t;
    let red = no_push - push;
    let pct = if no_push > 0.0 {
        red / no_push * 100.0
    } else {
        0.0
    };

    Ok(CostComparison {
        pred_desc: pred.desc(),
        cost_no_push: round4(no_push),
        cost_push: round4(push),
        reduction: round4(red),
        reduction_pct: round2(pct),
        left_card_before: left.cardinality(),
        left_card_after: filtered.cardinality(),
        selectivity: round4(sel),
        h1_tear: 0.0,
        verdict: format!(
            "COST REDUCTION: {:.1}% savings. Join input {}->{} (sel={:.2}). Cost: {:.4}->{:.4}.",
            pct,
            left.cardinality(),
            filtered.cardinality(),
            sel,
            no_push,
            push
        ),
    })
}

fn round4(x: f64) -> f64 {
    (x * 10000.0).round() / 10000.0
}
fn round2(x: f64) -> f64 {
    (x * 100.0).round() / 100.0
}

#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SelectivityVerdict {
    #[pyo3(get)]
    pub pred_desc: String,
    #[pyo3(get)]
    pub base_selectivity: f64,
    #[pyo3(get)]
    pub card_a: usize,
    #[pyo3(get)]
    pub card_b: usize,
    #[pyo3(get)]
    pub preserved: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

pub fn verify_selectivity(
    nat: &NaturalityResult,
    base_card: usize,
    filt_card: usize,
) -> SelectivityVerdict {
    let bsel = if base_card > 0 {
        round4(filt_card as f64 / base_card as f64)
    } else {
        0.0
    };
    let ok = nat.cards_match && nat.rows_match;
    SelectivityVerdict {
        pred_desc: nat.predicate_desc.clone(),
        base_selectivity: bsel,
        card_a: nat.path_a_card,
        card_b: nat.path_b_card,
        preserved: ok,
        h1_tear: if ok { 0.0 } else { 1.0 },
        verdict: if ok {
            format!(
                "SELECTIVITY PRESERVED: sel={:.4}, both->{}",
                bsel, nat.path_a_card
            )
        } else {
            format!(
                "SELECTIVITY VIOLATED: A={}, B={}",
                nat.path_a_card, nat.path_b_card
            )
        },
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PushdownVerdict {
    pub classification: PredicateClassification,
    pub naturality: NaturalityResult,
    pub cost: CostComparison,
    pub selectivity: SelectivityVerdict,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CrossVerdict {
    pub classification: PredicateClassification,
    pub naturality: NaturalityResult,
    pub verdict: String,
}

#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FullPushdownVerdict {
    pub pushable: Vec<PushdownVerdict>,
    pub non_pushable: Vec<CrossVerdict>,
    #[pyo3(get)]
    pub invariant: String,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub total_preds: usize,
}

fn build_orders() -> Relation {
    let schema = Schema {
        columns: vec![
            Column {
                name: "o_orderkey".into(),
                col_type: ColumnType::Integer,
            },
            Column {
                name: "o_custkey".into(),
                col_type: ColumnType::Integer,
            },
            Column {
                name: "o_totalprice".into(),
                col_type: ColumnType::Real,
            },
            Column {
                name: "o_status".into(),
                col_type: ColumnType::Text,
            },
        ],
    };
    let rows = vec![
        make_row(&[
            ("o_orderkey", RowValue::Int(1)),
            ("o_custkey", RowValue::Int(101)),
            ("o_totalprice", RowValue::Float(75000.0)),
            ("o_status", RowValue::Text("F".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(2)),
            ("o_custkey", RowValue::Int(102)),
            ("o_totalprice", RowValue::Float(32000.0)),
            ("o_status", RowValue::Text("O".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(3)),
            ("o_custkey", RowValue::Int(103)),
            ("o_totalprice", RowValue::Float(91000.0)),
            ("o_status", RowValue::Text("F".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(4)),
            ("o_custkey", RowValue::Int(104)),
            ("o_totalprice", RowValue::Float(48000.0)),
            ("o_status", RowValue::Text("O".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(5)),
            ("o_custkey", RowValue::Int(105)),
            ("o_totalprice", RowValue::Float(120000.0)),
            ("o_status", RowValue::Text("F".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(6)),
            ("o_custkey", RowValue::Int(106)),
            ("o_totalprice", RowValue::Float(15000.0)),
            ("o_status", RowValue::Text("P".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(7)),
            ("o_custkey", RowValue::Int(107)),
            ("o_totalprice", RowValue::Float(88000.0)),
            ("o_status", RowValue::Text("F".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(8)),
            ("o_custkey", RowValue::Int(108)),
            ("o_totalprice", RowValue::Float(22000.0)),
            ("o_status", RowValue::Text("O".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(9)),
            ("o_custkey", RowValue::Int(101)),
            ("o_totalprice", RowValue::Float(65000.0)),
            ("o_status", RowValue::Text("F".into())),
        ]),
        make_row(&[
            ("o_orderkey", RowValue::Int(10)),
            ("o_custkey", RowValue::Int(103)),
            ("o_totalprice", RowValue::Float(41000.0)),
            ("o_status", RowValue::Text("P".into())),
        ]),
    ];
    Relation { schema, rows }
}

fn build_lineitem() -> Relation {
    let schema = Schema {
        columns: vec![
            Column {
                name: "l_orderkey".into(),
                col_type: ColumnType::Integer,
            },
            Column {
                name: "l_partkey".into(),
                col_type: ColumnType::Integer,
            },
            Column {
                name: "l_quantity".into(),
                col_type: ColumnType::Real,
            },
            Column {
                name: "l_extendedprice".into(),
                col_type: ColumnType::Real,
            },
        ],
    };
    let rows = vec![
        make_row(&[
            ("l_orderkey", RowValue::Int(1)),
            ("l_partkey", RowValue::Int(201)),
            ("l_quantity", RowValue::Float(10.0)),
            ("l_extendedprice", RowValue::Float(25000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(1)),
            ("l_partkey", RowValue::Int(202)),
            ("l_quantity", RowValue::Float(5.0)),
            ("l_extendedprice", RowValue::Float(15000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(2)),
            ("l_partkey", RowValue::Int(203)),
            ("l_quantity", RowValue::Float(20.0)),
            ("l_extendedprice", RowValue::Float(32000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(3)),
            ("l_partkey", RowValue::Int(204)),
            ("l_quantity", RowValue::Float(8.0)),
            ("l_extendedprice", RowValue::Float(40000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(3)),
            ("l_partkey", RowValue::Int(205)),
            ("l_quantity", RowValue::Float(12.0)),
            ("l_extendedprice", RowValue::Float(51000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(4)),
            ("l_partkey", RowValue::Int(201)),
            ("l_quantity", RowValue::Float(15.0)),
            ("l_extendedprice", RowValue::Float(30000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(5)),
            ("l_partkey", RowValue::Int(206)),
            ("l_quantity", RowValue::Float(25.0)),
            ("l_extendedprice", RowValue::Float(75000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(5)),
            ("l_partkey", RowValue::Int(207)),
            ("l_quantity", RowValue::Float(3.0)),
            ("l_extendedprice", RowValue::Float(12000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(7)),
            ("l_partkey", RowValue::Int(208)),
            ("l_quantity", RowValue::Float(18.0)),
            ("l_extendedprice", RowValue::Float(54000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(9)),
            ("l_partkey", RowValue::Int(201)),
            ("l_quantity", RowValue::Float(7.0)),
            ("l_extendedprice", RowValue::Float(21000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(9)),
            ("l_partkey", RowValue::Int(209)),
            ("l_quantity", RowValue::Float(9.0)),
            ("l_extendedprice", RowValue::Float(27000.0)),
        ]),
        make_row(&[
            ("l_orderkey", RowValue::Int(10)),
            ("l_partkey", RowValue::Int(210)),
            ("l_quantity", RowValue::Float(4.0)),
            ("l_extendedprice", RowValue::Float(16000.0)),
        ]),
    ];
    Relation { schema, rows }
}

pub fn evaluate_predicate_pushdown() -> Result<FullPushdownVerdict, String> {
    let orders = build_orders();
    let lineitem = build_lineitem();
    let lk = "o_orderkey";
    let rk = "l_orderkey";

    let p_price = SimplePredicate {
        column: "o_totalprice".into(),
        op: CompareOp::Gt,
        threshold: RowValue::Float(50000.0),
    };
    let p_status = SimplePredicate {
        column: "o_status".into(),
        op: CompareOp::Eq,
        threshold: RowValue::Text("F".into()),
    };
    let p_cross = CrossPredicate {
        left_column: "l_extendedprice".into(),
        op: CompareOp::Gt,
        right_column: "o_totalprice".into(),
    };

    let cl_price = classify_simple(&p_price, &orders.schema, &lineitem.schema);
    let cl_status = classify_simple(&p_status, &orders.schema, &lineitem.schema);
    let cl_cross = classify_cross(&p_cross, &orders.schema, &lineitem.schema);

    let nat_price = check_naturality_left(&orders, &lineitem, &p_price, lk, rk)?;
    let nat_status = check_naturality_left(&orders, &lineitem, &p_status, lk, rk)?;
    let nat_cross = check_naturality_cross(&orders, &lineitem, &p_cross, lk, rk)?;

    let cost_price = compute_cost(&orders, &lineitem, &p_price)?;
    let cost_status = compute_cost(&orders, &lineitem, &p_status)?;

    let filt_price = apply_selection(&orders, &p_price)?;
    let filt_status = apply_selection(&orders, &p_status)?;
    let sel_price = verify_selectivity(&nat_price, orders.cardinality(), filt_price.cardinality());
    let sel_status =
        verify_selectivity(&nat_status, orders.cardinality(), filt_status.cardinality());

    let pv_price = PushdownVerdict {
        classification: cl_price.clone(),
        naturality: nat_price,
        cost: cost_price,
        selectivity: sel_price,
    };
    let pv_status = PushdownVerdict {
        classification: cl_status.clone(),
        naturality: nat_status,
        cost: cost_status,
        selectivity: sel_status,
    };
    let cv_cross = CrossVerdict {
        classification: cl_cross.clone(),
        naturality: nat_cross,
        verdict: format!(
            "Cross-ref: {} references both sides. \
             Naturality square does NOT commute. Pushdown impossible.",
            p_cross.desc()
        ),
    };

    let h1: f64 = [&cl_price, &cl_status, &cl_cross]
        .iter()
        .filter(|c| c.is_cross)
        .count() as f64;

    Ok(FullPushdownVerdict {
        pushable: vec![pv_price, pv_status],
        non_pushable: vec![cv_cross],
        invariant: String::from(
            "Predicate pushdown is naturality: sigma_p . Join_k = Join_k . (sigma_p x id) \
             iff p factors through one component. Cross-references break the square. \
             Legal pushdown always reduces cost (monotonicity of join in cardinality).",
        ),
        h1_tear: h1,
        total_preds: 3,
    })
}

#[pyfunction]
pub fn evaluate_predicate_pushdown_py() -> PyResult<String> {
    let verdict =
        evaluate_predicate_pushdown().map_err(pyo3::exceptions::PyRuntimeError::new_err)?;
    serde_json::to_string(&verdict).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("Serialization failed: {e}"))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_orders_cardinality() {
        let orders = build_orders();
        assert_eq!(orders.cardinality(), 10);
    }

    #[test]
    fn test_lineitem_cardinality() {
        let lineitem = build_lineitem();
        assert_eq!(lineitem.cardinality(), 12);
    }

    #[test]
    fn test_schema_merge_no_duplicates() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let merged = orders.schema.merge(&lineitem.schema);
        assert_eq!(merged.columns.len(), 8);
    }

    #[test]
    fn test_join_cardinality() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let joined = compute_join(&orders, &lineitem, "o_orderkey", "l_orderkey")
            .expect("join should succeed");
        assert_eq!(joined.cardinality(), 12);
    }

    #[test]
    fn test_selection_price_gt_50000() {
        let orders = build_orders();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let filtered = apply_selection(&orders, &pred).expect("selection should succeed");
        assert_eq!(filtered.cardinality(), 5);
    }

    #[test]
    fn test_selection_status_eq_f() {
        let orders = build_orders();
        let pred = SimplePredicate {
            column: "o_status".into(),
            op: CompareOp::Eq,
            threshold: RowValue::Text("F".into()),
        };
        let filtered = apply_selection(&orders, &pred).expect("selection should succeed");
        assert_eq!(filtered.cardinality(), 5);
    }

    #[test]
    fn test_classify_simple_pushable_left() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let cl = classify_simple(&pred, &orders.schema, &lineitem.schema);
        assert!(cl.pushable_left);
        assert!(!cl.pushable_right);
        assert!(!cl.is_cross);
    }

    #[test]
    fn test_classify_cross_not_pushable() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = CrossPredicate {
            left_column: "l_extendedprice".into(),
            op: CompareOp::Gt,
            right_column: "o_totalprice".into(),
        };
        let cl = classify_cross(&pred, &orders.schema, &lineitem.schema);
        assert!(!cl.pushable_left);
        assert!(!cl.pushable_right);
        assert!(cl.is_cross);
    }

    #[test]
    fn test_naturality_holds_for_price_predicate() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let nat = check_naturality_left(&orders, &lineitem, &pred, "o_orderkey", "l_orderkey")
            .expect("naturality check should succeed");
        assert!(nat.naturality_holds);
        assert!(nat.cards_match);
        assert!(nat.rows_match);
    }

    #[test]
    fn test_naturality_holds_for_status_predicate() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_status".into(),
            op: CompareOp::Eq,
            threshold: RowValue::Text("F".into()),
        };
        let nat = check_naturality_left(&orders, &lineitem, &pred, "o_orderkey", "l_orderkey")
            .expect("naturality check should succeed");
        assert!(nat.naturality_holds);
        assert!(nat.cards_match);
        assert!(nat.rows_match);
    }

    #[test]
    fn test_naturality_fails_for_cross_predicate() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = CrossPredicate {
            left_column: "l_extendedprice".into(),
            op: CompareOp::Gt,
            right_column: "o_totalprice".into(),
        };
        let nat = check_naturality_cross(&orders, &lineitem, &pred, "o_orderkey", "l_orderkey")
            .expect("naturality check should succeed");
        assert!(!nat.naturality_holds);
    }

    #[test]
    fn test_cost_reduction_positive() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let cc = compute_cost(&orders, &lineitem, &pred).expect("cost computation should succeed");
        assert!(cc.reduction > 0.0, "Pushdown should reduce cost");
        assert!(cc.cost_push < cc.cost_no_push);
    }

    #[test]
    fn test_cost_values_match_python() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let cc = compute_cost(&orders, &lineitem, &pred).expect("cost computation should succeed");
        assert!((cc.cost_no_push - 1.5).abs() < 1e-4);
        assert!((cc.cost_push - 0.625).abs() < 1e-4);
    }

    #[test]
    fn test_selectivity_preserved() {
        let orders = build_orders();
        let lineitem = build_lineitem();
        let pred = SimplePredicate {
            column: "o_totalprice".into(),
            op: CompareOp::Gt,
            threshold: RowValue::Float(50000.0),
        };
        let nat = check_naturality_left(&orders, &lineitem, &pred, "o_orderkey", "l_orderkey")
            .expect("naturality check should succeed");
        let filt = apply_selection(&orders, &pred).expect("selection should succeed");
        let sv = verify_selectivity(&nat, orders.cardinality(), filt.cardinality());
        assert!(sv.preserved);
        assert!((sv.base_selectivity - 0.5).abs() < 1e-4); // 5/10 = 0.5
    }

    #[test]
    fn test_full_evaluation_h1() {
        let verdict = evaluate_predicate_pushdown().expect("evaluation should succeed");
        assert_eq!(verdict.h1_tear, 1.0);
        assert_eq!(verdict.total_preds, 3);
    }

    #[test]
    fn test_full_evaluation_pushable_naturality_holds() {
        let verdict = evaluate_predicate_pushdown().expect("evaluation should succeed");
        for pv in &verdict.pushable {
            assert!(
                pv.naturality.naturality_holds,
                "Pushable predicate '{}' should satisfy naturality",
                pv.classification.desc
            );
        }
    }

    #[test]
    fn test_full_evaluation_cross_blocked() {
        let verdict = evaluate_predicate_pushdown().expect("evaluation should succeed");
        for cv in &verdict.non_pushable {
            assert!(
                !cv.naturality.naturality_holds,
                "Cross predicate should NOT satisfy naturality"
            );
        }
    }

    #[test]
    fn test_full_evaluation_cost_reductions_positive() {
        let verdict = evaluate_predicate_pushdown().expect("evaluation should succeed");
        for pv in &verdict.pushable {
            assert!(
                pv.cost.reduction > 0.0,
                "Pushdown for '{}' should have positive cost reduction",
                pv.classification.desc
            );
        }
    }

    #[test]
    fn test_full_evaluation_selectivities_preserved() {
        let verdict = evaluate_predicate_pushdown().expect("evaluation should succeed");
        for pv in &verdict.pushable {
            assert!(
                pv.selectivity.preserved,
                "Selectivity for '{}' should be preserved",
                pv.classification.desc
            );
        }
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__database__predicate_pushdown_naturality.rs
