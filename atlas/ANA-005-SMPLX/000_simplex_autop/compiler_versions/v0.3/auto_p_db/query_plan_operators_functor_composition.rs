//! Query Plan Operators as Functor Compositions -- Rust master
//!
//! Models query plan operators (Seq Scan, Index Scan, Nested Loop Join,
//! Hash Join, Merge Join, Sort, Aggregate) as functors in the category
//! Plan of execution plans.  A query plan is a composition chain of
//! operator functors, and plan selection is the problem of choosing the
//! factorization of a query morphism Q: Source -> Result with minimum
//! cost (the functor norm).
//!
//! Python forge: query_plan_operators_functor_composition.py

use pyo3::prelude::*;

use crate::define_atp_engine;

define_atp_engine!(
    Name: QueryPlanOperatorsFunctorComposition,
    Tier: Tier0,
    Contractibility: true,
    DescentDimension: 0.6309,
    Irreversible: true
);

use serde::{Deserialize, Serialize};

// ---------------------------------------------------------------------------
// 1. Operator Kinds and Cost Model
// ---------------------------------------------------------------------------

/// The seven canonical query plan operators, each a functor.
#[pyclass]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum OperatorKind {
    SeqScan,
    IndexScan,
    NestedLoopJoin,
    HashJoin,
    MergeJoin,
    Sort,
    Aggregate,
}

impl OperatorKind {
    pub fn name(&self) -> &'static str {
        match self {
            OperatorKind::SeqScan => "SEQ_SCAN",
            OperatorKind::IndexScan => "INDEX_SCAN",
            OperatorKind::NestedLoopJoin => "NESTED_LOOP_JOIN",
            OperatorKind::HashJoin => "HASH_JOIN",
            OperatorKind::MergeJoin => "MERGE_JOIN",
            OperatorKind::Sort => "SORT",
            OperatorKind::Aggregate => "AGGREGATE",
        }
    }
}

/// Physical cost parameters (PostgreSQL-style constants).
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CostParams {
    #[pyo3(get)]
    pub seq_page_cost: f64,
    #[pyo3(get)]
    pub random_page_cost: f64,
    #[pyo3(get)]
    pub cpu_tuple_cost: f64,
    #[pyo3(get)]
    pub cpu_index_tuple_cost: f64,
    #[pyo3(get)]
    pub cpu_operator_cost: f64,
    #[pyo3(get)]
    pub hash_build_per_tuple: f64,
    #[pyo3(get)]
    pub hash_probe_per_tuple: f64,
    #[pyo3(get)]
    pub sort_cost_factor: f64,
    #[pyo3(get)]
    pub agg_cost_per_group: f64,
}

impl Default for CostParams {
    fn default() -> Self {
        Self {
            seq_page_cost: 1.0,
            random_page_cost: 4.0,
            cpu_tuple_cost: 0.01,
            cpu_index_tuple_cost: 0.005,
            cpu_operator_cost: 0.0025,
            hash_build_per_tuple: 0.02,
            hash_probe_per_tuple: 0.01,
            sort_cost_factor: 0.05,
            agg_cost_per_group: 0.03,
        }
    }
}

// ---------------------------------------------------------------------------
// Cost functions -- mirror the Python cost_* functions exactly
// ---------------------------------------------------------------------------

pub fn cost_seq_scan(card: i64, p: &CostParams) -> f64 {
    let pages = (card / 100).max(1);
    pages as f64 * p.seq_page_cost + card as f64 * p.cpu_tuple_cost
}

pub fn cost_index_scan(card: i64, sel: f64, p: &CostParams) -> f64 {
    let selected = ((card as f64 * sel) as i64).max(1);
    let pages = (selected / 10).max(1);
    pages as f64 * p.random_page_cost + selected as f64 * p.cpu_index_tuple_cost
}

pub fn cost_nested_loop(outer: i64, inner: i64, p: &CostParams) -> f64 {
    outer as f64 * inner as f64 * p.cpu_tuple_cost + outer as f64 * p.cpu_operator_cost
}

pub fn cost_hash_join(build: i64, probe: i64, p: &CostParams) -> f64 {
    build as f64 * p.hash_build_per_tuple
        + probe as f64 * p.hash_probe_per_tuple
        + (build + probe) as f64 * p.cpu_tuple_cost
}

pub fn cost_sort(card: i64, p: &CostParams) -> f64 {
    if card <= 1 {
        return 0.0;
    }
    let c = card as f64;
    c * (c.max(2.0)).log2() * p.sort_cost_factor
}

pub fn cost_merge_join(
    left: i64,
    right: i64,
    l_sorted: bool,
    r_sorted: bool,
    p: &CostParams,
) -> f64 {
    let merge = (left + right) as f64 * p.cpu_tuple_cost;
    let extra = if l_sorted { 0.0 } else { cost_sort(left, p) }
        + if r_sorted { 0.0 } else { cost_sort(right, p) };
    merge + extra
}

pub fn cost_aggregate(card: i64, groups: i64, p: &CostParams) -> f64 {
    card as f64 * p.cpu_tuple_cost + groups as f64 * p.agg_cost_per_group
}

// ---------------------------------------------------------------------------
// 2. Plan Representation -- Objects and Morphisms in Plan Category
// ---------------------------------------------------------------------------

/// A morphism in Plan: an operator functor with its norm (cost).
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct OperatorFunctor {
    pub kind: OperatorKind,
    #[pyo3(get)]
    pub cost: f64,
    #[pyo3(get)]
    pub description: String,
    #[pyo3(get)]
    pub output_cardinality: i64,
    #[pyo3(get)]
    pub output_sorted: bool,
    #[pyo3(get)]
    pub sort_key: String,
}

/// A single step in a plan composition chain.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PlanStep {
    #[pyo3(get)]
    pub step_index: usize,
    pub operator: OperatorFunctor,
    pub input_cardinalities: Vec<i64>,
    #[pyo3(get)]
    pub output_cardinality: i64,
    #[pyo3(get)]
    pub step_cost: f64,
    #[pyo3(get)]
    pub cumulative_cost: f64,
}

/// A query plan P = F_n . ... . F_1 -- composition of operator functors.
///
/// ||P|| = sum(||F_i||).  Two plans are equivalent iff they produce
/// the same colimit (identical result set).
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct QueryPlan {
    #[pyo3(get)]
    pub plan_id: String,
    pub steps: Vec<PlanStep>,
    #[pyo3(get)]
    pub total_cost: f64,
    #[pyo3(get)]
    pub result_cardinality: i64,
    #[pyo3(get)]
    pub description: String,
}

impl QueryPlan {
    pub fn num_operators(&self) -> usize {
        self.steps.len()
    }

    pub fn operator_sequence(&self) -> Vec<OperatorKind> {
        self.steps.iter().map(|s| s.operator.kind).collect()
    }
}

// ---------------------------------------------------------------------------
// 3. TPC-H Data Specification
// ---------------------------------------------------------------------------

/// Concrete TPC-H-style cardinality metadata for plan evaluation.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TPCHSpec {
    #[pyo3(get)]
    pub orders_card: i64,
    #[pyo3(get)]
    pub lineitem_card: i64,
    #[pyo3(get)]
    pub supplier_card: i64,
    #[pyo3(get)]
    pub pred_selectivity: f64,
    #[pyo3(get)]
    pub join_sel_lo: f64,
    #[pyo3(get)]
    pub join_sel_ls: f64,
    #[pyo3(get)]
    pub num_groups: i64,
}

impl Default for TPCHSpec {
    fn default() -> Self {
        Self {
            orders_card: 1000,
            lineitem_card: 6000,
            supplier_card: 100,
            pred_selectivity: 0.3,
            join_sel_lo: 0.6,
            join_sel_ls: 0.01,
            num_groups: 100,
        }
    }
}

// ---------------------------------------------------------------------------
// 4. Plan Builders -- Three Factorizations of the Query Morphism
// ---------------------------------------------------------------------------

fn make_step(
    idx: usize,
    kind: OperatorKind,
    cost: f64,
    desc: &str,
    in_cards: Vec<i64>,
    out_card: i64,
    cum: f64,
    sorted_out: bool,
    skey: &str,
) -> PlanStep {
    PlanStep {
        step_index: idx,
        operator: OperatorFunctor {
            kind,
            cost,
            description: desc.to_string(),
            output_cardinality: out_card,
            output_sorted: sorted_out,
            sort_key: skey.to_string(),
        },
        input_cardinalities: in_cards,
        output_cardinality: out_card,
        step_cost: cost,
        cumulative_cost: cum,
    }
}

/// Plan A: SeqScan+Filter -> HashJoin(LO) -> HashJoin(LS) -> Agg -> Sort
pub fn build_plan_a(s: &TPCHSpec, cp: &CostParams) -> QueryPlan {
    let mut steps: Vec<PlanStep> = Vec::new();
    let mut cum = 0.0;
    let filt_ord = (s.orders_card as f64 * s.pred_selectivity) as i64;
    let joined_lo = (s.lineitem_card as f64 * s.join_sel_lo) as i64;
    let joined_ls = s
        .num_groups
        .max((joined_lo as f64 * s.join_sel_ls * s.supplier_card as f64) as i64);

    let c = cost_seq_scan(s.orders_card, cp);
    cum += c;
    steps.push(make_step(
        0,
        OperatorKind::SeqScan,
        c,
        &format!("SeqScan(orders): {} rows", s.orders_card),
        vec![s.orders_card],
        s.orders_card,
        cum,
        false,
        "",
    ));

    let c = filt_ord as f64 * cp.cpu_operator_cost;
    cum += c;
    steps.push(make_step(
        1,
        OperatorKind::SeqScan,
        c,
        &format!(
            "Filter(o_totalprice>50000): {}->{}",
            s.orders_card, filt_ord
        ),
        vec![s.orders_card],
        filt_ord,
        cum,
        false,
        "",
    ));

    let c = cost_seq_scan(s.lineitem_card, cp);
    cum += c;
    steps.push(make_step(
        2,
        OperatorKind::SeqScan,
        c,
        &format!("SeqScan(lineitem): {} rows", s.lineitem_card),
        vec![s.lineitem_card],
        s.lineitem_card,
        cum,
        false,
        "",
    ));

    let c = cost_hash_join(filt_ord, s.lineitem_card, cp);
    cum += c;
    steps.push(make_step(
        3,
        OperatorKind::HashJoin,
        c,
        &format!(
            "HashJoin(LO): build={},probe={}->{}",
            filt_ord, s.lineitem_card, joined_lo
        ),
        vec![filt_ord, s.lineitem_card],
        joined_lo,
        cum,
        false,
        "",
    ));

    let c = cost_seq_scan(s.supplier_card, cp);
    cum += c;
    steps.push(make_step(
        4,
        OperatorKind::SeqScan,
        c,
        &format!("SeqScan(supplier): {} rows", s.supplier_card),
        vec![s.supplier_card],
        s.supplier_card,
        cum,
        false,
        "",
    ));

    let c = cost_hash_join(s.supplier_card, joined_lo, cp);
    cum += c;
    steps.push(make_step(
        5,
        OperatorKind::HashJoin,
        c,
        &format!(
            "HashJoin(LS): build={},probe={}->{}",
            s.supplier_card, joined_lo, joined_ls
        ),
        vec![joined_lo, s.supplier_card],
        joined_ls,
        cum,
        false,
        "",
    ));

    let c = cost_aggregate(joined_ls, s.num_groups, cp);
    cum += c;
    steps.push(make_step(
        6,
        OperatorKind::Aggregate,
        c,
        &format!("Aggregate: {}->{} groups", joined_ls, s.num_groups),
        vec![joined_ls],
        s.num_groups,
        cum,
        false,
        "",
    ));

    let c = cost_sort(s.num_groups, cp);
    cum += c;
    steps.push(make_step(
        7,
        OperatorKind::Sort,
        c,
        &format!("Sort(revenue DESC): {} groups", s.num_groups),
        vec![s.num_groups],
        s.num_groups,
        cum,
        true,
        "revenue",
    ));

    QueryPlan {
        plan_id: "plan_a_hash_hash".to_string(),
        steps,
        total_cost: cum,
        result_cardinality: s.num_groups,
        description: "Hash-heavy: SeqScan+Filter -> HashJoin(LO) -> HashJoin(LS) -> Agg -> Sort"
            .to_string(),
    }
}

/// Plan B: IndexScan -> Sort(lineitem) -> MergeJoin(LO) -> HashJoin(LS) -> Agg -> Sort
pub fn build_plan_b(s: &TPCHSpec, cp: &CostParams) -> QueryPlan {
    let mut steps: Vec<PlanStep> = Vec::new();
    let mut cum = 0.0;
    let filt_ord = (s.orders_card as f64 * s.pred_selectivity) as i64;
    let joined_lo = (s.lineitem_card as f64 * s.join_sel_lo) as i64;
    let joined_ls = s
        .num_groups
        .max((joined_lo as f64 * s.join_sel_ls * s.supplier_card as f64) as i64);

    let c = cost_index_scan(s.orders_card, s.pred_selectivity, cp);
    cum += c;
    steps.push(make_step(
        0,
        OperatorKind::IndexScan,
        c,
        &format!(
            "IndexScan(orders, o_totalprice>50000): sel={}->{}",
            s.pred_selectivity, filt_ord
        ),
        vec![s.orders_card],
        filt_ord,
        cum,
        true,
        "o_orderkey",
    ));

    let c = cost_sort(s.lineitem_card, cp);
    cum += c;
    steps.push(make_step(
        1,
        OperatorKind::Sort,
        c,
        &format!("Sort(lineitem ON l_orderkey): {} rows", s.lineitem_card),
        vec![s.lineitem_card],
        s.lineitem_card,
        cum,
        true,
        "l_orderkey",
    ));

    let c = cost_merge_join(s.lineitem_card, filt_ord, true, true, cp);
    cum += c;
    steps.push(make_step(
        2,
        OperatorKind::MergeJoin,
        c,
        &format!(
            "MergeJoin(LO): {}+{}(pre-sorted)->{}",
            s.lineitem_card, filt_ord, joined_lo
        ),
        vec![s.lineitem_card, filt_ord],
        joined_lo,
        cum,
        true,
        "l_orderkey",
    ));

    let c = cost_seq_scan(s.supplier_card, cp);
    cum += c;
    steps.push(make_step(
        3,
        OperatorKind::SeqScan,
        c,
        &format!("SeqScan(supplier): {} rows", s.supplier_card),
        vec![s.supplier_card],
        s.supplier_card,
        cum,
        false,
        "",
    ));

    let c = cost_hash_join(s.supplier_card, joined_lo, cp);
    cum += c;
    steps.push(make_step(
        4,
        OperatorKind::HashJoin,
        c,
        &format!(
            "HashJoin(LS): build={},probe={}->{}",
            s.supplier_card, joined_lo, joined_ls
        ),
        vec![joined_lo, s.supplier_card],
        joined_ls,
        cum,
        false,
        "",
    ));

    let c = cost_aggregate(joined_ls, s.num_groups, cp);
    cum += c;
    steps.push(make_step(
        5,
        OperatorKind::Aggregate,
        c,
        &format!("Aggregate: {}->{} groups", joined_ls, s.num_groups),
        vec![joined_ls],
        s.num_groups,
        cum,
        false,
        "",
    ));

    let c = cost_sort(s.num_groups, cp);
    cum += c;
    steps.push(make_step(
        6,
        OperatorKind::Sort,
        c,
        &format!("Sort(revenue DESC): {} groups", s.num_groups),
        vec![s.num_groups],
        s.num_groups,
        cum,
        true,
        "revenue",
    ));

    QueryPlan {
        plan_id: "plan_b_index_merge".to_string(),
        steps,
        total_cost: cum,
        result_cardinality: s.num_groups,
        description:
            "Index+Merge: IndexScan -> Sort(LI) -> MergeJoin(LO) -> HashJoin(LS) -> Agg -> Sort"
                .to_string(),
    }
}

/// Plan C: SeqScan+Filter -> NestedLoop(LO) -> NestedLoop(LS) -> Agg -> Sort
pub fn build_plan_c(s: &TPCHSpec, cp: &CostParams) -> QueryPlan {
    let mut steps: Vec<PlanStep> = Vec::new();
    let mut cum = 0.0;
    let filt_ord = (s.orders_card as f64 * s.pred_selectivity) as i64;
    let joined_lo = (s.lineitem_card as f64 * s.join_sel_lo) as i64;
    let joined_ls = s
        .num_groups
        .max((joined_lo as f64 * s.join_sel_ls * s.supplier_card as f64) as i64);

    let c = cost_seq_scan(s.orders_card, cp);
    cum += c;
    steps.push(make_step(
        0,
        OperatorKind::SeqScan,
        c,
        &format!("SeqScan(orders): {} rows", s.orders_card),
        vec![s.orders_card],
        s.orders_card,
        cum,
        false,
        "",
    ));

    let c = filt_ord as f64 * cp.cpu_operator_cost;
    cum += c;
    steps.push(make_step(
        1,
        OperatorKind::SeqScan,
        c,
        &format!(
            "Filter(o_totalprice>50000): {}->{}",
            s.orders_card, filt_ord
        ),
        vec![s.orders_card],
        filt_ord,
        cum,
        false,
        "",
    ));

    let c = cost_nested_loop(filt_ord, s.lineitem_card, cp);
    cum += c;
    steps.push(make_step(
        2,
        OperatorKind::NestedLoopJoin,
        c,
        &format!(
            "NestedLoop(LO): outer={},inner={}->{}",
            filt_ord, s.lineitem_card, joined_lo
        ),
        vec![filt_ord, s.lineitem_card],
        joined_lo,
        cum,
        false,
        "",
    ));

    let c = cost_nested_loop(joined_lo, s.supplier_card, cp);
    cum += c;
    steps.push(make_step(
        3,
        OperatorKind::NestedLoopJoin,
        c,
        &format!(
            "NestedLoop(LS): outer={},inner={}->{}",
            joined_lo, s.supplier_card, joined_ls
        ),
        vec![joined_lo, s.supplier_card],
        joined_ls,
        cum,
        false,
        "",
    ));

    let c = cost_aggregate(joined_ls, s.num_groups, cp);
    cum += c;
    steps.push(make_step(
        4,
        OperatorKind::Aggregate,
        c,
        &format!("Aggregate: {}->{} groups", joined_ls, s.num_groups),
        vec![joined_ls],
        s.num_groups,
        cum,
        false,
        "",
    ));

    let c = cost_sort(s.num_groups, cp);
    cum += c;
    steps.push(make_step(
        5,
        OperatorKind::Sort,
        c,
        &format!("Sort(revenue DESC): {} groups", s.num_groups),
        vec![s.num_groups],
        s.num_groups,
        cum,
        true,
        "revenue",
    ));

    QueryPlan {
        plan_id: "plan_c_nested_loop".to_string(),
        steps,
        total_cost: cum,
        result_cardinality: s.num_groups,
        description:
            "Nested-loop: SeqScan+Filter -> NestedLoop(LO) -> NestedLoop(LS) -> Agg -> Sort"
                .to_string(),
    }
}

// ---------------------------------------------------------------------------
// 5. Verdict Structures
// ---------------------------------------------------------------------------

/// Verdict on whether a single operator is a valid functor.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FunctorVerdict {
    #[pyo3(get)]
    pub operator_kind: String,
    pub input_cardinalities: Vec<i64>,
    #[pyo3(get)]
    pub output_cardinality: i64,
    #[pyo3(get)]
    pub cost: f64,
    #[pyo3(get)]
    pub is_valid: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

/// Verdict on plan as valid composition chain.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CompositionVerdict {
    #[pyo3(get)]
    pub plan_id: String,
    #[pyo3(get)]
    pub num_operators: usize,
    #[pyo3(get)]
    pub total_cost: f64,
    #[pyo3(get)]
    pub valid: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

/// Verdict on cost additivity (||P|| = sum ||F_i||).
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CostNormVerdict {
    #[pyo3(get)]
    pub plan_id: String,
    #[pyo3(get)]
    pub total_cost: f64,
    #[pyo3(get)]
    pub step_sum: f64,
    #[pyo3(get)]
    pub additive: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

/// Verdict on minimum-cost plan selection.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct OptimalityVerdict {
    #[pyo3(get)]
    pub optimal_id: String,
    #[pyo3(get)]
    pub optimal_cost: f64,
    pub all_costs: Vec<(String, f64)>,
    #[pyo3(get)]
    pub strictly_minimum: bool,
    #[pyo3(get)]
    pub ratio_worst_best: f64,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

/// Verdict on colimit equivalence of plans.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct EquivalenceVerdict {
    pub plans: Vec<String>,
    #[pyo3(get)]
    pub same_cardinality: bool,
    #[pyo3(get)]
    pub same_tail: bool,
    #[pyo3(get)]
    pub equivalent: bool,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub verdict: String,
}

/// Top-level verdict.
#[pyclass]
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FullPlanVerdict {
    pub functor_verdicts: Vec<FunctorVerdict>,
    pub composition_verdicts: Vec<CompositionVerdict>,
    pub cost_verdicts: Vec<CostNormVerdict>,
    pub optimality: OptimalityVerdict,
    pub equivalence: EquivalenceVerdict,
    #[pyo3(get)]
    pub h1_tear: f64,
    #[pyo3(get)]
    pub invariant_statement: String,
}

// ---------------------------------------------------------------------------
// 6. Verification Functions
// ---------------------------------------------------------------------------

/// Verify a single plan step is a valid functor.
pub fn verify_functor(step: &PlanStep) -> FunctorVerdict {
    let valid = step.input_cardinalities.iter().all(|&c| c > 0)
        && step.output_cardinality > 0
        && step.step_cost >= 0.0;
    let k = step.operator.kind.name();
    let h1 = if valid { 0.0 } else { 1.0 };
    FunctorVerdict {
        operator_kind: k.to_string(),
        input_cardinalities: step.input_cardinalities.clone(),
        output_cardinality: step.output_cardinality,
        cost: step.step_cost,
        is_valid: valid,
        h1_tear: h1,
        verdict: format!(
            "FUNCTOR {} ({}): in={:?}, out={}, cost={:.4}",
            if valid { "VALID" } else { "INVALID" },
            k,
            step.input_cardinalities,
            step.output_cardinality,
            step.step_cost
        ),
    }
}

/// Verify plan is a valid composition chain.
pub fn verify_composition(plan: &QueryPlan) -> CompositionVerdict {
    let fvs: Vec<FunctorVerdict> = plan.steps.iter().map(verify_functor).collect();
    let all_ok = fvs.iter().all(|f| f.is_valid);
    let chain_ok = plan
        .steps
        .iter()
        .take(plan.steps.len().saturating_sub(1))
        .all(|s| s.output_cardinality > 0);
    let valid = all_ok && chain_ok;
    let h1 = if valid { 0.0 } else { 1.0 };
    CompositionVerdict {
        plan_id: plan.plan_id.clone(),
        num_operators: plan.num_operators(),
        total_cost: plan.total_cost,
        valid,
        h1_tear: h1,
        verdict: format!(
            "COMPOSITION {} ({}): {} operators, cost={:.4}",
            if valid { "VALID" } else { "INVALID" },
            plan.plan_id,
            plan.num_operators(),
            plan.total_cost
        ),
    }
}

/// Verify ||P|| = sum(||F_i||).
pub fn verify_cost_norm(plan: &QueryPlan) -> CostNormVerdict {
    let s: f64 = plan.steps.iter().map(|st| st.step_cost).sum();
    let ok = (plan.total_cost - s).abs() < 1e-10;
    let h1 = if ok { 0.0 } else { 1.0 };
    CostNormVerdict {
        plan_id: plan.plan_id.clone(),
        total_cost: plan.total_cost,
        step_sum: s,
        additive: ok,
        h1_tear: h1,
        verdict: format!(
            "NORM {} ({}): ||P||={:.4}, sum={:.4}",
            if ok { "ADDITIVE" } else { "VIOLATION" },
            plan.plan_id,
            plan.total_cost,
            s
        ),
    }
}

/// Select minimum-cost plan = minimum-norm factorization.
pub fn select_optimal(plans: &[QueryPlan]) -> OptimalityVerdict {
    let mut costs: Vec<(String, f64)> = plans
        .iter()
        .map(|p| (p.plan_id.clone(), p.total_cost))
        .collect();
    costs.sort_by(|a, b| a.1.partial_cmp(&b.1).unwrap_or(std::cmp::Ordering::Equal));

    let ratio = if costs[0].1 > 0.0 {
        costs.last().map_or(1.0, |last| last.1 / costs[0].1)
    } else {
        f64::INFINITY
    };
    let strict = costs.len() < 2 || costs[0].1 < costs[1].1;

    let rounded_ratio = (ratio * 100.0).round() / 100.0;
    OptimalityVerdict {
        optimal_id: costs[0].0.clone(),
        optimal_cost: costs[0].1,
        all_costs: costs.clone(),
        strictly_minimum: strict,
        ratio_worst_best: rounded_ratio,
        h1_tear: 0.0,
        verdict: format!(
            "OPTIMAL: {} cost={:.4}, worst/best={:.2}x",
            costs[0].0, costs[0].1, ratio
        ),
    }
}

/// Verify all plans produce the same colimit.
pub fn verify_equivalence(plans: &[QueryPlan]) -> EquivalenceVerdict {
    let cards: Vec<i64> = plans.iter().map(|p| p.result_cardinality).collect();
    let tails: Vec<Vec<OperatorKind>> = plans
        .iter()
        .map(|p| {
            let seq = p.operator_sequence();
            if seq.len() >= 2 {
                seq[seq.len() - 2..].to_vec()
            } else {
                vec![]
            }
        })
        .collect();

    let same_c = cards.iter().collect::<std::collections::HashSet<_>>().len() == 1;
    let same_t = tails.iter().collect::<std::collections::HashSet<_>>().len() == 1;
    let eq = same_c && same_t;
    let names: Vec<String> = plans.iter().map(|p| p.plan_id.clone()).collect();

    EquivalenceVerdict {
        plans: names,
        same_cardinality: same_c,
        same_tail: same_t,
        equivalent: eq,
        h1_tear: if eq { 0.0 } else { 1.0 },
        verdict: format!(
            "COLIMIT {}: {} plans, card={}",
            if eq { "EQUIVALENT" } else { "MISMATCH" },
            plans.len(),
            if same_c {
                format!("{}", cards[0])
            } else {
                format!("{:?}", cards)
            }
        ),
    }
}

// ---------------------------------------------------------------------------
// 7. The Engine
// ---------------------------------------------------------------------------

/// Evaluate the full query plan functor composition analysis.
///
/// THE THEOREM: Each plan P is a factorization P = F_n . ... . F_1 of
/// the query morphism.  The optimizer selects P* = argmin ||P||.
/// Equivalent plans are different factorizations with the same colimit.
///
/// THE OBSTRUCTION (H1): Ill-defined operator functors (type mismatches,
/// zero cardinality, negative cost) break the composition chain.
pub fn evaluate_query_plan_functors() -> Result<FullPlanVerdict, String> {
    let spec = TPCHSpec::default();
    let cp = CostParams::default();
    let plans = vec![
        build_plan_a(&spec, &cp),
        build_plan_b(&spec, &cp),
        build_plan_c(&spec, &cp),
    ];

    let mut all_fv: Vec<FunctorVerdict> = Vec::new();
    for p in &plans {
        for s in &p.steps {
            all_fv.push(verify_functor(s));
        }
    }

    let comp_vs: Vec<CompositionVerdict> = plans.iter().map(verify_composition).collect();
    let cost_vs: Vec<CostNormVerdict> = plans.iter().map(verify_cost_norm).collect();
    let opt = select_optimal(&plans);
    let equiv = verify_equivalence(&plans);

    let h1: f64 = all_fv.iter().filter(|f| !f.is_valid).count() as f64;

    Ok(FullPlanVerdict {
        functor_verdicts: all_fv,
        composition_verdicts: comp_vs,
        cost_verdicts: cost_vs,
        optimality: opt,
        equivalence: equiv,
        h1_tear: h1,
        invariant_statement: String::from(
            "Each query plan operator is a functor in Plan. A plan is a \
             composition chain of functors with additive norm. Plan \
             selection = minimum-norm factorization. Equivalent plans = \
             same colimit, different factorization paths.",
        ),
    })
}

// ---------------------------------------------------------------------------
// 8. PyO3 Bridge
// ---------------------------------------------------------------------------

/// Evaluate query plan functor composition and return JSON.
#[pyfunction]
pub fn evaluate_query_plan_functors_py() -> PyResult<String> {
    let verdict =
        evaluate_query_plan_functors().map_err(pyo3::exceptions::PyRuntimeError::new_err)?;
    serde_json::to_string(&verdict).map_err(|e| {
        pyo3::exceptions::PyRuntimeError::new_err(format!("Serialization failed: {e}"))
    })
}

// ---------------------------------------------------------------------------
// 9. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn default_plans() -> (TPCHSpec, CostParams, Vec<QueryPlan>) {
        let spec = TPCHSpec::default();
        let cp = CostParams::default();
        let plans = vec![
            build_plan_a(&spec, &cp),
            build_plan_b(&spec, &cp),
            build_plan_c(&spec, &cp),
        ];
        (spec, cp, plans)
    }

    #[test]
    fn test_cost_seq_scan() {
        let cp = CostParams::default();
        // card=1000, pages=max(1,1000/100)=10, cost=10*1.0+1000*0.01=20.0
        let c = cost_seq_scan(1000, &cp);
        assert!((c - 20.0).abs() < 1e-10);
    }

    #[test]
    fn test_cost_index_scan() {
        let cp = CostParams::default();
        // card=1000, sel=0.3, selected=max(1,300)=300, pages=max(1,30)=30
        // cost=30*4.0+300*0.005=120.0+1.5=121.5
        let c = cost_index_scan(1000, 0.3, &cp);
        assert!((c - 121.5).abs() < 1e-10);
    }

    #[test]
    fn test_cost_hash_join() {
        let cp = CostParams::default();
        // build=300, probe=6000
        // cost=300*0.02+6000*0.01+6300*0.01 = 6+60+63 = 129.0
        let c = cost_hash_join(300, 6000, &cp);
        assert!((c - 129.0).abs() < 1e-10);
    }

    #[test]
    fn test_cost_sort_base_case() {
        let cp = CostParams::default();
        assert_eq!(cost_sort(1, &cp), 0.0);
        assert_eq!(cost_sort(0, &cp), 0.0);
    }

    #[test]
    fn test_cost_sort_100() {
        let cp = CostParams::default();
        // card=100, cost=100*log2(100)*0.05
        let expected = 100.0 * (100.0_f64).log2() * 0.05;
        let c = cost_sort(100, &cp);
        assert!((c - expected).abs() < 1e-10);
    }

    #[test]
    fn test_cost_nested_loop() {
        let cp = CostParams::default();
        // outer=300, inner=6000
        // cost=300*6000*0.01+300*0.0025 = 18000+0.75 = 18000.75
        let c = cost_nested_loop(300, 6000, &cp);
        assert!((c - 18000.75).abs() < 1e-10);
    }

    #[test]
    fn test_plan_a_step_count() {
        let (_, _, plans) = default_plans();
        assert_eq!(plans[0].num_operators(), 8);
    }

    #[test]
    fn test_plan_b_step_count() {
        let (_, _, plans) = default_plans();
        assert_eq!(plans[1].num_operators(), 7);
    }

    #[test]
    fn test_plan_c_step_count() {
        let (_, _, plans) = default_plans();
        assert_eq!(plans[2].num_operators(), 6);
    }

    #[test]
    fn test_all_plans_same_result_cardinality() {
        let (_, _, plans) = default_plans();
        let card = plans[0].result_cardinality;
        assert_eq!(card, 100);
        for p in &plans {
            assert_eq!(p.result_cardinality, card);
        }
    }

    #[test]
    fn test_plan_c_most_expensive() {
        // Nested-loop O(n*m) must dominate hash/merge plans
        let (_, _, plans) = default_plans();
        let cost_a = plans[0].total_cost;
        let cost_c = plans[2].total_cost;
        assert!(
            cost_c > cost_a,
            "Plan C ({}) should be more expensive than Plan A ({})",
            cost_c,
            cost_a
        );
    }

    #[test]
    fn test_all_functors_valid() {
        let (_, _, plans) = default_plans();
        for p in &plans {
            for s in &p.steps {
                let fv = verify_functor(s);
                assert!(fv.is_valid, "Functor {} should be valid", fv.operator_kind);
            }
        }
    }

    #[test]
    fn test_all_compositions_valid() {
        let (_, _, plans) = default_plans();
        for p in &plans {
            let cv = verify_composition(p);
            assert!(cv.valid, "Composition for {} should be valid", cv.plan_id);
        }
    }

    #[test]
    fn test_cost_norm_additive() {
        let (_, _, plans) = default_plans();
        for p in &plans {
            let cnv = verify_cost_norm(p);
            assert!(
                cnv.additive,
                "Cost norm for {} should be additive",
                cnv.plan_id
            );
        }
    }

    #[test]
    fn test_optimality_not_plan_c() {
        let (_, _, plans) = default_plans();
        let opt = select_optimal(&plans);
        assert_ne!(
            opt.optimal_id, "plan_c_nested_loop",
            "Plan C (nested-loop) should not be the optimal plan"
        );
    }

    #[test]
    fn test_equivalence_holds() {
        let (_, _, plans) = default_plans();
        let equiv = verify_equivalence(&plans);
        assert!(equiv.same_cardinality);
        assert!(equiv.same_tail);
        assert!(equiv.equivalent);
    }

    #[test]
    fn test_full_evaluation_h1_zero() {
        let verdict = evaluate_query_plan_functors().expect("evaluation should succeed");
        assert_eq!(verdict.h1_tear, 0.0);
    }

    #[test]
    fn test_full_evaluation_all_compositions_valid() {
        let verdict = evaluate_query_plan_functors().expect("evaluation should succeed");
        for cv in &verdict.composition_verdicts {
            assert!(cv.valid);
        }
    }
}
