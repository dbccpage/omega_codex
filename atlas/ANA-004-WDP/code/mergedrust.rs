// Executable finite evidence; AuthorityEffect: None.
use crate::error::WdpError;
use num_rational::BigRational;
use num_traits::Zero;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FiniteComplex {
    pub vertices: Vec<String>,
    pub edges: Vec<(String, String)>,
}

impl FiniteComplex {
    pub fn new(vertices: Vec<String>, edges: Vec<(String, String)>) -> Result<Self, WdpError> {
        let vset: std::collections::BTreeSet<_> = vertices.iter().cloned().collect();
        if vset.len() != vertices.len() {
            return Err(WdpError::InvalidInput {
                detail: "Duplicate vertices".into(),
            });
        }
        let eset: std::collections::BTreeSet<_> = edges.iter().collect();
        if eset.len() != edges.len() {
            return Err(WdpError::InvalidInput { detail: "Duplicate edges require separate cell identifiers".into() });
        }
        for (u, v) in &edges {
            if !vset.contains(u) || !vset.contains(v) {
                return Err(WdpError::InvalidInput {
                    detail: format!("Edge ({}, {}) references undeclared vertex", u, v),
                });
            }
        }
        Ok(Self { vertices, edges })
    }

    pub fn num_vertices(&self) -> usize {
        self.vertices.len()
    }

    pub fn num_edges(&self) -> usize {
        self.edges.len()
    }

    pub fn coboundary_0(&self, c0: &Cochain0) -> Result<Cochain1, WdpError> {
        let mut values = BTreeMap::new();
        for (u, v) in &self.edges {
            let val_u = c0.get(u)?;
            let val_v = c0.get(v)?;
            let diff = val_v - val_u;
            values.insert((u.clone(), v.clone()), diff);
        }
        Ok(Cochain1 { values })
    }

    pub fn boundary_1(&self, c1: &Cochain1) -> Result<Cochain0, WdpError> {
        let mut values = BTreeMap::new();
        for v in &self.vertices {
            values.insert(v.clone(), BigRational::zero());
        }
        for ((u, v), val) in &c1.values {
            let u_entry = values.get_mut(u).ok_or_else(|| WdpError::InvalidInput {
                detail: format!("unknown vertex {}", u),
            })?;
            *u_entry -= val;
            let v_entry = values.get_mut(v).ok_or_else(|| WdpError::InvalidInput {
                detail: format!("unknown vertex {}", v),
            })?;
            *v_entry += val;
        }
        Ok(Cochain0 { values })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Cochain0 {
    pub values: BTreeMap<String, BigRational>,
}

impl Cochain0 {
    pub fn get(&self, vertex: &str) -> Result<BigRational, WdpError> {
        self.values
            .get(vertex)
            .cloned()
            .ok_or_else(|| WdpError::InvalidInput {
                detail: format!("Vertex {} not found in cochain", vertex),
            })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Cochain1 {
    pub values: BTreeMap<(String, String), BigRational>,
}

impl Cochain1 {
    pub fn l1_norm(&self) -> BigRational {
        omega_functional::Phi1Functional::unweighted_l1_rational(
            &self.values.values().cloned().collect::<Vec<_>>(),
        )
        .expect("exact cochain entries")
    }
}


// Executable finite evidence; AuthorityEffect: None.
use std::collections::BTreeSet;
use serde::{Deserialize, Serialize};
use crate::error::WdpError;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct Mark(pub String);

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Carrier {
    pub marks: BTreeSet<Mark>,
}

impl Carrier {
    pub fn new(marks: Vec<String>) -> Result<Self, WdpError> {
        let mut set = BTreeSet::new();
        for m in marks {
            if m.is_empty() {
                return Err(WdpError::InvalidInput {
                    detail: "Empty mark cannot be admitted without constructor".to_string(),
                });
            }
            set.insert(Mark(m));
        }
        Ok(Self { marks: set })
    }

    pub fn size(&self) -> usize {
        self.marks.len()
    }

    pub fn contains(&self, mark: &str) -> bool {
        self.marks.contains(&Mark(mark.to_string()))
    }

    pub fn difference(&self, other: &Self) -> BTreeSet<Mark> {
        self.marks.difference(&other.marks).cloned().collect()
    }
}


// Executable finite evidence; AuthorityEffect: None.
use thiserror::Error;

#[derive(Debug, Error)]
pub enum WdpError {
    #[error("Invalid exact input: {detail}")]
    InvalidInput { detail: String },
    #[error("Refusal: {reason}")]
    Refusal { reason: String },
    #[error("Dimension mismatch: expected {expected}, got {actual}")]
    DimensionMismatch { expected: usize, actual: usize },
    #[error("Float rejected by firewall: exact rational required")]
    FloatRejected,
}


//! JSON transport to the canonical exact functional evaluators.
//!
//! This binary admits data and serializes results. Functional arithmetic is
//! implemented in omega_functional; the solver proposes primal and dual data.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;
use omega_functional::gamma2::{DegreeOneResidualQ, ExactCochainComplexQ, Gamma2Functional};
use omega_functional::phi1::{ExactPhi1Certificate, Phi1Functional};
use omega_solvers::solver_lp_exact_simplex::solve_weighted_l1_projection;
use serde::Deserialize;
use serde_json::{json, Value};
use std::io::{self, Read};
use std::str::FromStr;

#[derive(Debug, Deserialize)]
#[serde(tag = "operation", rename_all = "snake_case", deny_unknown_fields)]
enum Request {
    SolvePhi1 {
        matrix: Vec<Vec<String>>,
        columns: usize,
        delta: Vec<String>,
        weights: Vec<String>,
        max_pivots: usize,
    },
    EvaluatePhi1 {
        matrix: Vec<Vec<String>>, columns: usize, delta: Vec<String>, weights: Vec<String>,
        potential: Vec<String>, dual: Vec<String>,
    },
    VerifyPhi1 {
        matrix: Vec<Vec<String>>,
        columns: usize,
        delta: Vec<String>,
        weights: Vec<String>,
        potential: Vec<String>,
        residual: Vec<String>,
        dual: Vec<String>,
        value: String,
    },
    SquaredL2 {
        residual: Vec<String>,
    },
    PolyhedralGauge {
        facets: Vec<Vec<String>>, residual: Vec<String>,
    },
    DualBound {
        matrix: Vec<Vec<String>>, columns: usize, delta: Vec<String>,
        weights: Vec<String>, dual: Vec<String>,
    },
    RepresentativeMass {
        residual: Vec<String>,
        weights: Vec<String>,
    },
    Closure {
        d0: Vec<Vec<String>>,
        c0_dim: usize,
        d1: Vec<Vec<String>>,
        residual: Vec<String>,
    },
}

fn rational(text: &str) -> Result<BigRational, String> {
    let (numerator, denominator) = text.split_once('/').unwrap_or((text, "1"));
    let n = BigInt::from_str(numerator).map_err(|e| e.to_string())?;
    let d = BigInt::from_str(denominator).map_err(|e| e.to_string())?;
    if d.is_zero() {
        return Err("zero rational denominator".into());
    }
    let result = BigRational::new(n, d);
    if result.to_string() != text {
        return Err("rational strings must be canonical integers or fractions".into());
    }
    Ok(result)
}

fn vector(values: &[String]) -> Result<Vec<BigRational>, String> {
    values.iter().map(|x| rational(x)).collect()
}

fn matrix(values: &[Vec<String>], columns: usize) -> Result<Vec<Vec<BigRational>>, String> {
    if values.iter().any(|row| row.len() != columns) {
        return Err("matrix column count does not match".into());
    }
    values.iter().map(|row| vector(row)).collect()
}

fn strings(values: &[BigRational]) -> Vec<String> {
    values.iter().map(ToString::to_string).collect()
}

fn evaluate(request: Request) -> Result<Value, String> {
    match request {
        Request::SolvePhi1 { matrix: rows, columns, delta, weights, max_pivots } => {
            let rows = matrix(&rows, columns)?;
            let delta = vector(&delta)?;
            let weights = vector(&weights)?;
            if rows.len() != delta.len() || weights.len() != delta.len() {
                return Err("row, target and weight dimensions must agree".into());
            }
            let (potential, dual, iterations) = if delta.is_empty() {
                (vec![BigRational::zero(); columns], Vec::new(), 0)
            } else {
                let proposed = solve_weighted_l1_projection(&delta, &weights, &rows, max_pivots)
                    .map_err(|e| e.to_string())?;
                (proposed.coefficients, proposed.dual, proposed.iterations)
            };
            let checked = Phi1Functional::evaluate_exact_witness(
                &delta, &rows, &weights, &potential, &dual,
            ).map_err(|e| e.to_string())?;
            Ok(json!({
                "value": checked.value().to_string(),
                "potential": strings(checked.alpha()),
                "residual": strings(checked.primal_residual()),
                "dual": strings(checked.dual_witness()),
                "iterations": iterations,
            }))
        }
        Request::EvaluatePhi1 { matrix: rows, columns, delta, weights, potential, dual } => {
            if potential.len() != columns { return Err("potential column count differs".into()); }
            let checked = Phi1Functional::evaluate_exact_witness(
                &vector(&delta)?, &matrix(&rows, columns)?, &vector(&weights)?, &vector(&potential)?, &vector(&dual)?,
            ).map_err(|e| e.to_string())?;
            Ok(json!({"value": checked.value().to_string()}))
        }
        Request::VerifyPhi1 {
            matrix: rows, columns, delta, weights, potential, residual, dual, value,
        } => {
            if potential.len() != columns {
                return Err("potential column count does not match".into());
            }
            let checked = Phi1Functional::verify_exact_certificate(ExactPhi1Certificate {
                omega: vector(&delta)?,
                d0: matrix(&rows, columns)?,
                weights: vector(&weights)?,
                alpha: vector(&potential)?,
                primal_residual: vector(&residual)?,
                dual_witness: vector(&dual)?,
                reported_value: rational(&value)?,
            }).map_err(|e| e.to_string())?;
            Ok(json!({"value": checked.value().to_string()}))
        }
        Request::PolyhedralGauge { facets, residual } => {
            let residual = vector(&residual)?;
            let value = omega_functional::observer_gauge::polyhedral_gauge(
                &matrix(&facets, residual.len())?, &residual,
            ).ok_or("invalid polyhedral gauge data")?;
            Ok(json!({"value": value.to_string()}))
        }
        Request::DualBound { matrix: rows, columns, delta, weights, dual } => {
            let value = Phi1Functional::verify_exact_dual_bound(
                &matrix(&rows, columns)?, &vector(&delta)?, &vector(&weights)?, &vector(&dual)?,
            ).map_err(|e| e.to_string())?;
            Ok(json!({"value": value.to_string()}))
        }
        Request::SquaredL2 { residual } => {
            let value = omega_functional::observer_gauge::rational_squared_l2(&vector(&residual)?);
            Ok(json!({"value": value.to_string()}))
        }
        Request::RepresentativeMass { residual, weights } => {
            let value = Phi1Functional::weighted_l1_rational(&vector(&weights)?, &vector(&residual)?)
                .ok_or("invalid weights or dimensions")?;
            Ok(json!({"value": value.to_string()}))
        }
        Request::Closure { d0, c0_dim, d1, residual } => {
            let residual = vector(&residual)?;
            let complex = ExactCochainComplexQ::try_new(
                c0_dim, residual.len(), d1.len(), matrix(&d0, c0_dim)?, matrix(&d1, residual.len())?,
            ).map_err(|e| e.to_string())?;
            let input = DegreeOneResidualQ::try_new(&complex, residual).map_err(|e| e.to_string())?;
            let checked = Gamma2Functional::try_compute_exact_quotient(&input)
                .map_err(|e| e.to_string())?;
            Ok(json!({"value": checked.value().to_string(), "coboundary": strings(checked.coboundary())}))
        }
    }
}

fn main() {
    let mut input = String::new();
    let result = io::stdin().read_to_string(&mut input).map_err(|e| e.to_string())
        .and_then(|_| serde_json::from_str(&input).map_err(|e| e.to_string()))
        .and_then(evaluate);
    let response = match result {
        Ok(result) => json!({"schema": "wdp-functionals-v1", "status": "PASS", "authority_effect": "None", "request": serde_json::from_str::<Value>(&input).expect("admitted JSON"), "result": result}),
        Err(reason) => json!({"schema": "wdp-functionals-v1", "status": "REFUSE", "authority_effect": "None", "reason": reason}),
    };
    println!("{response}");
}


// Executable finite evidence; AuthorityEffect: None.
//! # Bounded Executable Witnesses for the 11 WDP Foundational Bridges
//!
//! Sovereign, hermetic Rust implementation mirroring `foundational_bridges.py`.
//! All operations operate with exact arithmetic, zero floating-point leakage, and AuthorityEffect: None.

use num_rational::BigRational;
use num_traits::Zero;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

use crate::error::WdpError;

// ---------------------------------------------------------------------------
// Bridge 1: Inscription <> -> Distinct Admitted Marks
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Inscription {
    pub depth: usize,
}

impl Inscription {
    pub const fn new(depth: usize) -> Self {
        Self { depth }
    }

    pub const fn nest(&self) -> Self {
        Self {
            depth: self.depth + 1,
        }
    }
}

pub const fn empty_inscription() -> Inscription {
    Inscription::new(0)
}

pub fn admit_mark(inscription: Inscription) -> String {
    format!("mark_{}", inscription.depth)
}

pub fn apartness_witness(m1: Inscription, m2: Inscription) -> Result<bool, WdpError> {
    if m1.depth != m2.depth {
        Ok(true)
    } else {
        Err(WdpError::Refusal {
            reason: "inscriptions are identical; no distinction witnessed".to_string(),
        })
    }
}

// ---------------------------------------------------------------------------
// Bridge 2: Marks -> Algebra, Cochains, and Quotients
// ---------------------------------------------------------------------------

pub const fn bool_xor(x: bool, y: bool) -> bool {
    (x && !y) || (!x && y)
}

pub fn bool_d0<F>(f: F, u: &str, v: &str) -> bool
where
    F: Fn(&str) -> bool,
{
    bool_xor(f(u), f(v))
}

pub fn bool_d1<E>(e: E, a: &str, b: &str, c: &str) -> bool
where
    E: Fn(&str, &str) -> bool,
{
    bool_xor(bool_xor(e(a, b), e(b, c)), e(a, c))
}

pub fn verify_triangle_coboundary_zero<F>(f: F, a: &str, b: &str, c: &str) -> Result<bool, WdpError>
where
    F: Fn(&str) -> bool,
{
    let e = |u: &str, v: &str| bool_d0(&f, u, v);
    let coboundary = bool_d1(e, a, b, c);
    if !coboundary {
        Ok(true)
    } else {
        Err(WdpError::Refusal {
            reason: "binary triangle coboundary was non-zero".to_string(),
        })
    }
}

// ---------------------------------------------------------------------------
// Bridge 3: Genesis Histories -> Contextual Observers
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FiniteTransducer {
    pub num_states: usize,
    pub num_inputs: usize,
    pub step_table: Vec<Vec<usize>>, // state x input -> next_state
}

impl FiniteTransducer {
    pub fn new(
        num_states: usize,
        num_inputs: usize,
        step_table: Vec<Vec<usize>>,
    ) -> Result<Self, WdpError> {
        if step_table.len() != num_states {
            return Err(WdpError::DimensionMismatch {
                expected: num_states,
                actual: step_table.len(),
            });
        }
        for (s, row) in step_table.iter().enumerate() {
            if row.len() != num_inputs {
                return Err(WdpError::DimensionMismatch {
                    expected: num_inputs,
                    actual: row.len(),
                });
            }
            for &ns in row {
                if ns >= num_states {
                    return Err(WdpError::InvalidInput {
                        detail: format!(
                            "target state {} out of range [0, {}) from state {}",
                            ns, num_states, s
                        ),
                    });
                }
            }
        }
        Ok(Self {
            num_states,
            num_inputs,
            step_table,
        })
    }

    pub fn step(&self, state: usize, input: usize) -> Result<usize, WdpError> {
        if state >= self.num_states {
            return Err(WdpError::InvalidInput {
                detail: format!("state {} out of range [0, {})", state, self.num_states),
            });
        }
        if input >= self.num_inputs {
            return Err(WdpError::InvalidInput {
                detail: format!("input {} out of range [0, {})", input, self.num_inputs),
            });
        }
        Ok(self.step_table[state][input])
    }
}

pub fn product_transducer(
    t1: &FiniteTransducer,
    t2: &FiniteTransducer,
) -> Result<FiniteTransducer, WdpError> {
    let prod_states = t1.num_states * t2.num_states;
    let prod_inputs = t1.num_inputs * t2.num_inputs;
    let mut table = Vec::with_capacity(prod_states);

    for s in 0..prod_states {
        let s1 = s / t2.num_states;
        let s2 = s % t2.num_states;
        let mut row = Vec::with_capacity(prod_inputs);
        for i in 0..prod_inputs {
            let i1 = i / t2.num_inputs;
            let i2 = i % t2.num_inputs;
            let ns1 = t1.step(s1, i1)?;
            let ns2 = t2.step(s2, i2)?;
            row.push(ns1 * t2.num_states + ns2);
        }
        table.push(row);
    }

    FiniteTransducer::new(prod_states, prod_inputs, table)
}

// ---------------------------------------------------------------------------
// Bridge 4: Observers -> Probability and Physical Adapters
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MultiplicityDistribution {
    pub counts: HashMap<String, u64>,
    pub total: u64,
}

impl MultiplicityDistribution {
    pub fn from_counts(counts: HashMap<String, u64>) -> Result<Self, WdpError> {
        let total = counts.values().try_fold(0_u64, |total, count| total.checked_add(*count))
            .ok_or_else(|| WdpError::InvalidInput { detail: "event multiplicity total exceeds u64".into() })?;
        if total == 0 {
            return Err(WdpError::Refusal {
                reason: "total count must be positive".to_string(),
            });
        }
        Ok(Self { counts, total })
    }

    pub fn probability(&self, event: &str) -> BigRational {
        let count = self.counts.get(event).copied().unwrap_or(0);
        BigRational::new(count.into(), self.total.into())
    }

    pub fn disjoint_union_probability<S, I>(&self, events: I) -> Result<BigRational, WdpError>
    where
        S: AsRef<str>,
        I: IntoIterator<Item = S>,
    {
        let mut seen = HashSet::new();
        let mut sum = BigRational::zero();

        for e in events {
            let s = e.as_ref();
            if !seen.insert(s.to_string()) {
                return Err(WdpError::Refusal {
                    reason: format!("duplicate event in disjoint union: {}", s),
                });
            }
            sum += self.probability(s);
        }

        Ok(sum)
    }
}

// ---------------------------------------------------------------------------
// Bridge 5: Reports -> Evaluation
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum EvaluationStatus {
    Accept,
    Reject,
    Refuse,
    OutsideProfile,
}

pub const fn evaluate_report_claim(in_profile: bool, evidence_valid: bool) -> EvaluationStatus {
    if !in_profile {
        EvaluationStatus::OutsideProfile
    } else if evidence_valid {
        EvaluationStatus::Accept
    } else {
        EvaluationStatus::Reject
    }
}

// ---------------------------------------------------------------------------
// Bridge 6: Evaluation / Proposals -> Authorization
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AuthorityEffect {
    None,
    MintsAuthority,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MathematicalReceipt {
    pub receipt_id: String,
    pub claim_id: String,
    pub verified: bool,
    pub authority_effect: AuthorityEffect,
}

pub fn check_no_authority_effect(receipt: &MathematicalReceipt) -> Result<bool, WdpError> {
    if matches!(receipt.authority_effect, AuthorityEffect::None) {
        Ok(true)
    } else {
        Err(WdpError::Refusal {
            reason: "receipt attempted authority leakage".to_string(),
        })
    }
}

// ---------------------------------------------------------------------------
// Bridge 7: Binary Carrier vs. General Triangle Parity Law
// ---------------------------------------------------------------------------

pub fn compute_triangle_mark_differences(marks: (&str, &str, &str)) -> (bool, bool, bool, bool) {
    let (a, b, c) = marks;
    let d_ab = a != b;
    let d_bc = b != c;
    let d_ac = a != c;
    let parity = bool_xor(bool_xor(d_ab, d_bc), d_ac);
    (d_ab, d_bc, d_ac, parity)
}

// ---------------------------------------------------------------------------
// Bridge 8: Arbitrary-Norm Rational Attainment
// ---------------------------------------------------------------------------

pub fn rational_l1_norm(point: &[BigRational]) -> BigRational {
    omega_functional::Phi1Functional::unweighted_l1_rational(point)
        .expect("exact rational coordinates")
}

pub fn find_rational_l1_minimizer(
    points: &[Vec<BigRational>],
) -> Result<(Vec<BigRational>, BigRational), WdpError> {
    if points.is_empty() {
        return Err(WdpError::Refusal {
            reason: "points set cannot be empty".to_string(),
        });
    }

    let mut min_pt = points[0].clone();
    let mut min_val = rational_l1_norm(&min_pt);

    for pt in &points[1..] {
        let val = rational_l1_norm(pt);
        if val < min_val {
            min_val = val;
            min_pt = pt.clone();
        }
    }

    Ok((min_pt, min_val))
}

// ---------------------------------------------------------------------------
// Bridge 9: Flat Locus Invariance under Graded Perturbations
// ---------------------------------------------------------------------------

pub fn verify_flat_locus_curvature(d_op: &[Vec<BigRational>]) -> Result<bool, WdpError> {
    let dim = d_op.len();
    for row in d_op {
        if row.len() != dim {
            return Err(WdpError::DimensionMismatch {
                expected: dim,
                actual: row.len(),
            });
        }
    }

    // Compute d^2 = d * d
    for i in 0..dim {
        for j in 0..dim {
            let mut sum = BigRational::zero();
            for k in 0..dim {
                sum += &d_op[i][k] * &d_op[k][j];
            }
            if !sum.is_zero() {
                return Err(WdpError::Refusal {
                    reason: format!("d^2 is not zero at ({}, {}); non-flat curvature", i, j),
                });
            }
        }
    }

    Ok(true)
}

// ---------------------------------------------------------------------------
// Bridge 10: Cover Marginals vs. Global Hidden Variables
// ---------------------------------------------------------------------------

pub fn solve_frustrated_spin_cycle(num_nodes: usize) -> Result<HashMap<String, bool>, WdpError> {
    if num_nodes % 2 != 0 {
        return Err(WdpError::Refusal {
            reason: format!(
                "odd cycle of length {} is frustrated; no global binary assignment exists",
                num_nodes
            ),
        });
    }

    let mut assignment = HashMap::with_capacity(num_nodes);
    for i in 0..num_nodes {
        assignment.insert(format!("s_{}", i), i % 2 == 1);
    }

    Ok(assignment)
}

// ---------------------------------------------------------------------------
// Bridge 11: Deterministic Retention vs. Branching Observer Packets
// ---------------------------------------------------------------------------

pub fn verify_deterministic_retention(
    transitions: &[(&str, &str, &str)],
) -> Result<bool, WdpError> {
    let mut table: HashMap<(&str, &str), &str> = HashMap::new();

    for &(src, inp, dst) in transitions {
        let key = (src, inp);
        if let Some(&existing_dst) = table.get(&key) {
            if existing_dst != dst {
                return Err(WdpError::Refusal {
                    reason: format!(
                        "branching detected: input {:?} from state {:?} has multiple destinations: {:?} and {:?}",
                        inp, src, existing_dst, dst
                    ),
                });
            }
        } else {
            table.insert(key, dst);
        }
    }

    Ok(true)
}


// Executable finite evidence; AuthorityEffect: None.
use serde::{Deserialize, Serialize};
use crate::error::WdpError;
use std::collections::{BTreeMap, HashSet, VecDeque};
use crate::genesis_observer::{HistoryMemory, WordTransducer};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum FunctionalClass {
    O1Only,
    O2 { name: String, first: Vec<usize>, second: Vec<usize> },
    OutsideO1,
}

pub fn classify_observer(
    memory: &HistoryMemory,
    profiles: &[String],
    contexts: &[(&str, &WordTransducer)],
) -> Result<FunctionalClass, WdpError> {
    HistoryMemory::new(memory.transitions.clone(), memory.initial)?;
    for (_, rho) in contexts { rho.validate_memory(memory)?; }
    if profiles.len() != memory.transitions.len() {
        return Err(WdpError::InvalidInput { detail: "one profile per memory state is required".into() });
    }
    let mut reached = HashSet::new();
    let mut q = VecDeque::new();
    reached.insert(memory.initial);
    q.push_back(memory.initial);

    while let Some(curr) = q.pop_front() {
        for &target in &memory.transitions[curr] {
            if !reached.contains(&target) {
                reached.insert(target);
                q.push_back(target);
            }
        }
    }

    let reached_profiles: HashSet<&str> = reached.iter().map(|&x| profiles[x].as_str()).collect();
    let o1 = reached_profiles.len() > 1;

    for (name, rho) in contexts {
        let first_out = memory.run(&rho.prefix_words);
        let first = (memory.initial, rho.initial, first_out);
        let mut witnesses = BTreeMap::new();
        witnesses.insert(first, Vec::new());
        let mut queue = VecDeque::new();
        queue.push_back(first);
        let mut images: BTreeMap<String, (String, Vec<usize>)> = BTreeMap::new();

        while let Some(vertex) = queue.pop_front() {
            let (source, control, output) = vertex;
            let word = witnesses.get(&vertex).unwrap().clone();
            let source_prof = profiles[source].clone();
            let final_slice: &[usize] = if control < rho.final_words.len() { &rho.final_words[control] } else { &[] };
            let img_state = memory.run_from(final_slice, output);
            let img_prof = profiles[img_state].clone();

            if let Some((prev_img, prev_word)) = images.get(&source_prof) {
                if *prev_img != img_prof {
                    return Ok(FunctionalClass::O2 {
                        name: (*name).to_string(),
                        first: prev_word.clone(),
                        second: word,
                    });
                }
            } else {
                images.insert(source_prof, (img_prof, word.clone()));
            }

            for d in 0..rho.state_transitions[0].len() {
                let emit_slice = &rho.emit[control][d];
                let next_out = memory.run_from(emit_slice, output);
                let target = (memory.transitions[source][d], rho.state_transitions[control][d], next_out);
                if !witnesses.contains_key(&target) {
                    let mut next_w = word.clone();
                    next_w.push(d);
                    witnesses.insert(target, next_w);
                    queue.push_back(target);
                }
            }
        }
    }

    Ok(if o1 {
        FunctionalClass::O1Only
    } else {
        FunctionalClass::OutsideO1
    })
}


// Executable finite evidence; AuthorityEffect: None.
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, VecDeque};
use crate::error::WdpError;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HistoryMemory {
    pub transitions: Vec<Vec<usize>>,
    pub initial: usize,
}

impl HistoryMemory {
    pub fn new(transitions: Vec<Vec<usize>>, initial: usize) -> Result<Self, WdpError> {
        let n = transitions.len();
        if n == 0 {
            return Err(WdpError::InvalidInput { detail: "Empty state table".into() });
        }
        if initial >= n {
            return Err(WdpError::InvalidInput { detail: "Initial state out of range".into() });
        }
        let alphabet_len = transitions[0].len();
        for row in &transitions {
            if row.len() != alphabet_len {
                return Err(WdpError::InvalidInput { detail: "Ragged transition table".into() });
            }
            for &next in row {
                if next >= n {
                    return Err(WdpError::InvalidInput { detail: "Target state out of range".into() });
                }
            }
        }
        Ok(Self { transitions, initial })
    }

    pub fn run_from(&self, word: &[usize], start: usize) -> usize {
        let mut state = start;
        for &sym in word {
            state = self.transitions[state][sym];
        }
        state
    }

    pub fn run(&self, word: &[usize]) -> usize {
        self.run_from(word, self.initial)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WordTransducer {
    pub state_transitions: Vec<Vec<usize>>,
    pub emit: Vec<Vec<Vec<usize>>>,
    pub initial: usize,
    pub prefix_words: Vec<usize>,
    pub final_words: Vec<Vec<usize>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "type")]
pub enum DescentResult {
    Map { prefix: Vec<usize>, certificate: Vec<Option<usize>> },
    Collision { first: Vec<usize>, second: Vec<usize> },
}

impl WordTransducer {
    pub fn new(
        state_transitions: Vec<Vec<usize>>,
        emit: Vec<Vec<Vec<usize>>>,
        initial: usize,
        prefix_words: Vec<usize>,
        final_words: Vec<Vec<usize>>,
    ) -> Result<Self, WdpError> {
        let n = state_transitions.len();
        if n == 0 || initial >= n {
            return Err(WdpError::InvalidInput { detail: "Invalid state space".into() });
        }
        let k = state_transitions[0].len();
        if state_transitions.iter().any(|row| row.len() != k || row.iter().any(|&s| s >= n))
            || emit.len() != n || emit.iter().any(|row| row.len() != k)
            || final_words.len() != n
            || prefix_words.iter().chain(final_words.iter().flatten()).chain(emit.iter().flatten().flatten()).any(|&s| s >= k)
        {
            return Err(WdpError::InvalidInput { detail: "invalid transducer shape, state target, or output symbol".into() });
        }
        Ok(Self {
            state_transitions,
            emit,
            initial,
            prefix_words,
            final_words,
        })
    }

    pub fn apply(&self, word: &[usize]) -> Vec<usize> {
        let mut state = self.initial;
        let mut out = self.prefix_words.clone();
        for &sym in word {
            let next = self.state_transitions[state][sym];
            let emission = &self.emit[state][sym];
            out.extend_from_slice(emission);
            state = next;
        }
        if state < self.final_words.len() {
            out.extend_from_slice(&self.final_words[state]);
        }
        out
    }

    pub fn validate_memory(&self, memory: &HistoryMemory) -> Result<(), WdpError> {
        HistoryMemory::new(memory.transitions.clone(), memory.initial)?;
        Self::new(self.state_transitions.clone(), self.emit.clone(), self.initial, self.prefix_words.clone(), self.final_words.clone())?;
        if self.state_transitions[0].len() != memory.transitions[0].len() {
            return Err(WdpError::InvalidInput { detail: "transducer and memory alphabets differ".into() });
        }
        Ok(())
    }

    pub fn descent(&self, memory: &HistoryMemory) -> Result<DescentResult, WdpError> {
        self.validate_memory(memory)?;
        let k = self.state_transitions[0].len();
        let first_output = memory.run(&self.prefix_words);
        let first = (memory.initial, self.initial, first_output);

        let mut witnesses = BTreeMap::new();
        witnesses.insert(first, Vec::new());
        let mut queue = VecDeque::new();
        queue.push_back(first);
        let mut images: BTreeMap<usize, (usize, Vec<usize>)> = BTreeMap::new();

        while let Some(vertex) = queue.pop_front() {
            let (source, control, output) = vertex;
            let final_slice: &[usize] = if control < self.final_words.len() { &self.final_words[control] } else { &[] };
            let image = memory.run_from(final_slice, output);
            let word = witnesses.get(&vertex).unwrap().clone();

            if let Some((prev_image, prev_word)) = images.get(&source) {
                if *prev_image != image {
                    return Ok(DescentResult::Collision {
                        first: prev_word.clone(),
                        second: word,
                    });
                }
            } else {
                images.insert(source, (image, word.clone()));
            }

            for d in 0..k {
                let emit_slice = &self.emit[control][d];
                let next_output = memory.run_from(emit_slice, output);
                let next_vertex = (memory.transitions[source][d], self.state_transitions[control][d], next_output);
                if !witnesses.contains_key(&next_vertex) {
                    let mut next_word = word.clone();
                    next_word.push(d);
                    witnesses.insert(next_vertex, next_word);
                    queue.push_back(next_vertex);
                }
            }
        }

        let mut map_tuple = Vec::new();
        for s in 0..memory.transitions.len() {
            map_tuple.push(images.get(&s).map(|(img, _)| *img));
        }

        Ok(DescentResult::Map {
            prefix: self.prefix_words.clone(),
            certificate: map_tuple,
        })
    }
}


// Executable finite evidence; AuthorityEffect: None.
//! # Witnessed Difference Programme (WDP) Finite Witness & Obstruction Calculus
//!
//! Sovereign, hermetic Rust crate implementing exact finite obstruction calculus,
//! discrete rational cochains, Moore behavioral quotients, and Genesis history transducers.
//!
//! In accordance with Anomalon and CODA doctrine:
//! - All computations operate with `AuthorityEffect::None`.
//! - Discrete exactness is guaranteed using `num_rational::BigRational`.
//! - Floating-point representations are rejected by the exact rational firewall.

pub mod cochains;
pub mod difference;
pub mod error;
pub mod foundational_bridges;
pub mod functional_classification;
pub mod genesis_observer;
pub mod obstruction;
pub mod profile_evaluator;
pub mod self_reference;
pub mod semiring;

pub use cochains::{Cochain0, Cochain1, FiniteComplex};
pub use difference::{Carrier, Mark};
pub use error::WdpError;
pub use foundational_bridges::{
    admit_mark, apartness_witness, bool_d0, bool_d1, bool_xor, check_no_authority_effect,
    compute_triangle_mark_differences, empty_inscription, evaluate_report_claim,
    find_rational_l1_minimizer, product_transducer, rational_l1_norm, solve_frustrated_spin_cycle,
    verify_deterministic_retention, verify_flat_locus_curvature, verify_triangle_coboundary_zero,
    AuthorityEffect, EvaluationStatus as BridgeEvaluationStatus, FiniteTransducer, Inscription,
    MathematicalReceipt, MultiplicityDistribution,
};
pub use functional_classification::{classify_observer, FunctionalClass};
pub use genesis_observer::{DescentResult, HistoryMemory, WordTransducer};
pub use obstruction::{solve_exact_potential, DualWitnessCertificate};
pub use profile_evaluator::{EvaluationStatus, Evidence, FiniteProfile};
pub use self_reference::{evaluate_diagonal_fixed_point, SelfReferenceWitness};
pub use semiring::{coarse_grain, CoarseGrainReceipt};


//! Wire adapter only: all Source-25 state admission and transitions use omega_wdp.
use num_bigint::BigInt;
use omega_wdp::genesis_ongoing_adapter::{GenesisOngoingPacket, MarkedTriple};
use omega_wdp::genesis_source_execution::{Source25Change, Source25Run, Source25State};
use omega_wdp::native_future_compression::{generate_bounded_future, BoundedFutureCensus};
use serde::Deserialize;
use serde_json::{json, Value};
use std::io::{self, Read, Write};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct StateWire {
    terms: Vec<String>,
    r: Vec<String>,
    s: Vec<String>,
    filled: Vec<[usize; 3]>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    initial: StateWire,
    changes: Vec<Source25Change>,
}

#[derive(Deserialize)]
enum QueryName {
    #[serde(rename = "bounded_future")]
    BoundedFuture,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct QueryRequest {
    query: QueryName,
}

enum InputRequest {
    Replay(Request),
    Query(QueryName),
}

enum Response {
    Replay(Value),
    Census(BoundedFutureCensus),
}

fn counts(values: Vec<String>) -> Result<Vec<BigInt>, String> {
    values
        .into_iter()
        .map(|text| {
            let n = text.parse::<BigInt>().map_err(|e| e.to_string())?;
            if n.to_string() != text {
                return Err("noncanonical integer".into());
            }
            Ok(n)
        })
        .collect()
}

fn wire(state: &Source25State) -> Value {
    let p = state.packet();
    json!({
        "terms": p.terms, "r": p.r.iter().map(ToString::to_string).collect::<Vec<_>>(),
        "s": p.s.iter().map(ToString::to_string).collect::<Vec<_>>(),
        "filled": p.filled.iter().map(|t| [t.x,t.y,t.z]).collect::<Vec<_>>(),
        "source_size": state.source_size().to_string(),
        "plain_state_cost": state.plain_state_cost().to_string(),
    })
}

fn replay(request: Request) -> Result<Value, String> {
    let input = request.initial;
    let initial = Source25State::try_new(GenesisOngoingPacket {
        terms: input.terms,
        r: counts(input.r)?,
        s: counts(input.s)?,
        filled: input
            .filled
            .into_iter()
            .map(|t| MarkedTriple {
                x: t[0],
                y: t[1],
                z: t[2],
            })
            .collect(),
    })
    .map_err(|e| e.to_string())?;
    let run = Source25Run::replay(initial, &request.changes).map_err(|e| e.to_string())?;
    let (terms, assertions) = run.addition_price();
    Ok(
        json!({"states": run.states().iter().map(wire).collect::<Vec<_>>(),
        "changes": run.changes(), "addition_price": [terms.to_string(),assertions.to_string()]}),
    )
}

/// An exact query is recognised first; anything else is parsed as a replay
/// request, so a malformed replay keeps serde's field-level refusal reason.
fn parse(text: &str) -> Result<InputRequest, String> {
    if let Ok(QueryRequest { query }) = serde_json::from_str::<QueryRequest>(text) {
        return Ok(InputRequest::Query(query));
    }
    serde_json::from_str::<Request>(text)
        .map(InputRequest::Replay)
        .map_err(|e| e.to_string())
}

fn dispatch(text: &str) -> Result<Response, String> {
    match parse(text)? {
        InputRequest::Replay(request) => replay(request).map(Response::Replay),
        InputRequest::Query(QueryName::BoundedFuture) => generate_bounded_future()
            .map(Response::Census)
            .map_err(|e| e.to_string()),
    }
}

fn main() {
    let mut text = String::new();
    let read = io::stdin().take(1_048_577).read_to_string(&mut text);
    let result = if read.is_err() || text.len() > 1_048_576 {
        Err("input unavailable or above one MiB bound".into())
    } else {
        dispatch(&text)
    };
    match result {
        Ok(Response::Replay(run)) => println!(
            "{}",
            json!({"schema":"wdp-source25-native-v1","status":"PASS","authority_effect":"None","run":run})
        ),
        Ok(Response::Census(census)) => {
            let mut output = io::stdout().lock();
            if serde_json::to_writer(&mut output, &census).is_err()
                || output.write_all(b"\n").is_err()
            {
                eprintln!("census output could not be written");
                std::process::exit(2);
            }
        }
        Err(reason) => {
            println!(
                "{}",
                json!({"schema":"wdp-source25-native-v1","status":"REFUSE","authority_effect":"None","reason":reason})
            );
            std::process::exit(2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bounded_query_is_exact_and_replay_shape_stays_available() {
        assert!(matches!(
            parse(r#"{"query":"bounded_future"}"#),
            Ok(InputRequest::Query(QueryName::BoundedFuture))
        ));
        assert!(matches!(
            parse(r#"{"initial":{"terms":[],"r":[],"s":[],"filled":[]},"changes":[]}"#),
            Ok(InputRequest::Replay(_))
        ));
        for text in [
            r#"{}"#,
            r#"{"query":"unknown"}"#,
            r#"{"query":"bounded_future","extra":0}"#,
            r#"{"query":"bounded_future","query":"bounded_future"}"#,
            r#"{"query":"bounded_future","changes":[]}"#,
            r#"{"query":null}"#,
            r#"{"query":["bounded_future"]}"#,
            r#"{"query":"bounded_future"} {}"#,
        ] {
            assert!(parse(text).is_err(), "accepted {text}");
        }
    }

    #[test]
    fn malformed_replay_request_keeps_its_field_reason() {
        let reason = match parse(
            r#"{"initial":{"terms":[],"r":[],"s":[],"filled":[]},"chnages":[]}"#,
        ) {
            Err(reason) => reason,
            Ok(_) => panic!("accepted a misspelled replay field"),
        };
        assert!(reason.contains("unknown field `chnages`"), "{reason}");
    }
}


// Executable finite evidence; AuthorityEffect: None.
//! Exact 1-cochain obstruction and simplicial L1 quotient solver via Sparse Revised Simplex.

use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

use crate::cochains::{Cochain0, Cochain1, FiniteComplex};
use crate::error::WdpError;
use omega_solvers::solver_lp_exact_simplex::solve_weighted_l1_projection;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DualWitnessCertificate {
    pub phi1_value: BigRational,
    pub potential_c0: Cochain0,
    pub residual_c1: Cochain1,
    pub dual_witness_c1: Cochain1,
    pub is_exact: bool,
    pub authority_effect: String,
}

#[derive(Debug, Clone, thiserror::Error, PartialEq, Eq)]
pub enum CertificateVerificationError {
    #[error("Invalid certificate or input: {0}")]
    InvalidInput(String),
    #[error("Missing element: {0}")]
    MissingElement(String),
    #[error(transparent)]
    Functional(#[from] omega_functional::phi1::ExactPhi1CertificateError),
}

fn validate_input(
    complex: &FiniteComplex,
    h: &Cochain1,
    weights: Option<&BTreeMap<(String, String), BigRational>>,
) -> Result<(), CertificateVerificationError> {
    FiniteComplex::new(complex.vertices.clone(), complex.edges.clone())
        .map_err(|e| CertificateVerificationError::InvalidInput(e.to_string()))?;
    let edges: BTreeSet<_> = complex.edges.iter().collect();
    if h.values.keys().collect::<BTreeSet<_>>() != edges {
        return Err(CertificateVerificationError::InvalidInput("cochain must contain every declared edge exactly once".into()));
    }
    if weights.is_some_and(|w| w.keys().collect::<BTreeSet<_>>() != edges) {
        return Err(CertificateVerificationError::InvalidInput("weights must contain every declared edge exactly once".into()));
    }
    Ok(())
}

impl DualWitnessCertificate {
    pub fn verify(
        &self,
        complex: &FiniteComplex,
        h: &Cochain1,
        weights: Option<&BTreeMap<(String, String), BigRational>>,
    ) -> Result<(), CertificateVerificationError> {
        validate_input(complex, h, weights)?;
        let edges: BTreeSet<_> = complex.edges.iter().collect();
        let vertices_set: BTreeSet<_> = complex.vertices.iter().collect();
        if self.potential_c0.values.keys().collect::<BTreeSet<_>>() != vertices_set
            || self.residual_c1.values.keys().collect::<BTreeSet<_>>() != edges
            || self.dual_witness_c1.values.keys().collect::<BTreeSet<_>>() != edges {
            return Err(CertificateVerificationError::InvalidInput("certificate coordinate sets do not match the complex".into()));
        }
        if self.authority_effect != "None" || self.is_exact != self.phi1_value.is_zero() {
            return Err(CertificateVerificationError::InvalidInput("invalid authority effect or exactness flag".into()));
        }
        let vertices: BTreeMap<_, _> = complex
            .vertices
            .iter()
            .enumerate()
            .map(|(i, vertex)| (vertex.clone(), i))
            .collect();
        let alpha = complex
            .vertices
            .iter()
            .map(|vertex| {
                self.potential_c0
                    .get(vertex)
                    .map_err(|_| CertificateVerificationError::MissingElement(vertex.clone()))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mut d0 = Vec::with_capacity(complex.edges.len());
        let mut omega = Vec::with_capacity(complex.edges.len());
        let mut primal_residual = Vec::with_capacity(complex.edges.len());
        let mut dual_witness = Vec::with_capacity(complex.edges.len());
        let mut declared_weights = Vec::with_capacity(complex.edges.len());
        for (u, v) in &complex.edges {
            let from = *vertices
                .get(u)
                .ok_or_else(|| CertificateVerificationError::MissingElement(u.clone()))?;
            let to = *vertices
                .get(v)
                .ok_or_else(|| CertificateVerificationError::MissingElement(v.clone()))?;
            let mut row = vec![BigRational::zero(); vertices.len()];
            if from != to {
                row[from] = -BigRational::one();
                row[to] = BigRational::one();
            }
            let edge = (u.clone(), v.clone());
            d0.push(row);
            omega.push(
                h.values
                    .get(&edge)
                    .cloned()
                    .unwrap_or_else(BigRational::zero),
            );
            primal_residual.push(
                self.residual_c1
                    .values
                    .get(&edge)
                    .cloned()
                    .unwrap_or_else(BigRational::zero),
            );
            dual_witness.push(
                self.dual_witness_c1
                    .values
                    .get(&edge)
                    .cloned()
                    .unwrap_or_else(BigRational::zero),
            );
            declared_weights.push(
                weights
                    .and_then(|w| w.get(&edge))
                    .cloned()
                    .unwrap_or_else(BigRational::one),
            );
        }
        omega_functional::phi1::Phi1Functional::verify_exact_certificate(
            omega_functional::phi1::ExactPhi1Certificate {
                omega,
                d0,
                weights: declared_weights,
                alpha,
                primal_residual,
                dual_witness,
                reported_value: self.phi1_value.clone(),
            },
        )?;
        Ok(())
    }
}

pub fn solve_exact_potential_weighted(
    complex: &FiniteComplex,
    h: &Cochain1,
    edge_weights: Option<&BTreeMap<(String, String), BigRational>>,
) -> Result<DualWitnessCertificate, WdpError> {
    validate_input(complex, h, edge_weights).map_err(|e| WdpError::InvalidInput { detail: e.to_string() })?;
    let k = complex.num_vertices();
    let m = complex.num_edges();
    if k == 0 {
        return Err(WdpError::InvalidInput {
            detail: "Empty complex".into(),
        });
    }

    if m == 0 {
        let potential_c0 = Cochain0 {
            values: complex
                .vertices
                .iter()
                .map(|v| (v.clone(), BigRational::zero()))
                .collect(),
        };
        let cert = DualWitnessCertificate {
            phi1_value: BigRational::zero(),
            potential_c0,
            residual_c1: Cochain1 {
                values: BTreeMap::new(),
            },
            dual_witness_c1: Cochain1 {
                values: BTreeMap::new(),
            },
            is_exact: true,
            authority_effect: "None".to_string(),
        };
        cert.verify(complex, h, edge_weights)
            .map_err(|e| WdpError::InvalidInput {
                detail: format!("Emitted certificate failed self-verification: {e}"),
            })?;
        return Ok(cert);
    }

    let v_idx: BTreeMap<String, usize> = complex
        .vertices
        .iter()
        .enumerate()
        .map(|(i, v)| (v.clone(), i))
        .collect();

    let mut map_rows: Vec<Vec<BigRational>> = Vec::with_capacity(m);
    let mut target: Vec<BigRational> = Vec::with_capacity(m);
    let mut weights: Vec<BigRational> = Vec::with_capacity(m);

    let one = BigRational::one();
    let zero = BigRational::zero();

    for (u, v) in &complex.edges {
        let edge = (u.clone(), v.clone());
        let mut row = vec![zero.clone(); k];
        if u != v {
            let idx_u = *v_idx.get(u).ok_or_else(|| WdpError::InvalidInput {
                detail: format!("unknown vertex {u}"),
            })?;
            let idx_v = *v_idx.get(v).ok_or_else(|| WdpError::InvalidInput {
                detail: format!("unknown vertex {v}"),
            })?;
            row[idx_u] = -one.clone();
            row[idx_v] = one.clone();
        }
        map_rows.push(row);

        let h_val = h.values.get(&edge).cloned().unwrap_or_else(|| zero.clone());
        target.push(h_val);

        let w_val = edge_weights
            .and_then(|w| w.get(&edge))
            .cloned()
            .unwrap_or_else(|| one.clone());
        if !w_val.is_positive() {
            return Err(WdpError::InvalidInput {
                detail: format!("non-positive weight on edge ({u}, {v})"),
            });
        }
        weights.push(w_val);
    }

    let budget = 64 * (m + k) + 1024;
    let solution =
        solve_weighted_l1_projection(&target, &weights, &map_rows, budget).map_err(|e| {
            WdpError::InvalidInput {
                detail: format!("Simplex solver failure: {e}"),
            }
        })?;

    let mut pot_map = BTreeMap::new();
    for (i, v_name) in complex.vertices.iter().enumerate() {
        pot_map.insert(v_name.clone(), solution.coefficients[i].clone());
    }
    let potential_c0 = Cochain0 { values: pot_map };

    let mut res_map = BTreeMap::new();
    for (i, edge) in complex.edges.iter().enumerate() {
        res_map.insert(
            (edge.0.clone(), edge.1.clone()),
            solution.residual[i].clone(),
        );
    }
    let residual_c1 = Cochain1 { values: res_map };

    let mut dual_map = BTreeMap::new();
    for (i, edge) in complex.edges.iter().enumerate() {
        dual_map.insert((edge.0.clone(), edge.1.clone()), solution.dual[i].clone());
    }
    let dual_witness_c1 = Cochain1 { values: dual_map };

    let is_exact = solution.value.is_zero();

    let cert = DualWitnessCertificate {
        phi1_value: solution.value,
        potential_c0,
        residual_c1,
        dual_witness_c1,
        is_exact,
        authority_effect: "None".to_string(),
    };

    cert.verify(complex, h, edge_weights)
        .map_err(|e| WdpError::InvalidInput {
            detail: format!("Emitted certificate failed self-verification: {e}"),
        })?;

    Ok(cert)
}

pub fn solve_exact_potential(
    complex: &FiniteComplex,
    h: &Cochain1,
) -> Result<DualWitnessCertificate, WdpError> {
    solve_exact_potential_weighted(complex, h, None)
}


// Executable finite evidence; AuthorityEffect: None.
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use crate::error::WdpError;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FiniteProfile {
    pub table: BTreeMap<String, bool>,
    pub admitted: BTreeSet<String>,
    pub refused: BTreeSet<String>,
    pub budget: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Evidence {
    pub query: String,
    pub value: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum EvaluationStatus {
    Admitted(bool),
    Refused,
    OutsideDomain,
    BudgetExhausted,
}

impl FiniteProfile {
    pub fn new(
        table: BTreeMap<String, bool>,
        admitted: BTreeSet<String>,
        refused: BTreeSet<String>,
        budget: usize,
    ) -> Result<Self, WdpError> {
        for q in &admitted {
            if !table.contains_key(q) {
                return Err(WdpError::InvalidInput { detail: format!("admitted query {} not in table", q) });
            }
        }
        for q in &refused {
            if !admitted.contains(q) {
                return Err(WdpError::InvalidInput { detail: format!("refused query {} not admitted", q) });
            }
        }
        Ok(Self { table, admitted, refused, budget })
    }

    pub fn evaluate(&self, query: &str, candidates: &[Evidence]) -> EvaluationStatus {
        if !self.table.contains_key(query) {
            return EvaluationStatus::OutsideDomain;
        }
        if self.refused.contains(query) {
            return EvaluationStatus::Refused;
        }
        if !self.admitted.contains(query) {
            return EvaluationStatus::OutsideDomain;
        }
        let matching = candidates.iter().take(self.budget).find(|e| e.query == query);
        match matching {
            Some(ev) => {
                let declared_val = self.table[query];
                EvaluationStatus::Admitted(ev.value == declared_val)
            }
            None => EvaluationStatus::BudgetExhausted,
        }
    }
}


// Executable finite evidence; AuthorityEffect: None.
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SelfReferenceWitness {
    pub index: usize,
    pub fixed_point: bool,
    pub authority_effect: String,
}

pub fn evaluate_diagonal_fixed_point(
    table: &[Vec<bool>],
) -> Option<SelfReferenceWitness> {
    for (i, row) in table.iter().enumerate() {
        if i < row.len() && row[i] {
            return Some(SelfReferenceWitness {
                index: i,
                fixed_point: true,
                authority_effect: "None".into(),
            });
        }
    }
    None
}


// Executable finite evidence; AuthorityEffect: None.
use num_rational::BigRational;
use crate::error::WdpError;
use num_traits::Zero;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CoarseGrainReceipt {
    pub partition_sums: BTreeMap<usize, BigRational>,
    pub total_mass: BigRational,
}

pub fn coarse_grain(
    weights: &[BigRational],
    partition: &[usize],
) -> Result<CoarseGrainReceipt, WdpError> {
    if weights.len() != partition.len() {
        return Err(WdpError::InvalidInput { detail: "one partition label is required per weight".into() });
    }
    let mut sums = BTreeMap::new();
    let mut total = BigRational::zero();
    for (w, &part) in weights.iter().zip(partition.iter()) {
        *sums.entry(part).or_insert_with(BigRational::zero) += w;
        total += w;
    }
    Ok(CoarseGrainReceipt {
        partition_sums: sums,
        total_mass: total,
    })
}


// Executable finite evidence; AuthorityEffect: None.
use serde::{Deserialize, Serialize};
use std::io::{self, Read};
use wdp_finite_witness::genesis_observer::{DescentResult, HistoryMemory, WordTransducer};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    memory_transitions: Vec<Vec<usize>>,
    memory_initial: usize,
    transducer_transitions: Vec<Vec<usize>>,
    transducer_emit: Vec<Vec<Vec<usize>>>,
    transducer_initial: usize,
    prefix_words: Vec<usize>,
    final_words: Vec<Vec<usize>>,
}

#[derive(Serialize)]
struct Response {
    status: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    reason: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    kind: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    prefix: Option<Vec<usize>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    certificate: Option<Vec<Option<usize>>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    collision_first: Option<Vec<usize>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    collision_second: Option<Vec<usize>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    authority_effect: Option<String>,
}

fn main() {
    let mut buffer = String::new();
    if let Err(e) = io::stdin().read_to_string(&mut buffer) {
        let resp = Response {
            status: "REFUSE".into(),
            reason: Some(format!("Failed to read stdin: {}", e)),
            kind: None,
            prefix: None,
            certificate: None,
            collision_first: None,
            collision_second: None,
            authority_effect: None,
        };
        println!("{}", serde_json::to_string(&resp).unwrap());
        return;
    }

    let req: Request = match serde_json::from_str(&buffer) {
        Ok(r) => r,
        Err(e) => {
            let resp = Response {
                status: "REFUSE".into(),
                reason: Some(format!("JSON parse error: {}", e)),
                kind: None,
                prefix: None,
                certificate: None,
                collision_first: None,
                collision_second: None,
                authority_effect: None,
            };
            println!("{}", serde_json::to_string(&resp).unwrap());
            return;
        }
    };

    let memory = match HistoryMemory::new(req.memory_transitions, req.memory_initial) {
        Ok(m) => m,
        Err(e) => {
            let resp = Response {
                status: "REFUSE".into(),
                reason: Some(format!("Memory error: {}", e)),
                kind: None,
                prefix: None,
                certificate: None,
                collision_first: None,
                collision_second: None,
                authority_effect: None,
            };
            println!("{}", serde_json::to_string(&resp).unwrap());
            return;
        }
    };

    let transducer = match WordTransducer::new(
        req.transducer_transitions,
        req.transducer_emit,
        req.transducer_initial,
        req.prefix_words,
        req.final_words,
    ) {
        Ok(t) => t,
        Err(e) => {
            let resp = Response {
                status: "REFUSE".into(),
                reason: Some(format!("Transducer error: {}", e)),
                kind: None,
                prefix: None,
                certificate: None,
                collision_first: None,
                collision_second: None,
                authority_effect: None,
            };
            println!("{}", serde_json::to_string(&resp).unwrap());
            return;
        }
    };

    match transducer.descent(&memory) {
        Ok(DescentResult::Map { prefix, certificate }) => {
            let resp = Response {
                status: "PASS".into(),
                reason: None,
                kind: Some("map".into()),
                prefix: Some(prefix),
                certificate: Some(certificate),
                collision_first: None,
                collision_second: None,
                authority_effect: Some("None".into()),
            };
            println!("{}", serde_json::to_string(&resp).unwrap());
        }
        Ok(DescentResult::Collision { first, second }) => {
            let resp = Response {
                status: "PASS".into(),
                reason: None,
                kind: Some("collision".into()),
                prefix: None,
                certificate: None,
                collision_first: Some(first),
                collision_second: Some(second),
                authority_effect: Some("None".into()),
            };
            println!("{}", serde_json::to_string(&resp).unwrap());
        }
        Err(error) => {
            println!("{}", serde_json::json!({"status": "REFUSE", "reason": error.to_string(), "authority_effect": "None"}));
        }
    }
}


// Executable finite evidence; AuthorityEffect: None.
use num_rational::BigRational;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::io::{self, Read};
use std::str::FromStr;
use wdp_finite_witness::cochains::{Cochain1, FiniteComplex};
use wdp_finite_witness::obstruction::solve_exact_potential;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    vertices: Vec<String>,
    edges: Vec<(String, String)>,
    cochain: BTreeMap<String, String>,
}

#[derive(Serialize, Default)]
struct Response {
    status: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    reason: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    phi1: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    is_exact: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    potential: Option<BTreeMap<String, String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    residual: Option<BTreeMap<String, String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    dual_witness: Option<BTreeMap<String, String>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    authority_effect: Option<String>,
}

fn parse_rational(s: &str) -> Result<BigRational, String> {
    if let Ok(r) = BigRational::from_str(s) {
        return Ok(r);
    }
    if let Some((num_s, den_s)) = s.split_once('/') {
        let num = num_s.trim().parse::<num_bigint::BigInt>().map_err(|e| e.to_string())?;
        let den = den_s.trim().parse::<num_bigint::BigInt>().map_err(|e| e.to_string())?;
        if den == num_bigint::BigInt::from(0) {
            return Err("Division by zero in rational input".to_string());
        }
        return Ok(BigRational::new(num, den));
    }
    let int_val = s.trim().parse::<num_bigint::BigInt>().map_err(|e| e.to_string())?;
    Ok(BigRational::from(int_val))
}

fn main() {
    let mut buffer = String::new();
    if let Err(e) = io::stdin().read_to_string(&mut buffer) {
        let resp = Response {
            status: "REFUSE".into(),
            reason: Some(format!("Failed to read stdin: {}", e)),
            phi1: None,
            is_exact: None,
            potential: None,
            residual: None,
            dual_witness: None,
            authority_effect: None,
        };
        println!("{}", serde_json::to_string(&resp).unwrap());
        return;
    }

    let req: Request = match serde_json::from_str(&buffer) {
        Ok(r) => r,
        Err(e) => {
            let resp = Response {
                status: "REFUSE".into(),
                reason: Some(format!("JSON parse error: {}", e)),
                phi1: None,
                is_exact: None,
                potential: None,
                residual: None,
                dual_witness: None,
                authority_effect: None,
            };
            println!("{}", serde_json::to_string(&resp).unwrap());
            return;
        }
    };

    if req.vertices.iter().any(|vertex| vertex.contains(',')) {
        println!("{}", serde_json::json!({"status": "REFUSE", "reason": "vertex labels containing commas are not supported by this graph wire format"}));
        return;
    }
    let complex = match FiniteComplex::new(req.vertices, req.edges) {
        Ok(c) => c,
        Err(e) => {
            let resp = Response {
                status: "REFUSE".into(),
                reason: Some(format!("Complex error: {}", e)),
                phi1: None,
                is_exact: None,
                potential: None,
                residual: None,
                dual_witness: None,
                authority_effect: None,
            };
            println!("{}", serde_json::to_string(&resp).unwrap());
            return;
        }
    };

    let mut cochain_values = BTreeMap::new();
    for (k, v) in req.cochain {
        let parts: Vec<&str> = k.split(',').collect();
        if parts.len() != 2 {
            let resp = Response {
                status: "REFUSE".into(),
                reason: Some(format!("Invalid edge key: {}", k)),
                phi1: None,
                is_exact: None,
                potential: None,
                residual: None,
                dual_witness: None,
                authority_effect: None,
            };
            println!("{}", serde_json::to_string(&resp).unwrap());
            return;
        }
        let rat = match parse_rational(&v) {
            Ok(r) => r,
            Err(e) => {
                let resp = Response {
                    status: "REFUSE".into(),
                    reason: Some(format!("Invalid rational string '{}': {}", v, e)),
                    phi1: None,
                    is_exact: None,
                    potential: None,
                    residual: None,
                    dual_witness: None,
                    authority_effect: None,
                };
                println!("{}", serde_json::to_string(&resp).unwrap());
                return;
            }
        };
        cochain_values.insert((parts[0].to_string(), parts[1].to_string()), rat);
    }

    let h = Cochain1 { values: cochain_values };
    let cert = match solve_exact_potential(&complex, &h) {
        Ok(c) => c,
        Err(e) => {
            let resp = Response {
                status: "REFUSE".into(),
                reason: Some(format!("Solver error: {}", e)),
                phi1: None,
                is_exact: None,
                potential: None,
                residual: None,
                dual_witness: None,
                authority_effect: None,
            };
            println!("{}", serde_json::to_string(&resp).unwrap());
            return;
        }
    };

    let mut pot_map = BTreeMap::new();
    for (k, v) in cert.potential_c0.values {
        pot_map.insert(k, v.to_string());
    }
    let mut res_map = BTreeMap::new();
    for ((u, v), val) in cert.residual_c1.values {
        res_map.insert(format!("{},{}", u, v), val.to_string());
    }
    let mut dual_map = BTreeMap::new();
    for ((u, v), val) in cert.dual_witness_c1.values {
        dual_map.insert(format!("{},{}", u, v), val.to_string());
    }

    let resp = Response {
        status: "PASS".into(),
        reason: None,
        phi1: Some(cert.phi1_value.to_string()),
        is_exact: Some(cert.is_exact),
        potential: Some(pot_map),
        residual: Some(res_map),
        dual_witness: Some(dual_map),
        authority_effect: Some(cert.authority_effect),
    };
    println!("{}", serde_json::to_string(&resp).unwrap());
}


// Adversarial dual witness stress-testing in pure Rust over BigRational.
// AuthorityEffect: None.

use num_rational::BigRational;
use num_traits::{One, Zero};
use std::collections::BTreeMap;
use wdp_finite_witness::cochains::{Cochain1, FiniteComplex};
use wdp_finite_witness::obstruction::{solve_exact_potential, solve_exact_potential_weighted};

#[test]
fn test_rust_adversarial_cycle_with_chord_simplex_beats_bfs() {
    let complex = FiniteComplex::new(
        vec!["0".into(), "1".into(), "2".into(), "3".into()],
        vec![
            ("0".into(), "1".into()),
            ("1".into(), "2".into()),
            ("2".into(), "3".into()),
            ("3".into(), "0".into()),
            ("1".into(), "3".into()),
        ],
    ).unwrap();

    let mut cochain_map = BTreeMap::new();
    cochain_map.insert(("0".into(), "1".into()), BigRational::one());
    cochain_map.insert(("1".into(), "2".into()), BigRational::one());
    cochain_map.insert(("2".into(), "3".into()), BigRational::one());
    cochain_map.insert(("3".into(), "0".into()), BigRational::one());
    cochain_map.insert(("1".into(), "3".into()), BigRational::zero());
    let h = Cochain1 { values: cochain_map };

    let cert = solve_exact_potential(&complex, &h).expect("solve cycle with chord");

    // Simplex achieves exact global minimum of 4 (BFS would produce 6)
    assert_eq!(cert.phi1_value, BigRational::from_integer(4.into()));
    assert!(!cert.is_exact);

    // Algebraic verification of emitted dual witness:
    cert.verify(&complex, &h, None).expect("5-point verification must pass");

    // Check Kirchhoff divergence directly:
    let mut div_map = BTreeMap::new();
    for v in &complex.vertices {
        div_map.insert(v.clone(), BigRational::zero());
    }
    for (u, v) in &complex.edges {
        let edge = (u.clone(), v.clone());
        let y = cert.dual_witness_c1.values.get(&edge).unwrap();
        *div_map.get_mut(u).unwrap() -= y;
        *div_map.get_mut(v).unwrap() += y;
    }
    for (v, div) in div_map {
        assert!(div.is_zero(), "Divergence at vertex {} was not zero: {}", v, div);
    }
}

#[test]
fn test_rust_adversarial_k4_frustrated_circulation() {
    let complex = FiniteComplex::new(
        vec!["0".into(), "1".into(), "2".into(), "3".into()],
        vec![
            ("0".into(), "1".into()),
            ("0".into(), "2".into()),
            ("0".into(), "3".into()),
            ("1".into(), "2".into()),
            ("1".into(), "3".into()),
            ("2".into(), "3".into()),
        ],
    ).unwrap();

    let mut cochain_map = BTreeMap::new();
    cochain_map.insert(("0".into(), "1".into()), BigRational::one());
    cochain_map.insert(("0".into(), "2".into()), -BigRational::one());
    cochain_map.insert(("0".into(), "3".into()), BigRational::one());
    cochain_map.insert(("1".into(), "2".into()), BigRational::one());
    cochain_map.insert(("1".into(), "3".into()), BigRational::zero());
    cochain_map.insert(("2".into(), "3".into()), -BigRational::one());
    let h = Cochain1 { values: cochain_map };

    let cert = solve_exact_potential(&complex, &h).expect("solve K4");

    // Simplex achieves exact global minimum of 3 (BFS produces 6)
    assert_eq!(cert.phi1_value, BigRational::from_integer(3.into()));
    cert.verify(&complex, &h, None).expect("K4 dual witness passes 5-point verification");
}

#[test]
fn test_rust_adversarial_mobius_ladder_m3() {
    // Mobius Ladder M3 (6 vertices, 9 edges, K_3,3)
    let vertices = vec!["0".into(), "1".into(), "2".into(), "3".into(), "4".into(), "5".into()];
    let edges = vec![
        ("0".into(), "1".into()), ("1".into(), "2".into()), ("2".into(), "3".into()),
        ("3".into(), "4".into()), ("4".into(), "5".into()), ("5".into(), "0".into()),
        ("0".into(), "3".into()), ("1".into(), "4".into()), ("2".into(), "5".into()),
    ];
    let complex = FiniteComplex::new(vertices, edges).unwrap();

    let mut cochain_map = BTreeMap::new();
    cochain_map.insert(("0".into(), "1".into()), BigRational::one());
    cochain_map.insert(("1".into(), "2".into()), BigRational::one());
    cochain_map.insert(("2".into(), "3".into()), BigRational::one());
    cochain_map.insert(("3".into(), "4".into()), BigRational::one());
    cochain_map.insert(("4".into(), "5".into()), BigRational::one());
    cochain_map.insert(("5".into(), "0".into()), BigRational::one());
    cochain_map.insert(("0".into(), "3".into()), BigRational::zero());
    cochain_map.insert(("1".into(), "4".into()), BigRational::zero());
    cochain_map.insert(("2".into(), "5".into()), BigRational::zero());
    let h = Cochain1 { values: cochain_map };

    let cert = solve_exact_potential(&complex, &h).expect("solve M3");

    // Simplex achieves exact global minimum of 6 (BFS produces 9)
    assert_eq!(cert.phi1_value, BigRational::from_integer(6.into()));
    cert.verify(&complex, &h, None).expect("M3 dual witness passes 5-point verification");
}

#[test]
fn test_rust_adversarial_mobius_ladder_m4() {
    // Mobius Ladder M4 (8 vertices, 12 edges)
    let vertices = (0..8).map(|i| i.to_string()).collect::<Vec<_>>();
    let edges = vec![
        ("0".into(), "1".into()), ("1".into(), "2".into()), ("2".into(), "3".into()), ("3".into(), "4".into()),
        ("4".into(), "5".into()), ("5".into(), "6".into()), ("6".into(), "7".into()), ("7".into(), "0".into()),
        ("0".into(), "4".into()), ("1".into(), "5".into()), ("2".into(), "6".into()), ("3".into(), "7".into()),
    ];
    let complex = FiniteComplex::new(vertices, edges).unwrap();

    let mut cochain_map = BTreeMap::new();
    cochain_map.insert(("0".into(), "1".into()), BigRational::from_integer(2.into()));
    cochain_map.insert(("1".into(), "2".into()), -BigRational::one());
    cochain_map.insert(("2".into(), "3".into()), BigRational::from_integer(3.into()));
    cochain_map.insert(("3".into(), "4".into()), BigRational::one());
    cochain_map.insert(("4".into(), "5".into()), -BigRational::from_integer(2.into()));
    cochain_map.insert(("5".into(), "6".into()), BigRational::from_integer(2.into()));
    cochain_map.insert(("6".into(), "7".into()), BigRational::one());
    cochain_map.insert(("7".into(), "0".into()), -BigRational::one());
    cochain_map.insert(("0".into(), "4".into()), BigRational::one());
    cochain_map.insert(("1".into(), "5".into()), -BigRational::one());
    cochain_map.insert(("2".into(), "6".into()), BigRational::from_integer(2.into()));
    cochain_map.insert(("3".into(), "7".into()), BigRational::zero());
    let h = Cochain1 { values: cochain_map };

    let cert = solve_exact_potential(&complex, &h).expect("solve M4");

    // Simplex achieves exact global minimum of 5 (BFS produces 12)
    assert_eq!(cert.phi1_value, BigRational::from_integer(5.into()));
    cert.verify(&complex, &h, None).expect("M4 dual witness passes 5-point verification");
}

#[test]
fn test_rust_weighted_simplex_capacity_conformance() {
    let complex = FiniteComplex::new(
        vec!["0".into(), "1".into(), "2".into(), "3".into()],
        vec![
            ("0".into(), "1".into()),
            ("1".into(), "2".into()),
            ("2".into(), "3".into()),
            ("3".into(), "0".into()),
            ("1".into(), "3".into()),
        ],
    ).unwrap();

    let mut cochain_map = BTreeMap::new();
    cochain_map.insert(("0".into(), "1".into()), BigRational::one());
    cochain_map.insert(("1".into(), "2".into()), BigRational::one());
    cochain_map.insert(("2".into(), "3".into()), BigRational::one());
    cochain_map.insert(("3".into(), "0".into()), BigRational::one());
    cochain_map.insert(("1".into(), "3".into()), BigRational::zero());
    let h = Cochain1 { values: cochain_map };

    let mut weights = BTreeMap::new();
    weights.insert(("0".into(), "1".into()), BigRational::one());
    weights.insert(("1".into(), "2".into()), BigRational::one());
    weights.insert(("2".into(), "3".into()), BigRational::one());
    weights.insert(("3".into(), "0".into()), BigRational::one());
    // Assign heavy weight to chord
    weights.insert(("1".into(), "3".into()), BigRational::from_integer(50.into()));

    let cert = solve_exact_potential_weighted(&complex, &h, Some(&weights)).expect("solve weighted");

    // Optimal weighted cost must remain 4 by assigning residual to unit weight edges
    assert_eq!(cert.phi1_value, BigRational::from_integer(4.into()));
    cert.verify(&complex, &h, Some(&weights)).expect("weighted verification passes");

    // Chord must have zero residual due to high weight
    let chord_r = cert.residual_c1.values.get(&("1".into(), "3".into())).unwrap();
    assert_eq!(chord_r, &BigRational::zero());
}


// Adversarial fuzzing for LP boundary handling, zero division guards, and degenerate cycles in Rust.
// AuthorityEffect: None.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;
use proptest::prelude::*;
use std::collections::BTreeMap;
use std::str::FromStr;
use wdp_finite_witness::cochains::{Cochain1, FiniteComplex};
use wdp_finite_witness::error::WdpError;
use wdp_finite_witness::obstruction::solve_exact_potential;

fn parse_rational_guarded(s: &str) -> Result<BigRational, String> {
    if let Ok(r) = BigRational::from_str(s) {
        return Ok(r);
    }
    if let Some((num_s, den_s)) = s.split_once('/') {
        let num = num_s.trim().parse::<BigInt>().map_err(|e| e.to_string())?;
        let den = den_s.trim().parse::<BigInt>().map_err(|e| e.to_string())?;
        if den.is_zero() {
            return Err("Division by zero in rational input".to_string());
        }
        return Ok(BigRational::new(num, den));
    }
    let int_val = s.trim().parse::<BigInt>().map_err(|e| e.to_string())?;
    Ok(BigRational::from(int_val))
}

#[test]
fn test_rust_zero_division_guard_in_rational_parser() {
    assert!(parse_rational_guarded("1/0").is_err());
    assert!(parse_rational_guarded("-99/0").is_err());
    assert!(parse_rational_guarded("0/0").is_err());
    let err_msg = parse_rational_guarded("5/0").unwrap_err();
    assert!(err_msg.contains("Division by zero"));
}

#[test]
fn test_rust_empty_and_duplicate_complex_guards() {
    // Empty vertices
    let res_empty = FiniteComplex::new(vec![], vec![]);
    assert!(res_empty.is_ok()); // Complex can be created
    let empty_c1 = Cochain1 { values: BTreeMap::new() };
    let res_pot = solve_exact_potential(&res_empty.unwrap(), &empty_c1);
    assert!(matches!(res_pot, Err(WdpError::InvalidInput { .. })));

    // Duplicate vertices
    let res_dup = FiniteComplex::new(vec!["v0".into(), "v0".into()], vec![]);
    assert!(matches!(res_dup, Err(WdpError::InvalidInput { .. })));

    // Edge referencing undeclared vertex
    let res_undeclared = FiniteComplex::new(vec!["v0".into()], vec![("v0".into(), "v_ghost".into())]);
    assert!(matches!(res_undeclared, Err(WdpError::InvalidInput { .. })));
}

#[test]
fn test_rust_degenerate_zero_weight_cycle() {
    // 3-cycle where all edge values are zero
    let complex = FiniteComplex::new(
        vec!["v0".into(), "v1".into(), "v2".into()],
        vec![
            ("v0".into(), "v1".into()),
            ("v1".into(), "v2".into()),
            ("v0".into(), "v2".into()),
        ],
    ).unwrap();

    let mut cochain_map = BTreeMap::new();
    cochain_map.insert(("v0".into(), "v1".into()), BigRational::zero());
    cochain_map.insert(("v1".into(), "v2".into()), BigRational::zero());
    cochain_map.insert(("v0".into(), "v2".into()), BigRational::zero());

    let h = Cochain1 { values: cochain_map };
    let cert = solve_exact_potential(&complex, &h).unwrap();

    assert!(cert.phi1_value.is_zero());
    assert!(cert.is_exact);
    assert_eq!(cert.authority_effect, "None");
}

#[test]
fn test_rust_high_order_rational_arbitrary_precision() {
    // High-order rational numerators and denominators (10^20)
    let big_num = BigInt::from(10).pow(20);
    let big_den = BigInt::from(7).pow(20);
    let r1 = BigRational::new(big_num.clone(), big_den.clone());

    let complex = FiniteComplex::new(
        vec!["v0".into(), "v1".into()],
        vec![("v0".into(), "v1".into())],
    ).unwrap();

    let mut map = BTreeMap::new();
    map.insert(("v0".into(), "v1".into()), r1.clone());
    let h = Cochain1 { values: map };

    let cert = solve_exact_potential(&complex, &h).unwrap();
    // On a single edge (tree), potential unwinding is exact
    assert!(cert.phi1_value.is_zero());
    assert!(cert.is_exact);
    assert_eq!(cert.potential_c0.get("v1").unwrap(), r1);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(50))]

    #[test]
    fn prop_rust_adversarial_disconnected_forest_fuzzing(
        num_components in 2usize..6usize,
        edges_per_comp in 1usize..3usize,
    ) {
        let mut vertices = Vec::new();
        let mut edges = Vec::new();
        let mut cochain_map = BTreeMap::new();

        for c in 0..num_components {
            let v_base = format!("c{}_v0", c);
            vertices.push(v_base.clone());
            for e in 1..=edges_per_comp {
                let v_next = format!("c{}_v{}", c, e);
                vertices.push(v_next.clone());
                edges.push((v_base.clone(), v_next.clone()));
                cochain_map.insert((v_base.clone(), v_next.clone()), BigRational::from_integer(BigInt::from(e)));
            }
        }

        let complex = FiniteComplex::new(vertices, edges).unwrap();
        let h = Cochain1 { values: cochain_map };

        let cert = solve_exact_potential(&complex, &h).unwrap();
        // Since each component is a tree (star graph), the exact potential completely unwinds all edges
        prop_assert!(cert.phi1_value.is_zero(), "Forest of trees must have phi1 == 0");
        prop_assert!(cert.is_exact, "Forest of trees must be exact");
    }
}


use num_rational::BigRational;
use std::collections::{BTreeMap, HashMap};
use wdp_finite_witness::cochains::{Cochain1, FiniteComplex};
use wdp_finite_witness::foundational_bridges::MultiplicityDistribution;
use wdp_finite_witness::genesis_observer::{HistoryMemory, WordTransducer};
use wdp_finite_witness::obstruction::solve_exact_potential;
use wdp_finite_witness::semiring::coarse_grain;

#[test]
fn metadata_and_carrier_are_part_of_the_certificate() {
    let edges = vec![("a".into(), "b".into()), ("b".into(), "a".into())];
    let complex = FiniteComplex::new(vec!["a".into(), "b".into()], edges.clone()).unwrap();
    let h = Cochain1 { values: edges.into_iter().map(|e| (e, BigRational::from_integer(1.into()))).collect() };
    let valid = solve_exact_potential(&complex, &h).unwrap();
    valid.verify(&complex, &h, None).unwrap();
    let mut altered = valid.clone(); altered.is_exact = true;
    assert!(altered.verify(&complex, &h, None).is_err());
    let mut altered = valid.clone(); altered.authority_effect = "Execute".into();
    assert!(altered.verify(&complex, &h, None).is_err());
    let mut altered = valid.clone(); altered.potential_c0.values.insert("extra".into(), BigRational::from_integer(0.into()));
    assert!(altered.verify(&complex, &h, None).is_err());
    let mut altered = valid.clone(); altered.dual_witness_c1.values.clear();
    assert!(altered.verify(&complex, &h, None).is_err());
    let missing = Cochain1 { values: BTreeMap::new() };
    assert!(solve_exact_potential(&complex, &missing).is_err());
    assert!(FiniteComplex::new(vec!["a".into(), "b".into()], vec![("a".into(), "b".into()); 2]).is_err());
}

#[test]
fn partition_shape_and_multiplicity_overflow_refuse() {
    let weights = vec![BigRational::from_integer(1.into()), BigRational::from_integer(2.into())];
    assert!(coarse_grain(&weights, &[0]).is_err());
    assert!(coarse_grain(&weights[..1], &[0, 1]).is_err());
    assert!(coarse_grain(&[], &[]).is_ok());
    assert!(MultiplicityDistribution::from_counts(HashMap::from([("a".into(), u64::MAX), ("b".into(), 2)])).is_err());
}

#[test]
fn transducer_tables_and_alphabets_are_admitted_before_traversal() {
    assert!(WordTransducer::new(vec![vec![0]], vec![], 0, vec![], vec![vec![]]).is_err());
    assert!(WordTransducer::new(vec![vec![1]], vec![vec![vec![]]], 0, vec![], vec![vec![]]).is_err());
    assert!(WordTransducer::new(vec![vec![0]], vec![vec![vec![1]]], 0, vec![], vec![vec![]]).is_err());
    assert!(WordTransducer::new(vec![vec![0]], vec![vec![vec![]]], 0, vec![1], vec![vec![]]).is_err());
    assert!(WordTransducer::new(vec![vec![0]], vec![vec![vec![]]], 0, vec![], vec![]).is_err());
    let t = WordTransducer::new(vec![vec![0]], vec![vec![vec![0]]], 0, vec![], vec![vec![]]).unwrap();
    let memory = HistoryMemory::new(vec![vec![0, 0]], 0).unwrap();
    assert!(t.descent(&memory).is_err());
}


// Executable finite evidence; AuthorityEffect: None.
//! Integration tests for the 11 WDP foundational bridges in Rust.

use std::collections::HashMap;
use num_rational::BigRational;
use num_traits::Zero;

use wdp_finite_witness::foundational_bridges::*;

#[test]
fn test_bridge_1_inscription_and_marks() {
    let e = empty_inscription();
    assert_eq!(e.depth, 0);
    assert_eq!(admit_mark(e), "mark_0");

    let n1 = e.nest();
    assert_eq!(n1.depth, 1);
    assert_eq!(admit_mark(n1), "mark_1");

    let n2 = n1.nest();
    assert_eq!(n2.depth, 2);
    assert_eq!(admit_mark(n2), "mark_2");

    let diff = apartness_witness(e, n1);
    assert!(diff.is_ok());
    assert_eq!(diff.unwrap(), true);

    let same = apartness_witness(n1, Inscription::new(1));
    assert!(same.is_err());
}

#[test]
fn test_bridge_2_marks_to_cochains() {
    assert_eq!(bool_xor(true, true), false);
    assert_eq!(bool_xor(true, false), true);
    assert_eq!(bool_xor(false, true), true);
    assert_eq!(bool_xor(false, false), false);

    let f = |node: &str| match node {
        "A" => true,
        "B" => false,
        "C" => true,
        _ => false,
    };

    assert_eq!(bool_d0(f, "A", "B"), true);
    assert_eq!(bool_d0(f, "A", "C"), false);
    assert_eq!(bool_d0(f, "B", "C"), true);

    let v1 = verify_triangle_coboundary_zero(f, "A", "B", "C");
    assert!(v1.is_ok());
    assert_eq!(v1.unwrap(), true);
}

#[test]
fn test_bridge_3_genesis_histories_to_observers() {
    let t1 = FiniteTransducer::new(2, 2, vec![vec![0, 1], vec![1, 0]]).unwrap();
    assert_eq!(t1.step(0, 0).unwrap(), 0);
    assert_eq!(t1.step(0, 1).unwrap(), 1);
    assert_eq!(t1.step(1, 1).unwrap(), 0);

    let t2 = FiniteTransducer::new(2, 1, vec![vec![1], vec![0]]).unwrap();
    let prod = product_transducer(&t1, &t2).unwrap();
    assert_eq!(prod.num_states, 4);
    assert_eq!(prod.num_inputs, 2);
}

#[test]
fn test_bridge_4_multiplicity_and_probability() {
    let mut counts = HashMap::new();
    counts.insert("heads".to_string(), 3);
    counts.insert("tails".to_string(), 7);

    let dist = MultiplicityDistribution::from_counts(counts).unwrap();
    assert_eq!(dist.total, 10);
    assert_eq!(dist.probability("heads"), BigRational::new(3.into(), 10.into()));
    assert_eq!(dist.probability("tails"), BigRational::new(7.into(), 10.into()));
    assert_eq!(dist.probability("edge"), BigRational::zero());

    let union_prob = dist.disjoint_union_probability(&["heads", "tails"]).unwrap();
    assert_eq!(union_prob, BigRational::from_integer(1.into()));

    let dup = dist.disjoint_union_probability(&["heads", "heads"]);
    assert!(dup.is_err());
}

#[test]
fn test_bridge_5_evaluation_status() {
    assert_eq!(
        evaluate_report_claim(false, true),
        EvaluationStatus::OutsideProfile
    );
    assert_eq!(
        evaluate_report_claim(true, true),
        EvaluationStatus::Accept
    );
    assert_eq!(
        evaluate_report_claim(true, false),
        EvaluationStatus::Reject
    );
}

#[test]
fn test_bridge_6_authority_effect_firewall() {
    let good_receipt = MathematicalReceipt {
        receipt_id: "rcpt_001".to_string(),
        claim_id: "claim_A".to_string(),
        verified: true,
        authority_effect: AuthorityEffect::None,
    };
    assert!(check_no_authority_effect(&good_receipt).is_ok());

    let bad_receipt = MathematicalReceipt {
        receipt_id: "rcpt_002".to_string(),
        claim_id: "claim_B".to_string(),
        verified: true,
        authority_effect: AuthorityEffect::MintsAuthority,
    };
    assert!(check_no_authority_effect(&bad_receipt).is_err());
}

#[test]
fn test_bridge_7_triangle_parity() {
    let (d_ab, d_bc, d_ac, parity) = compute_triangle_mark_differences(("mark_0", "mark_1", "mark_2"));
    assert!(d_ab);
    assert!(d_bc);
    assert!(d_ac);
    assert_eq!(parity, true);

    let (_, _, _, deg_parity) = compute_triangle_mark_differences(("mark_0", "mark_0", "mark_1"));
    assert_eq!(deg_parity, false);
}

#[test]
fn test_bridge_8_rational_l1_minimizer() {
    let p1 = vec![BigRational::from_integer(1.into()), BigRational::from_integer(2.into())];
    let p2 = vec![BigRational::new(1.into(), 2.into()), BigRational::new(1.into(), 2.into())];
    let p3 = vec![BigRational::from_integer(3.into()), BigRational::from_integer(0.into())];

    let (best_pt, best_val) = find_rational_l1_minimizer(&[p1, p2.clone(), p3]).unwrap();
    assert_eq!(best_pt, p2);
    assert_eq!(best_val, BigRational::from_integer(1.into()));

    let empty: Vec<Vec<BigRational>> = vec![];
    assert!(find_rational_l1_minimizer(&empty).is_err());
}

#[test]
fn test_bridge_9_flat_locus_curvature() {
    let d_flat = vec![
        vec![BigRational::zero(), BigRational::from_integer(1.into())],
        vec![BigRational::zero(), BigRational::zero()],
    ];
    assert!(verify_flat_locus_curvature(&d_flat).is_ok());

    let d_nonflat = vec![
        vec![BigRational::zero(), BigRational::from_integer(1.into())],
        vec![BigRational::from_integer(1.into()), BigRational::zero()],
    ];
    assert!(verify_flat_locus_curvature(&d_nonflat).is_err());
}

#[test]
fn test_bridge_10_frustrated_spin_cycle() {
    let res_odd = solve_frustrated_spin_cycle(3);
    assert!(res_odd.is_err());

    let res_even = solve_frustrated_spin_cycle(4);
    assert!(res_even.is_ok());
    let sol = res_even.unwrap();
    assert_eq!(sol.len(), 4);
    assert_eq!(sol.get("s_0").copied(), Some(false));
    assert_eq!(sol.get("s_1").copied(), Some(true));
}

#[test]
fn test_bridge_11_deterministic_retention() {
    let det_transitions = vec![
        ("s0", "0", "s0"),
        ("s0", "1", "s1"),
        ("s1", "0", "s0"),
        ("s1", "1", "s1"),
    ];
    assert!(verify_deterministic_retention(&det_transitions).is_ok());

    let non_det_transitions = vec![
        ("s0", "0", "s0"),
        ("s0", "0", "s1"),
    ];
    assert!(verify_deterministic_retention(&non_det_transitions).is_err());
}


// Property-based testing for randomized cycle topologies over exact rationals.
// AuthorityEffect: None.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::Zero;
use proptest::prelude::*;
use std::collections::BTreeMap;
use wdp_finite_witness::cochains::{Cochain0, Cochain1, FiniteComplex};
use wdp_finite_witness::obstruction::solve_exact_potential;

prop_compose! {
    fn rational_strategy()(num in -1000i64..1000i64, den in 1i64..1000i64) -> BigRational {
        BigRational::new(BigInt::from(num), BigInt::from(den))
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(50))]

    #[test]
    fn prop_coboundary_nilpotency_random_cycle(
        cycle_len in 3usize..8usize,
        potentials in proptest::collection::vec(rational_strategy(), 3..8),
    ) {
        let n = cycle_len;
        let vertices: Vec<String> = (0..n).map(|i| format!("v{}", i)).collect();
        let mut edges = Vec::new();
        for i in 0..n {
            edges.push((format!("v{}", i), format!("v{}", (i + 1) % n)));
        }
        let complex = FiniteComplex::new(vertices.clone(), edges).unwrap();

        let mut pot_map = BTreeMap::new();
        for (i, v) in vertices.iter().enumerate() {
            let val = potentials.get(i).cloned().unwrap_or_else(BigRational::zero);
            pot_map.insert(v.clone(), val);
        }
        let c0 = Cochain0 { values: pot_map };

        // Coboundary d0
        let d0_c0 = complex.coboundary_0(&c0).unwrap();

        // 1-Cochain coboundary along any 2-cell (or cycle triangle)
        // If we compute the cycle sum of d0_c0, it must telescopingly vanish:
        let mut cycle_sum = BigRational::zero();
        for i in 0..n {
            let u = format!("v{}", i);
            let v = format!("v{}", (i + 1) % n);
            let edge_val = d0_c0.values.get(&(u, v)).unwrap();
            cycle_sum += edge_val;
        }
        prop_assert!(cycle_sum.is_zero(), "Telescoping sum of exact coboundary along a cycle must be zero");
    }

    #[test]
    fn prop_obstruction_gauge_invariance(
        cycle_len in 3usize..7usize,
        edge_vals in proptest::collection::vec(rational_strategy(), 3..7),
        gauge_vals in proptest::collection::vec(rational_strategy(), 3..7),
    ) {
        let n = cycle_len;
        let vertices: Vec<String> = (0..n).map(|i| format!("v{}", i)).collect();
        let mut edges = Vec::new();
        for i in 0..n {
            edges.push((format!("v{}", i), format!("v{}", (i + 1) % n)));
        }
        let complex = FiniteComplex::new(vertices.clone(), edges.clone()).unwrap();

        let mut c1_map = BTreeMap::new();
        for (i, e) in edges.iter().enumerate() {
            let val = edge_vals.get(i).cloned().unwrap_or_else(BigRational::zero);
            c1_map.insert((e.0.clone(), e.1.clone()), val);
        }
        let c1_base = Cochain1 { values: c1_map.clone() };

        let mut pot_map = BTreeMap::new();
        for (i, v) in vertices.iter().enumerate() {
            let val = gauge_vals.get(i).cloned().unwrap_or_else(BigRational::zero);
            pot_map.insert(v.clone(), val);
        }
        let gauge_c0 = Cochain0 { values: pot_map };
        let d0_gauge = complex.coboundary_0(&gauge_c0).unwrap();

        let mut c1_gauged_map = BTreeMap::new();
        for e in &edges {
            let base_val = c1_map.get(&(e.0.clone(), e.1.clone())).cloned().unwrap_or_else(BigRational::zero);
            let g_val = d0_gauge.values.get(&(e.0.clone(), e.1.clone())).cloned().unwrap_or_else(BigRational::zero);
            c1_gauged_map.insert((e.0.clone(), e.1.clone()), base_val + g_val);
        }
        let c1_gauged = Cochain1 { values: c1_gauged_map };

        let cert_base = solve_exact_potential(&complex, &c1_base).unwrap();
        let cert_gauged = solve_exact_potential(&complex, &c1_gauged).unwrap();

        prop_assert!(cert_base.phi1_value >= BigRational::zero(), "Quotient norm phi1 must be non-negative");
        prop_assert!(cert_gauged.phi1_value >= BigRational::zero(), "Quotient norm phi1 must be non-negative");
        prop_assert_eq!(cert_base.phi1_value, cert_gauged.phi1_value, "Quotient norm phi1 is gauge invariant under exact additions");
        prop_assert_eq!(cert_base.is_exact, cert_gauged.is_exact, "Exactness status must match under gauge transformations");
    }
}


// Executable finite evidence; AuthorityEffect: None.
use num_rational::BigRational;
use num_traits::Zero;
use std::collections::{BTreeMap, BTreeSet};
use wdp_finite_witness::cochains::{Cochain0, Cochain1, FiniteComplex};
use wdp_finite_witness::difference::Carrier;
use wdp_finite_witness::functional_classification::{classify_observer, FunctionalClass};
use wdp_finite_witness::genesis_observer::{DescentResult, HistoryMemory, WordTransducer};
use wdp_finite_witness::obstruction::solve_exact_potential;
use wdp_finite_witness::profile_evaluator::{EvaluationStatus, Evidence, FiniteProfile};
use wdp_finite_witness::self_reference::evaluate_diagonal_fixed_point;
use wdp_finite_witness::semiring::coarse_grain;

fn make_prefix_transducer() -> WordTransducer {
    WordTransducer::new(
        vec![vec![0, 0]],
        vec![vec![vec![0], vec![1]]],
        0,
        vec![1],
        vec![vec![]],
    ).expect("valid transducer")
}

#[test]
fn test_carrier_primitive_difference() {
    let c1 = Carrier::new(vec!["mark_a".into(), "mark_b".into()]).expect("valid carrier");
    let c2 = Carrier::new(vec!["mark_b".into(), "mark_c".into()]).expect("valid carrier");
    assert_eq!(c1.size(), 2);
    assert!(c1.contains("mark_a"));
    assert!(!c1.contains("mark_c"));
    let diff = c1.difference(&c2);
    assert_eq!(diff.len(), 1);
    assert!(diff.contains(&wdp_finite_witness::difference::Mark("mark_a".into())));
}

#[test]
fn test_cochain_coboundary_and_boundary() {
    let vertices = vec!["v0".into(), "v1".into(), "v2".into()];
    let edges = vec![
        ("v0".into(), "v1".into()),
        ("v1".into(), "v2".into()),
        ("v0".into(), "v2".into()),
    ];
    let complex = FiniteComplex::new(vertices, edges).expect("valid complex");

    let mut pot_values = BTreeMap::new();
    pot_values.insert("v0".into(), BigRational::zero());
    pot_values.insert("v1".into(), BigRational::from_integer(1.into()));
    pot_values.insert("v2".into(), BigRational::from_integer(3.into()));
    let c0 = Cochain0 { values: pot_values };

    let d0_c0 = complex.coboundary_0(&c0).expect("coboundary success");
    assert_eq!(d0_c0.values.get(&("v0".into(), "v1".into())), Some(&BigRational::from_integer(1.into())));
    assert_eq!(d0_c0.values.get(&("v1".into(), "v2".into())), Some(&BigRational::from_integer(2.into())));
    assert_eq!(d0_c0.values.get(&("v0".into(), "v2".into())), Some(&BigRational::from_integer(3.into())));

    // The boundary of an oriented cycle is identically zero
    let mut cycle_values = BTreeMap::new();
    cycle_values.insert(("v0".into(), "v1".into()), BigRational::from_integer(1.into()));
    cycle_values.insert(("v1".into(), "v2".into()), BigRational::from_integer(1.into()));
    cycle_values.insert(("v0".into(), "v2".into()), BigRational::from_integer((-1).into()));
    let c1_cycle = Cochain1 { values: cycle_values };

    let boundary_cycle = complex.boundary_1(&c1_cycle).expect("boundary success");
    for v in &complex.vertices {
        let val = boundary_cycle.get(v).expect("vertex present");
        assert!(val.is_zero(), "boundary of oriented 1-cycle must be zero at vertex {}", v);
    }
}

#[test]
fn test_exact_potential_and_obstruction() {
    let vertices = vec!["v0".into(), "v1".into(), "v2".into()];
    let edges = vec![
        ("v0".into(), "v1".into()),
        ("v1".into(), "v2".into()),
        ("v0".into(), "v2".into()),
    ];
    let complex = FiniteComplex::new(vertices, edges).expect("valid complex");

    // Case 1: Exact 1-cochain (cycle holonomy is zero)
    let mut exact_values = BTreeMap::new();
    exact_values.insert(("v0".into(), "v1".into()), BigRational::from_integer(1.into()));
    exact_values.insert(("v1".into(), "v2".into()), BigRational::from_integer(2.into()));
    exact_values.insert(("v0".into(), "v2".into()), BigRational::from_integer(3.into()));
    let h_exact = Cochain1 { values: exact_values };

    let cert_exact = solve_exact_potential(&complex, &h_exact).expect("solve exact");
    assert!(cert_exact.is_exact);
    assert_eq!(cert_exact.phi1_value, BigRational::zero());
    assert_eq!(cert_exact.authority_effect, "None");

    // Case 2: Obstructed 1-cochain (non-zero holonomy around triangle)
    let mut obst_values = BTreeMap::new();
    obst_values.insert(("v0".into(), "v1".into()), BigRational::from_integer(1.into()));
    obst_values.insert(("v1".into(), "v2".into()), BigRational::from_integer(1.into()));
    obst_values.insert(("v0".into(), "v2".into()), BigRational::zero());
    let h_obst = Cochain1 { values: obst_values };

    let cert_obst = solve_exact_potential(&complex, &h_obst).expect("solve obstructed");
    assert!(!cert_obst.is_exact);
    assert!(cert_obst.phi1_value > BigRational::zero());
    assert_eq!(cert_obst.authority_effect, "None");
}

#[test]
fn test_genesis_observer_descent_map() {
    let memory = HistoryMemory::new(vec![vec![0, 1], vec![1, 0]], 0).expect("valid memory");
    let rho = make_prefix_transducer();

    let descent = rho.descent(&memory).expect("admitted transducer and memory");
    match descent {
        DescentResult::Map { prefix, .. } => {
            assert_eq!(prefix, vec![1]);
        }
        DescentResult::Collision { .. } => {
            panic!("expected map result");
        }
    }
}

#[test]
fn test_genesis_observer_descent_collision() {
    let memory = HistoryMemory::new(vec![vec![0, 1], vec![0, 1]], 0).expect("valid memory");
    let rho = make_prefix_transducer();

    let descent = rho.descent(&memory).expect("admitted transducer and memory");
    match descent {
        DescentResult::Collision { first, second } => {
            assert_eq!(memory.run(&first), memory.run(&second));
            assert_ne!(memory.run(&rho.apply(&first)), memory.run(&rho.apply(&second)));
        }
        DescentResult::Map { .. } => {
            panic!("expected collision result");
        }
    }
}

#[test]
fn test_profile_evaluator_ch20() {
    let mut table = BTreeMap::new();
    table.insert("query_a".into(), true);
    table.insert("query_b".into(), false);

    let mut admitted = BTreeSet::new();
    admitted.insert("query_a".into());
    admitted.insert("query_b".into());

    let mut refused = BTreeSet::new();
    refused.insert("query_b".into());

    let profile = FiniteProfile::new(table, admitted, refused, 2).expect("valid profile");

    let ev_match = vec![Evidence { query: "query_a".into(), value: true }];
    assert_eq!(profile.evaluate("query_a", &ev_match), EvaluationStatus::Admitted(true));

    let ev_mismatch = vec![Evidence { query: "query_a".into(), value: false }];
    assert_eq!(profile.evaluate("query_a", &ev_mismatch), EvaluationStatus::Admitted(false));

    assert_eq!(profile.evaluate("query_b", &ev_match), EvaluationStatus::Refused);
    assert_eq!(profile.evaluate("undeclared", &ev_match), EvaluationStatus::OutsideDomain);
}

#[test]
fn test_functional_classification_trichotomy() {
    let rho = make_prefix_transducer();
    let parity = HistoryMemory::new(vec![vec![0, 1], vec![1, 0]], 0).expect("valid memory");
    let profiles_ab = vec!["a".to_string(), "b".to_string()];
    let profiles_aa = vec!["a".to_string(), "a".to_string()];

    let class_o1 = classify_observer(&parity, &profiles_ab, &[("prefix", &rho)]).expect("admitted profiles");
    assert_eq!(class_o1, FunctionalClass::O1Only);

    let class_outside = classify_observer(&parity, &profiles_aa, &[("prefix", &rho)]).expect("admitted profiles");
    assert_eq!(class_outside, FunctionalClass::OutsideO1);

    let last = HistoryMemory::new(vec![vec![0, 1], vec![0, 1]], 0).expect("valid memory");
    let class_o2 = classify_observer(&last, &profiles_ab, &[("prefix", &rho)]).expect("admitted profiles");
    match class_o2 {
        FunctionalClass::O2 { name, first, second } => {
            assert_eq!(name, "prefix");
            assert_eq!(last.run(&first), last.run(&second));
            assert_ne!(last.run(&rho.apply(&first)), last.run(&rho.apply(&second)));
        }
        _ => panic!("expected O2 classification"),
    }
}

#[test]
fn test_self_reference_diagonal() {
    let table = vec![
        vec![true, false],
        vec![false, false],
    ];
    let witness = evaluate_diagonal_fixed_point(&table);
    assert!(witness.is_some());
    let w = witness.unwrap();
    assert_eq!(w.index, 0);
    assert!(w.fixed_point);
    assert_eq!(w.authority_effect, "None");
}

#[test]
fn test_semiring_coarse_graining() {
    let weights = vec![
        BigRational::from_integer(1.into()),
        BigRational::from_integer(2.into()),
        BigRational::from_integer(3.into()),
    ];
    let partition = vec![0, 0, 1];
    let receipt = coarse_grain(&weights, &partition).expect("matching partition");
    assert_eq!(receipt.partition_sums.get(&0), Some(&BigRational::from_integer(3.into())));
    assert_eq!(receipt.partition_sums.get(&1), Some(&BigRational::from_integer(3.into())));
    assert_eq!(receipt.total_mass, BigRational::from_integer(6.into()));
}


