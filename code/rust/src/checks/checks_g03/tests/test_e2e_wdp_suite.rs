//! End-to-end suite over the WDP artifacts: small exact models defined in this file
//! (Trotter response matrix on a 4-site Fock space, budget compensation arithmetic, a
//! data/form/instance world and its projection, a five-gate schedule, formal differences of
//! multisets, a sesquilinear pairing over Gaussian integers, cochains on the tetrahedron,
//! 2x2 transport composition) and census checks of dag/derivation_dag.json, its receipts,
//! the tripartite audit and the gap catalogue.
//!
//! The models are test fixtures: a pass shows that each model has the stated property on
//! the stated inputs and that the census numbers are the current ones. It does not relate
//! the models to the Lean modules their feature names mention.
//!
//! Against the Python original (155 tests): tests that compared a literal with itself, or
//! restated a count without running anything, are not carried; they are listed at the end
//! of this file. Refusals of a binary-approximation or string argument are not carried
//! (ruled out by the types). The models that used binary approximations there (complex
//! pairing, transport matrices, the equilateral deficit) are exact here: Gaussian integers,
//! rationals, and the deficit in units of pi/3. The last step of scenario 6 ran a Python
//! script of the education package in-process and is not carried.

use checks_g03::pyjson::J;
use checks_g03::source::Source;
use checks_g03::textscan::{forbidden_term, FORBIDDEN_PHRASES};
use codex_check_common::sha256_hex;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeSet, HashMap, VecDeque};
use std::sync::OnceLock;

type Rat = BigRational;
type Mat = Vec<Vec<Rat>>;

fn r(a: i64, b: i64) -> Rat {
    Rat::new(BigInt::from(a), BigInt::from(b))
}
fn big(a: &str, b: &str) -> Rat {
    Rat::new(a.parse().unwrap(), b.parse().unwrap())
}

// ---------------------------------------------------------------------------
// Exact rational linear algebra and the Trotter response model (F01/F02)
// ---------------------------------------------------------------------------

fn rat_zero(rows: usize, cols: usize) -> Mat {
    vec![vec![Rat::zero(); cols]; rows]
}
fn rat_eye(n: usize) -> Mat {
    let mut m = rat_zero(n, n);
    for (i, row) in m.iter_mut().enumerate() {
        row[i] = Rat::one();
    }
    m
}
fn rat_add(a: &Mat, b: &Mat) -> Mat {
    a.iter().zip(b).map(|(x, y)| x.iter().zip(y).map(|(p, q)| p + q).collect()).collect()
}
fn rat_smul(s: &Rat, a: &Mat) -> Mat {
    a.iter().map(|row| row.iter().map(|x| s * x).collect()).collect()
}
fn rat_mul(a: &Mat, b: &Mat) -> Mat {
    let mut res = rat_zero(a.len(), b[0].len());
    for i in 0..a.len() {
        for k in 0..b.len() {
            if !a[i][k].is_zero() {
                for j in 0..b[0].len() {
                    if !b[k][j].is_zero() {
                        res[i][j] += &a[i][k] * &b[k][j];
                    }
                }
            }
        }
    }
    res
}
fn rat_trace(a: &Mat) -> Rat {
    (0..a.len()).fold(Rat::zero(), |acc, i| acc + &a[i][i])
}
fn rat_pow(x: &Rat, n: usize) -> Rat {
    (0..n).fold(Rat::one(), |acc, _| acc * x)
}

/// Characteristic polynomial coefficients [c0, ..., cn], p(lam) = sum c_k lam^k
/// (Faddeev-LeVerrier).
fn charpoly_faddeev_leverrier(a: &Mat) -> Vec<Rat> {
    let n = a.len();
    let mut m = rat_eye(n);
    let mut coeffs = vec![Rat::zero(); n + 1];
    coeffs[n] = Rat::one();
    for k in 1..=n {
        let am = rat_mul(a, &m);
        let ck = -rat_trace(&am) / r(k as i64, 1);
        if k < n {
            m = rat_add(&am, &rat_smul(&ck, &rat_eye(n)));
        }
        coeffs[n - k] = ck;
    }
    coeffs
}

fn eval_poly(coeffs: &[Rat], x: &Rat) -> Rat {
    coeffs.iter().rev().fold(Rat::zero(), |acc, c| acc * x + c)
}

fn trotter_closed_form_m1(x: &Rat) -> Result<Rat, String> {
    if x == &r(-2, 1) {
        return Err("Singular coupling at r = -2".into());
    }
    Ok(-rat_pow(x, 4) / (r(4, 1) * (x + r(2, 1)) * (x * x + r(4, 1) * x + r(8, 1))))
}

fn trotter_closed_form_m2(x: &Rat) -> Result<Rat, String> {
    let p = |n: usize| rat_pow(x, n);
    let num = p(4) * (p(3) + r(8, 1) * p(2) + r(32, 1) * x + r(32, 1));
    let den = r(4, 1)
        * (p(6) + r(16, 1) * p(5) + r(128, 1) * p(4) + r(512, 1) * p(3) + r(1280, 1) * p(2) + r(2048, 1) * x + r(2048, 1));
    if den.is_zero() {
        return Err("Singular coupling in M=2 denominator".into());
    }
    Ok(-num / den)
}

/// Staggered sources a_x, bond operators P_x and number operators n_x on the 16-dimensional
/// Fock space of four fermionic sites (Jordan-Wigner signs).
fn car_fock_operators() -> (Vec<Mat>, Vec<Mat>, Vec<Mat>) {
    let dim = 16usize;
    let mut c = vec![rat_zero(dim, dim); 4];
    let mut c_dag = vec![rat_zero(dim, dim); 4];
    for x in 0..4 {
        for s in 0..dim {
            let sign = if (0..x).filter(|y| (s >> y) & 1 == 1).count() % 2 == 0 { 1 } else { -1 };
            if (s >> x) & 1 == 1 {
                c[x][s & !(1 << x)][s] = r(sign, 1);
            } else {
                c_dag[x][s | (1 << x)][s] = r(sign, 1);
            }
        }
    }
    let n: Vec<Mat> = (0..4).map(|x| rat_mul(&c_dag[x], &c[x])).collect();
    let mut a = Vec::new();
    for (x, nx) in n.iter().enumerate() {
        let sign = if x % 2 == 0 { 1 } else { -1 };
        let mut ax = rat_zero(dim, dim);
        for i in 0..dim {
            for j in 0..dim {
                let half = if i == j { r(1, 2) } else { Rat::zero() };
                ax[i][j] = r(sign, 1) * (&nx[i][j] - half);
            }
        }
        a.push(ax);
    }
    let mut p = Vec::new();
    for x in 0..4 {
        let y = (x + 1) % 4;
        let hop = rat_add(&rat_mul(&c_dag[x], &c[y]), &rat_mul(&c_dag[y], &c[x]));
        let dens = rat_add(&n[x], &n[y]);
        let prod = rat_mul(&n[x], &n[y]);
        let mut px = rat_zero(dim, dim);
        for i in 0..dim {
            for j in 0..dim {
                px[i][j] = r(1, 2) * (&dens[i][j] - r(2, 1) * &prod[i][j] + &hop[i][j]);
            }
        }
        p.push(px);
    }
    (a, p, n)
}

struct Trotter {
    dim: usize,
    x0: Rat,
    matrix: Mat,
    rayleigh_stag: Rat,
}

fn build_trotter_response_matrix(m: i64, coupling: &Rat) -> Result<Trotter, String> {
    if m < 1 {
        return Err("M must be a positive integer >= 1".into());
    }
    if coupling == &r(-m, 1) {
        return Err(format!("Singular Trotter coupling r = -M for M={m}"));
    }
    let (a, p, _) = car_fock_operators();
    let dim = 16;
    let r_m = coupling / r(m, 1);
    let q = Rat::one() + &r_m;
    let factor = |x: usize| rat_add(&rat_eye(dim), &rat_smul(&r_m, &p[x]));
    let t0 = rat_mul(&factor(0), &factor(2));
    let t1 = rat_mul(&factor(1), &factor(3));
    let steps: Vec<&Mat> = (0..m).flat_map(|_| [&t0, &t1]).collect();
    let k_total = steps.len();
    let total_sources = k_total * 4;
    let norm_factor = Rat::one() / rat_pow(&q, m as usize);
    let half_step = r(1, 2 * m);

    // the ordered product T[K-1] ... T[0], with an insertion after the factor of each listed step
    let product = |insertions: &[(usize, Mat)]| -> Rat {
        let mut prod = rat_eye(dim);
        for k in (0..k_total).rev() {
            prod = rat_mul(&prod, steps[k]);
            for (at, ins) in insertions {
                if *at == k {
                    prod = rat_mul(&prod, ins);
                }
            }
        }
        &norm_factor * rat_trace(&prod)
    };
    let x0 = product(&[]);
    if x0.is_zero() {
        return Err("Zero partition trace".into());
    }
    let source = |idx: usize| (idx / 4, idx % 4);
    let dx: Vec<Rat> = (0..total_sources)
        .map(|idx| {
            let (j, x) = source(idx);
            product(&[(j, rat_smul(&half_step, &a[x]))])
        })
        .collect();
    let mut d2x = rat_zero(total_sources, total_sources);
    for i1 in 0..total_sources {
        for i2 in 0..total_sources {
            let ((j1, x1), (j2, x2)) = (source(i1), source(i2));
            d2x[i1][i2] = if j1 == j2 {
                product(&[(j1, rat_smul(&(&half_step * &half_step), &rat_mul(&a[x1], &a[x2])))])
            } else {
                product(&[(j1, rat_smul(&half_step, &a[x1])), (j2, rat_smul(&half_step, &a[x2]))])
            };
        }
    }
    for i in 0..total_sources {
        for j in i + 1..total_sources {
            let avg = (&d2x[i][j] + &d2x[j][i]) / r(2, 1);
            d2x[i][j] = avg.clone();
            d2x[j][i] = avg;
        }
    }
    let scale = r(4 * m * m, 1);
    let mut g = rat_zero(total_sources, total_sources);
    for i in 0..total_sources {
        for j in 0..total_sources {
            g[i][j] = &scale * (&d2x[i][j] / &x0 - (&dx[i] * &dx[j]) / (&x0 * &x0));
        }
    }
    let v: Vec<Rat> = (0..total_sources).map(|idx| if (idx / 4) % 2 == 0 { r(1, 1) } else { r(-1, 1) }).collect();
    let mut quad = Rat::zero();
    for i in 0..total_sources {
        for j in 0..total_sources {
            quad += &v[i] * &g[i][j] * &v[j];
        }
    }
    Ok(Trotter { dim: total_sources, x0, rayleigh_stag: quad / r(total_sources as i64, 1), matrix: g })
}

fn tenth() -> Rat {
    r(1, 10)
}

/// The M = 1 response at r = 1/10, built once.
fn trotter_m1() -> &'static Trotter {
    static T: OnceLock<Trotter> = OnceLock::new();
    T.get_or_init(|| build_trotter_response_matrix(1, &tenth()).unwrap())
}

// ---------------------------------------------------------------------------
// Budget compensation and the data/form/instance world (F03/F04)
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
struct CostVector {
    c_sup: i64,
    c_adm: i64,
    c_ret: i64,
    c_ev: i64,
}

fn costs(c_sup: i64, c_adm: i64, c_ret: i64, c_ev: i64) -> Result<CostVector, String> {
    if [c_sup, c_adm, c_ret, c_ev].iter().any(|c| *c < 0) {
        return Err("Costs must be non-negative integers".into());
    }
    Ok(CostVector { c_sup, c_adm, c_ret, c_ev })
}

/// (n_sup, n_adm, n_ret, n_ev).
type Counts = (i64, i64, i64, i64);

struct Compensation {
    aux_cost: i64,
    total_cost: i64,
    compensated_budget: i64,
    admissible: bool,
}

fn evaluate_budget_compensation(b: i64, c: CostVector, n: Counts) -> Result<Compensation, String> {
    if b < 0 {
        return Err("Budget must be non-negative".into());
    }
    let aux_cost = c.c_sup * n.0 + c.c_adm * n.1 + c.c_ret * n.2;
    let total_cost = aux_cost + c.c_ev * n.3;
    let compensated_budget = b + aux_cost;
    let admissible = total_cost <= compensated_budget;
    if admissible != (c.c_ev * n.3 <= b) {
        return Err("budget compensation: full != zero_aux".into());
    }
    Ok(Compensation { aux_cost, total_cost, compensated_budget, admissible })
}

fn comp(b: i64, c: (i64, i64, i64, i64), n: Counts) -> Compensation {
    evaluate_budget_compensation(b, costs(c.0, c.1, c.2, c.3).unwrap(), n).unwrap()
}

#[derive(Clone, Debug)]
enum Event {
    Datum,
    Form { arity: i64 },
    Instance { form: i64, args: Vec<i64> },
}

#[derive(Clone, Debug)]
struct HWorldState {
    data: i64,
    forms: Vec<i64>,
    instances: Vec<(i64, Vec<i64>)>,
    budget: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct RepresentedWorldState {
    data_count: i64,
    form_count: i64,
    instance_count: i64,
    budget: i64,
}

impl HWorldState {
    fn new(data: i64, forms: &[i64], instances: &[(i64, Vec<i64>)], budget: i64) -> HWorldState {
        HWorldState { data, forms: forms.to_vec(), instances: instances.to_vec(), budget }
    }
    fn to_represented(&self) -> RepresentedWorldState {
        RepresentedWorldState {
            data_count: self.data,
            form_count: self.forms.len() as i64,
            instance_count: self.instances.len() as i64,
            budget: self.budget,
        }
    }
}

fn step_hworld(state: &HWorldState, event: &Event, cost: i64) -> Option<HWorldState> {
    if state.budget < cost {
        return None;
    }
    let mut next = state.clone();
    next.budget -= cost;
    match event {
        Event::Datum => next.data += 1,
        Event::Form { arity } => {
            if *arity < 1 {
                return None;
            }
            next.forms.push(*arity);
        }
        Event::Instance { form, args } => {
            let arity = usize::try_from(*form).ok().and_then(|f| next.forms.get(f))?;
            if args.len() as i64 != *arity || args.iter().any(|x| !(0..next.data).contains(x)) {
                return None;
            }
            let inst = (*form, args.clone());
            if !next.instances.contains(&inst) {
                next.instances.push(inst);
            }
        }
    }
    Some(next)
}

fn step_represented(rep: &RepresentedWorldState, event: &Event, cost: i64) -> Option<RepresentedWorldState> {
    if rep.budget < cost {
        return None;
    }
    let mut next = RepresentedWorldState { budget: rep.budget - cost, ..rep.clone() };
    match event {
        Event::Datum => next.data_count += 1,
        Event::Form { arity } => {
            if *arity < 1 {
                return None;
            }
            next.form_count += 1;
        }
        Event::Instance { form, args } => {
            if !(0..rep.form_count).contains(form) || args.iter().any(|x| !(0..rep.data_count).contains(x)) {
                return None;
            }
            next.instance_count += 1;
        }
    }
    Some(next)
}

fn instance(form: i64, args: &[i64]) -> Event {
    Event::Instance { form, args: args.to_vec() }
}

// ---------------------------------------------------------------------------
// Schedule, formal differences, pairing, cochains, transport (F05-F09)
// ---------------------------------------------------------------------------

struct GuardedSchedule {
    capacity: i64,
}

impl GuardedSchedule {
    fn new(capacity: i64) -> Result<GuardedSchedule, String> {
        if capacity < 0 {
            return Err("Capacity must be non-negative".into());
        }
        Ok(GuardedSchedule { capacity })
    }

    /// `false` in the word is a start, `true` a finish.
    fn is_prefix_safe(supply: i64, word: &[bool]) -> bool {
        let (mut starts, mut finishes) = (0, 0);
        for &b in word {
            if b {
                finishes += 1;
            } else {
                starts += 1;
            }
            if starts > supply + finishes {
                return false;
            }
        }
        true
    }

    fn execute(&self, events: &[&str]) -> Result<(&'static str, i64), String> {
        let mut state = "UNCOMMITTED";
        let mut remaining = self.capacity;
        let need = |state: &str, required: &str, gate: &str| {
            if state == required {
                Ok(())
            } else {
                Err(format!("Illegal gate sequence: {gate} requires {required}"))
            }
        };
        for ev in events {
            match *ev {
                "G0_INIT" => state = "INITIALIZED",
                "G1_ADMIT" => {
                    need(state, "INITIALIZED", ev)?;
                    if remaining <= 0 {
                        return Err("Capacity exhausted".into());
                    }
                    remaining -= 1;
                    state = "ACTIVE";
                }
                "G2_TRANS" => need(state, "ACTIVE", ev)?,
                "G3_RET" => {
                    need(state, "ACTIVE", ev)?;
                    state = "FROZEN";
                }
                "G4_TERM" => {
                    need(state, "FROZEN", ev)?;
                    state = "CLOSED";
                }
                other => return Err(format!("Invalid gate: {other}")),
            }
        }
        Ok((state, remaining))
    }
}

type Words = Vec<String>;
/// A formal difference a - b of two multisets of words.
type Pair = (Words, Words);

fn words(items: &[&str]) -> Words {
    items.iter().map(|s| s.to_string()).collect()
}
fn pair(a: &[&str], b: &[&str]) -> Pair {
    (words(a), words(b))
}

fn simplify_pair(p: &Pair) -> Pair {
    let mut a = p.0.clone();
    a.sort();
    let mut res_b = p.1.clone();
    res_b.sort();
    let mut res_a = Vec::new();
    for x in a {
        match res_b.iter().position(|y| *y == x) {
            Some(k) => {
                res_b.remove(k);
            }
            None => res_a.push(x),
        }
    }
    (res_a, res_b)
}

fn are_equivalent(p1: &Pair, p2: &Pair) -> bool {
    let mut left = [p1.0.clone(), p2.1.clone()].concat();
    let mut right = [p2.0.clone(), p1.1.clone()].concat();
    left.sort();
    right.sort();
    left == right
}

fn formal_add(p1: &Pair, p2: &Pair) -> Pair {
    simplify_pair(&([p1.0.clone(), p2.0.clone()].concat(), [p1.1.clone(), p2.1.clone()].concat()))
}

/// A Gaussian integer (re, im).
type G = (i64, i64);

fn g_conj(z: G) -> G {
    (z.0, -z.1)
}
fn g_mul(a: G, b: G) -> G {
    (a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0)
}
fn g_add(a: G, b: G) -> G {
    (a.0 + b.0, a.1 + b.1)
}

/// sum conj(u_i) v_i.
fn sesquilinear_pairing(u: &[G], v: &[G]) -> G {
    u.iter().zip(v).fold((0, 0), |acc, (a, b)| g_add(acc, g_mul(g_conj(*a), *b)))
}

fn gram_matrix(vectors: &[Vec<G>]) -> Vec<Vec<G>> {
    vectors.iter().map(|u| vectors.iter().map(|v| sesquilinear_pairing(u, v)).collect()).collect()
}

fn dagger_element(x: &str) -> String {
    x.chars().rev().collect()
}

/// d0 on the tetrahedron: 4 vertices, oriented edges 01, 02, 03, 12, 13, 23.
fn d0(phi: [i64; 4]) -> [i64; 6] {
    [phi[1] - phi[0], phi[2] - phi[0], phi[3] - phi[0], phi[2] - phi[1], phi[3] - phi[1], phi[3] - phi[2]]
}

/// d1: oriented faces 012, 013, 023, 123.
fn d1(e: [i64; 6]) -> [i64; 4] {
    [e[3] - e[1] + e[0], e[4] - e[2] + e[0], e[5] - e[2] + e[1], e[5] - e[4] + e[3]]
}

/// f012 - f013 + f023 - f123 on the boundary of the tetrahedron.
fn bianchi_sum(f: [i64; 4]) -> i64 {
    f[0] - f[1] + f[2] - f[3]
}

/// Deficit of a vertex with k equilateral triangles, in units of pi/3: 2 pi - k pi/3.
fn equilateral_regge_deficit_in_thirds_of_pi(k: i64) -> i64 {
    6 - k
}

fn mat2(a: [(i64, i64); 4]) -> Mat {
    vec![vec![r(a[0].0, a[0].1), r(a[1].0, a[1].1)], vec![r(a[2].0, a[2].1), r(a[3].0, a[3].1)]]
}
fn hundredths(a: [i64; 4]) -> Mat {
    mat2([(a[0], 100), (a[1], 100), (a[2], 100), (a[3], 100)])
}
fn transport_step(state: &[Rat], op: &Mat) -> Vec<Rat> {
    op.iter().map(|row| row.iter().zip(state).fold(Rat::zero(), |acc, (a, s)| acc + a * s)).collect()
}
fn operator_norm_inf(a: &Mat) -> Rat {
    a.iter().map(|row| row.iter().fold(Rat::zero(), |acc, x| acc + x.abs())).max().unwrap()
}

// ---------------------------------------------------------------------------
// DAG, receipts and audit readers (F10-F14)
// ---------------------------------------------------------------------------

struct Artifacts {
    dag: J,
    audit: J,
    gap_catalog: J,
    /// receipt path -> decoded receipt, for every inventory entry.
    receipts: HashMap<String, J>,
}

fn load(rel: &str) -> J {
    J::parse(&Source::repo().read_text(rel).unwrap()).unwrap_or_else(|e| panic!("{rel}: {e}"))
}

fn artifacts() -> &'static Artifacts {
    static A: OnceLock<Artifacts> = OnceLock::new();
    A.get_or_init(|| {
        let dag = load("dag/derivation_dag.json");
        let receipts = dag
            .g("lean_inventory")
            .items()
            .iter()
            .map(|e| {
                let rel = e.g("receipt").as_str().unwrap().to_string();
                let data = load(&rel);
                (rel, data)
            })
            .collect();
        Artifacts {
            dag,
            audit: load("dag/tripartite_correspondence_audit.json"),
            gap_catalog: load("dag/test_gap_catalog.json"),
            receipts,
        }
    })
}

fn dag() -> &'static J {
    &artifacts().dag
}
fn audit() -> &'static J {
    &artifacts().audit
}
fn inventory() -> &'static [J] {
    dag().g("lean_inventory").items()
}
fn receipt_of(entry: &J) -> &'static J {
    &artifacts().receipts[entry.g("receipt").as_str().unwrap()]
}
fn text(v: &J) -> &str {
    v.as_str().unwrap_or("")
}
fn sha_of(rel: &str) -> String {
    sha256_hex(&Source::repo().read(rel).unwrap())
}

/// Kahn order of the nodes, or the reason there is none.
fn check_dag_cycles(nodes: &[J], edges: &[J]) -> Result<Vec<String>, String> {
    let ids: Vec<&str> = nodes.iter().map(|n| text(n.g("id"))).collect();
    let mut indegree: HashMap<&str, usize> = ids.iter().map(|i| (*i, 0)).collect();
    let mut adj: HashMap<&str, Vec<&str>> = ids.iter().map(|i| (*i, Vec::new())).collect();
    for e in edges {
        let (s, t) = (text(e.g("from")), text(e.g("to")));
        if !indegree.contains_key(s) || !indegree.contains_key(t) {
            return Err(format!("Edge endpoints outside nodes: {s} -> {t}"));
        }
        adj.get_mut(s).unwrap().push(t);
        *indegree.get_mut(t).unwrap() += 1;
    }
    let mut queue: VecDeque<&str> = ids.iter().copied().filter(|i| indegree[i] == 0).collect();
    let mut order = Vec::new();
    while let Some(cur) = queue.pop_front() {
        order.push(cur.to_string());
        for next in &adj[cur] {
            let d = indegree.get_mut(next).unwrap();
            *d -= 1;
            if *d == 0 {
                queue.push_back(next);
            }
        }
    }
    if order.len() != ids.len() {
        return Err(format!("Cycle detected in DAG: ordered {} of {}", order.len(), ids.len()));
    }
    Ok(order)
}

fn dag_order() -> Vec<String> {
    check_dag_cycles(dag().g("nodes").items(), dag().g("edges").items()).unwrap()
}

fn scan_forbidden_terms(t: &str, context: &str) -> Result<(), String> {
    match forbidden_term(t) {
        Some(term) => Err(format!("Claim Hygiene forbidden term '{term}' in {context}")),
        None => Ok(()),
    }
}

fn bucket_counts() -> (usize, usize, usize) {
    let count = |b: &str| dag().g("nodes").items().iter().filter(|n| n.g("bucket").as_str() == Some(b)).count();
    (count("DERIVED"), count("OWED"), count("IMAGINED"))
}

fn admission_edges() -> usize {
    dag().g("edges").items().iter().filter(|e| e.g("kind").as_str() == Some("supplies_terms")).count()
}

fn summary(key: &str) -> Option<i64> {
    audit().g("summary").g(key).as_i64()
}

fn id_set(v: &J) -> BTreeSet<String> {
    v.items().iter().map(|n| text(n.g("id")).to_string()).collect()
}

fn classification(id: &str) -> &'static str {
    text(audit().g("nodes").items().iter().find(|n| n.g("id").as_str() == Some(id)).unwrap().g("classification"))
}

fn no_forbidden_axiom_in_any_receipt(axiom: &str) {
    for entry in inventory() {
        for (thm, axioms) in receipt_of(entry).g("dependencies").members() {
            assert!(!axioms.items().iter().any(|a| a.as_str() == Some(axiom)), "{thm} uses {axiom}");
        }
    }
}

// ===========================================================================
// Tier 1: feature coverage
// ===========================================================================

// F01: Trotter calculator
#[test]
fn tier1_f01_trotter_calculator_dimension_and_trace() {
    assert_eq!(trotter_m1().dim, 8);
    assert_eq!(trotter_m1().x0, r(17661, 1100));
}

#[test]
fn tier1_f01_trotter_closed_form_m1() {
    assert_eq!(trotter_closed_form_m1(&tenth()), Ok(r(-1, 706440)));
}

#[test]
fn tier1_f01_trotter_closed_form_m2() {
    assert_eq!(trotter_closed_form_m2(&tenth()), Ok(r(-35281, 90644998440)));
}

#[test]
fn tier1_f01_trotter_response_matrix_is_symmetric() {
    let g = &trotter_m1().matrix;
    assert_eq!((g.len(), g[0].len()), (8, 8));
    for i in 0..8 {
        for j in 0..8 {
            assert_eq!(g[i][j], g[j][i]);
        }
    }
}

#[test]
fn tier1_f01_trotter_staggered_rayleigh_quotient() {
    assert_eq!(trotter_m1().rayleigh_stag, r(-1, 706440));
}

// F02: spectrum of the M = 1 response
#[test]
fn tier1_f02_m1_characteristic_polynomial_roots() {
    let cp = charpoly_faddeev_leverrier(&trotter_m1().matrix);
    // three zero modes: the three lowest coefficients vanish and the fourth does not
    assert!(cp[0].is_zero() && cp[1].is_zero() && cp[2].is_zero());
    assert!(!cp[3].is_zero());
    // the negative eigenvalue is a root
    assert!(eval_poly(&cp, &r(-1, 706440)).is_zero());
}

// F03: budget compensation arithmetic
#[test]
fn tier1_f03_budget_compensation_identity() {
    assert!(comp(10, (1, 2, 3, 1), (2, 4, 1, 5)).admissible);
}

#[test]
fn tier1_f03_positive_cost_trace_admissibility() {
    assert!(comp(6, (2, 5, 4, 2), (1, 2, 2, 3)).admissible);
}

#[test]
fn tier1_f03_auxiliary_cost_linear_scaling() {
    assert_eq!(comp(10, (1, 3, 2, 1), (2, 2, 2, 0)).aux_cost, 2 * comp(10, (1, 3, 2, 1), (1, 1, 1, 0)).aux_cost);
}

#[test]
fn tier1_f03_zero_cost_baseline_equivalence() {
    let res = comp(10, (0, 0, 0, 2), (5, 5, 5, 4));
    assert_eq!(res.aux_cost, 0);
    assert!(res.admissible);
}

#[test]
fn tier1_f03_budget_inequality_saturation() {
    // aux = 4, events = 6, total = 10, b = 6 so the compensated budget is 10
    let res = comp(6, (1, 2, 1, 3), (1, 1, 1, 2));
    assert_eq!(res.total_cost, res.compensated_budget);
    assert!(res.admissible);
}

// F04: the world and its projection commute
#[test]
fn tier1_f04_hworld_to_represented_commutation() {
    let hw = HWorldState::new(2, &[1], &[(0, vec![0])], 20);
    let next = step_hworld(&hw, &Event::Datum, 1).unwrap();
    assert_eq!(Some(next.to_represented()), step_represented(&hw.to_represented(), &Event::Datum, 1));
}

#[test]
fn tier1_f04_multi_round_step_invariance() {
    let mut hw = HWorldState::new(0, &[], &[], 50);
    let mut rep = hw.to_represented();
    for (ev, cost) in [(Event::Datum, 2), (Event::Datum, 2), (Event::Form { arity: 1 }, 3), (instance(0, &[0]), 1)] {
        hw = step_hworld(&hw, &ev, cost).unwrap();
        rep = step_represented(&rep, &ev, cost).unwrap();
        assert_eq!(hw.to_represented(), rep);
    }
}

#[test]
fn tier1_f04_event_trace_projection_preservation() {
    let hw = HWorldState::new(1, &[1], &[], 10);
    let ev = instance(0, &[0]);
    let res_hw = step_hworld(&hw, &ev, 2).unwrap();
    let res_rep = step_represented(&hw.to_represented(), &ev, 2).unwrap();
    assert_eq!(res_hw.instances.len() as i64, res_rep.instance_count);
}

#[test]
fn tier1_f04_projection_keeps_the_data_count() {
    let hw = HWorldState::new(3, &[2], &[], 15);
    assert_eq!(hw.data, hw.to_represented().data_count);
}

#[test]
fn tier1_f04_refusal_sequence_exact_agreement() {
    // an instance of a form that does not exist is refused by both
    let hw = HWorldState::new(1, &[], &[], 2);
    let ev = instance(5, &[0]);
    assert!(step_hworld(&hw, &ev, 1).is_none());
    assert!(step_represented(&hw.to_represented(), &ev, 1).is_none());
}

// F05: guarded schedule
const FIVE_GATES: [&str; 5] = ["G0_INIT", "G1_ADMIT", "G2_TRANS", "G3_RET", "G4_TERM"];

#[test]
fn tier1_f05_five_gate_guard_schedule_execution() {
    assert_eq!(GuardedSchedule::new(5).unwrap().execute(&FIVE_GATES), Ok(("CLOSED", 4)));
}

#[test]
fn tier1_f05_two_state_retention_automaton() {
    assert_eq!(GuardedSchedule::new(3).unwrap().execute(&FIVE_GATES[..4]).unwrap().0, "FROZEN");
}

#[test]
fn tier1_f05_capacity_decrement_safety() {
    assert_eq!(GuardedSchedule::new(2).unwrap().execute(&FIVE_GATES[..2]).unwrap().1, 1);
}

#[test]
fn tier1_f05_prefix_safe_criterion_evaluation() {
    assert!(GuardedSchedule::is_prefix_safe(2, &[false, false, true, false, true]));
}

#[test]
fn tier1_f05_schedule_endpoint_ordering() {
    // supply 1: two starts without a finish are not prefix safe
    assert!(!GuardedSchedule::is_prefix_safe(1, &[false, false]));
}

// F06: formal differences of multisets
#[test]
fn tier1_f06_cancellation_property_simulation() {
    assert_eq!(simplify_pair(&pair(&["a", "c"], &["c"])), pair(&["a"], &[]));
    assert_eq!(simplify_pair(&pair(&["b", "c"], &["c"])), pair(&["b"], &[]));
}

#[test]
fn tier1_f06_grothendieck_group_equivalence_classes() {
    assert!(are_equivalent(&pair(&["a", "k"], &["b", "k"]), &pair(&["a"], &["b"])));
}

#[test]
fn tier1_f06_formal_inverse_addition() {
    assert_eq!(formal_add(&pair(&["a"], &["b"]), &pair(&["b"], &["a"])), pair(&[], &[]));
}

#[test]
fn tier1_f06_embedding_of_positive_elements() {
    assert_eq!(formal_add(&pair(&["x"], &[]), &pair(&["y"], &[])), pair(&["x", "y"], &[]));
}

// F07: pairing
#[test]
fn tier1_f07_dagger_involution_identity() {
    assert_eq!(dagger_element(&dagger_element("ab")), "ab");
}

#[test]
fn tier1_f07_sesquilinear_pairing_additivity() {
    let (u1, u2, v) = ((1, 1), (2, -1), (3, 2));
    let sum = sesquilinear_pairing(&[g_add(u1, u2)], &[v]);
    assert_eq!(g_add(sesquilinear_pairing(&[u1], &[v]), sesquilinear_pairing(&[u2], &[v])), sum);
}

#[test]
fn tier1_f07_conjugate_symmetry_property() {
    let (u, v) = ([(1, 2), (3, 4)], [(2, -1), (0, 1)]);
    assert_eq!(sesquilinear_pairing(&u, &v), g_conj(sesquilinear_pairing(&v, &u)));
}

#[test]
fn tier1_f07_gram_matrix_of_an_orthonormal_pair() {
    let gram = gram_matrix(&[vec![(1, 0), (0, 0)], vec![(0, 0), (1, 0)]]);
    assert_eq!(gram, vec![vec![(1, 0), (0, 0)], vec![(0, 0), (1, 0)]]);
}

#[test]
fn tier1_f07_zero_vector_pairs_to_zero() {
    let zero = [(0, 0), (0, 0)];
    assert_eq!(sesquilinear_pairing(&zero, &zero), (0, 0));
}

// F08: cochains on the tetrahedron
#[test]
fn tier1_f08_exactness_d1_circ_d0_eq_zero() {
    for phi in [[0, 0, 0, 0], [1, 2, 3, 4], [-5, 10, -2, 7], [1, 2, 4, 7]] {
        assert_eq!(d1(d0(phi)), [0, 0, 0, 0]);
    }
}

#[test]
fn tier1_f08_discrete_bianchi_identity() {
    // an arbitrary edge 1-cochain
    assert_eq!(bianchi_sum(d1([1, 3, 2, 5, 4, 6])), 0);
}

#[test]
fn tier1_f08_regge_deficit_equilateral_formula() {
    // flat hinge (k = 6): deficit 0; tetrahedron vertex (k = 3): deficit pi = 3 (pi/3)
    assert_eq!(equilateral_regge_deficit_in_thirds_of_pi(6), 0);
    assert_eq!(equilateral_regge_deficit_in_thirds_of_pi(3), 3);
}

#[test]
fn tier1_f08_discrete_gauss_bonnet_tetrahedron() {
    // 4 vertices with k = 3: total deficit 4 pi = 12 (pi/3) = 2 pi chi with chi = 2
    assert_eq!(4 * equilateral_regge_deficit_in_thirds_of_pi(3), 12);
}

// F09: transport composition
#[test]
fn tier1_f09_batch_transport_composition_associativity() {
    let (t1, t2, t3) = (hundredths([80, 20, 10, 90]), hundredths([70, 30, 40, 60]), hundredths([50, 50, 20, 80]));
    assert_eq!(rat_mul(&rat_mul(&t3, &t2), &t1), rat_mul(&t3, &rat_mul(&t2, &t1)));
}

#[test]
fn tier1_f09_identity_transport_preservation() {
    let t = hundredths([60, 40, 30, 70]);
    assert_eq!(rat_mul(&t, &rat_eye(2)), t);
}

#[test]
fn tier1_f09_thirteen_steps_scale_the_total_by_the_column_sum() {
    // both columns of the step sum to 19/20, so the total mass after 13 steps is (19/20)^13
    let step = hundredths([90, 5, 5, 90]);
    let mut cur = vec![r(1, 1), r(0, 1)];
    for _ in 0..13 {
        cur = transport_step(&cur, &step);
    }
    assert_eq!(&cur[0] + &cur[1], rat_pow(&r(19, 20), 13));
}

#[test]
fn tier1_f09_transport_norm_contraction_bound() {
    assert!(operator_norm_inf(&hundredths([50, 30, 20, 60])) <= Rat::one());
}

// F10: DAG structure
#[test]
fn tier1_f10_canonical_dag_is_acyclic() {
    let order = dag_order();
    assert_eq!(order.len(), 4793);
    assert_eq!(order.iter().collect::<BTreeSet<_>>().len(), 4793);
}

#[test]
fn tier1_f10_bucket_counts_exact_partition() {
    assert_eq!(bucket_counts(), (2092, 2691, 10));
}

#[test]
fn tier1_f10_admission_edges_exact_count() {
    assert_eq!(admission_edges(), 4969);
}

#[test]
fn tier1_f10_total_edges_exact_count() {
    assert_eq!(dag().g("edges").items().len(), 11197);
}

// F11: Lean sources and receipts
#[test]
fn tier1_f11_source_to_receipt_sha256_binding() {
    for entry in &inventory()[..5] {
        assert_eq!(receipt_of(entry).g("source_sha256").as_str(), Some(sha_of(text(entry.g("source"))).as_str()));
    }
}

#[test]
fn tier1_f11_direct_imports_hash_validation() {
    for (imp_rel, imp_sha) in receipt_of(&inventory()[0]).g("direct_imports").members() {
        assert_eq!(imp_sha.as_str(), Some(sha_of(imp_rel).as_str()));
    }
}

#[test]
fn tier1_f11_allowed_axioms_within_propext_and_quot_sound() {
    for entry in inventory() {
        for a in receipt_of(entry).g("allowed_axioms").items() {
            assert!(matches!(a.as_str(), Some("propext") | Some("Quot.sound")), "{}: {a:?}", text(entry.g("module")));
        }
    }
}

#[test]
fn tier1_f11_theorem_census_exact_enumeration() {
    assert_eq!(inventory().iter().map(|e| e.g("theorems_checked").as_i64().unwrap()).sum::<i64>(), 23105);
}

#[test]
fn tier1_f11_every_inventory_receipt_is_marked_verified() {
    for entry in inventory() {
        assert!(receipt_of(entry).g("verified").truthy(), "{}", text(entry.g("receipt")));
    }
}

// F12: tripartite correspondence
#[test]
fn tier1_f12_dag_and_audit_hold_the_same_nodes() {
    assert_eq!(id_set(dag().g("nodes")), id_set(audit().g("nodes")));
    assert_eq!(id_set(dag().g("nodes")).len(), 4793);
}

#[test]
fn tier1_f12_perfected_nodes_exact_count() {
    assert_eq!(summary("perfected_count"), Some(942));
}

#[test]
fn tier1_f12_conditional_nodes_exact_enumeration() {
    let listed: BTreeSet<&str> = audit().g("conditionally_perfected_nodes").items().iter().map(text).collect();
    assert_eq!(listed, BTreeSet::from(["DER-12", "DER-22", "DER-23", "DER-82", "DER-9128", "DER-11301", "DER-12700", "DER-12701", "DER-12600", "DER-12601", "DER-12602", "DER-12703", "DER-12610", "DER-12710", "DER-14601", "DER-14700", "DER-14701", "DER-14702", "DER-14703", "DER-16576"]));
}

#[test]
fn tier1_f12_non_perfected_nodes_exact_count() {
    assert_eq!(summary("non_perfected_count"), Some(3831));
}

#[test]
fn tier1_f12_owed_nodes_exact_enumeration() {
    let owed: BTreeSet<String> = dag()
        .g("nodes")
        .items()
        .iter()
        .filter(|n| n.g("bucket").as_str() == Some("OWED"))
        .map(|n| text(n.g("id")).to_string())
        .collect();
    // OWE-01..OWE-63 without OWE-11, OWE-110..OWE-121, the spine rung blocks
    // OWE-200..OWE-205, OWE-250..OWE-251 and OWE-350, the intake band OWE-3000
    // through OWE-4999 and OWE-6000..OWE-6400, the H3 remainders OWE-5000..OWE-5022,
    // the cognitive-warfare obligations OWE-8000..OWE-8034, the test civ obligations OWE-8035 and OWE-8036, the peel candidate count OWE-9000, the retention count OWE-9010, the repair-piece statements OWE-9030, the fold rule OWE-9300 and OWE-9301, the maps-test obligations OWE-10200 and OWE-10201, the Milestone 3 terms and obligations OWE-10300..OWE-10310, the Milestone 6 terms OWE-10600 and OWE-10601, the gravity obligations OWE-10700..OWE-10708, the phase-kernel obligations OWE-9500..OWE-9504, the certificate length obligation OWE-10900, and the
    // retirement obligations OWE-7000..OWE-7010, OWE-7050, OWE-7100..OWE-7122, OWE-7300..OWE-7326,
    // OWE-7600..OWE-7608 with their intake hub OWE-7999, and the owed cognitive-warfare
    // milestone nodes DER-10582..DER-10586.
    let expected: BTreeSet<String> = (1..=63)
        .filter(|k| *k != 11)
        .chain(110..=121)
        .chain(200..=206)
        .chain(250..=251)
        .chain([350])
        .chain(3000..=4999)
        .chain(5000..=5022)
        .chain(6000..=6400)
        .chain(8000..=8036)
        .chain([9000, 9010, 9030, 9300, 9301, 10200, 10201, 10300, 10301, 10302, 10303, 10304, 10305, 10306, 10307, 10308, 10309, 10310, 10600, 10601, 10700, 10701, 10702, 10703, 10704, 10705, 10706, 10707, 10708, 10800, 10900])
        .chain(9500..=9504)
        .chain(7000..=7010)
        .chain([7050])
        .chain(7100..=7122)
        .chain(7300..=7326)
        .chain(7600..=7608)
        .chain([7999, 8040])
        .chain(11000..=11004)
        .chain(8101..=8132)
        .map(|k| format!("OWE-{k:02}"))
        .collect();
    assert_eq!(expected.len(), 2691);
    assert_eq!(owed, expected);
}

#[test]
fn tier1_f12_intake_bridge_census() {
    let intake: BTreeSet<String> =
        (3001..=4999).chain(6000..=6400).map(|k| format!("OWE-{k:02}")).collect();
    let mut from_neighbor = BTreeSet::new();
    let mut bears_on_imagined = BTreeSet::new();
    let mut reviewed_counterexamples = BTreeSet::new();
    for e in dag().g("edges").items() {
        let from = text(e.g("from"));
        let to = text(e.g("to"));
        let kind = text(e.g("kind"));
        let note = text(e.g("note"));
        // These later counterexamples supplement the historical intake neighbor.
        let qualification = match (from, to) {
            ("DER-16441", "OWE-3350") => Some("counterexample"),
            ("DER-33016", "OWE-6342") => Some("supplied fourth example is [[8,3,2]]"),
            ("DER-33018", "OWE-6352") => Some("59-ray parity refutation"),
            _ => None,
        };
        if let Some(qualification) = qualification {
            assert_eq!(kind, "motivates_bridge");
            assert!(note.contains(qualification), "{from} -> {to}: {note}");
            assert!(reviewed_counterexamples.insert((from, to)));
            continue;
        }
        // Preserve the intake census when the original neighbor supplies the discharge.
        let original_neighbor = note.starts_with(&format!("Recovered claim that belongs next to {from}."));
        if intake.contains(to) && !intake.contains(from) &&
            (kind == "motivates_bridge" || (kind == "extends_to" && original_neighbor)) {
            assert!(original_neighbor, "{from} -> {to}: {note}");
            assert!(from_neighbor.insert(to.to_string()), "{to} has two neighbor arrows");
        }
        if kind != "motivates_bridge" {
            continue;
        }
        if intake.contains(from) && to.starts_with("OWE-7") {
            // The one recovered claim that a simplex-normal-forms contract cites.
            assert_eq!((from, to), ("OWE-4378", "OWE-7006"), "{from} -> {to}");
            assert!(note.contains("bcnf_implies_3nf"), "{from} -> {to}: {note}");
            continue;
        }
        if intake.contains(from) {
            assert!(to.starts_with("IMG-"), "{from} -> {to} is not an imagined node");
            assert!(note.starts_with("Recovered claim that bears on "), "{from} -> {to}: {note}");
            assert!(bears_on_imagined.insert(from.to_string()), "{from} has two imagined arrows");
        }
    }
    assert_eq!(reviewed_counterexamples.len(), 3);
    assert!(from_neighbor.is_disjoint(&bears_on_imagined));
    assert_eq!(from_neighbor.len(), 2186);
    assert_eq!(bears_on_imagined.len(), 134);
    assert_eq!(intake.len() - from_neighbor.len() - bears_on_imagined.len(), 80);
    let hub = dag()
        .g("nodes")
        .items()
        .iter()
        .find(|n| n.g("id").as_str() == Some("OWE-3000"))
        .unwrap();
    let statement = text(hub.g("statement"));
    assert!(statement.contains(
        "2,186 of them have a motivates_bridge from the node the claim belongs next to, and 134 have a motivates_bridge to an imagined node they bear on. The other 80 have no such arrow yet."
    ));
}

// F13: receipts and axiom dependencies
#[test]
fn tier1_f13_module_receipt_census() {
    assert_eq!(inventory().len(), 964);
}

#[test]
fn tier1_f13_audit_theorem_total() {
    assert_eq!(summary("lean_formalized_total_theorems"), Some(23105));
}

#[test]
fn tier1_f13_no_sorry_axiom_in_any_receipt() {
    no_forbidden_axiom_in_any_receipt("sorryAx");
}

#[test]
fn tier1_f13_no_classical_choice_in_any_receipt() {
    no_forbidden_axiom_in_any_receipt("Classical.choice");
}

#[test]
fn tier1_f13_all_receipt_files_marked_verified() {
    let registry = load("dag/derivations/integration/verification/lean_receipt_modules.json");
    let modules = registry.g("modules").items();
    // Scoped experiments have dedicated replays. The energy and first-things
    // proofs import modules from dag/ and research/, outside the default closure.
    let mut expected: BTreeSet<&str> = inventory().iter()
        .filter(|entry| text(entry.g("source")).starts_with("lean4/")
            && !text(entry.g("module")).starts_with("research.unnamed_structure."))
        .map(|entry| text(entry.g("module")))
        .collect();
    for scoped in [
        "WitnessedDifference.ActorReport",
        "WitnessedDifference.CommonActionBellman",
        "WitnessedDifference.EnergySlopeExperiment",
        "WitnessedDifference.FirstThings",
        "WitnessedDifference.RationalWeightBlocks",
        "WitnessedDifference.CycleRepairWeightBlocks",
        "WitnessedDifference.CycleRepairOverlap",
        "WitnessedDifference.SignedCycleWeightBlocks",
        "WitnessedDifference.GaussianWeightWidth",
        "WitnessedDifference.RelativePhasePairing",
        "WitnessedDifference.SectorCapacity",
        "WitnessedDifference.ResolvedRepairCapacity",
        "WitnessedDifference.PairedCycleRepair",
        "WitnessedDifference.FourReturnRepair",
        "WitnessedDifference.BinaryReturnLift",
        "WitnessedDifference.ReturnOrbit",
        // Moved from dag/derivations/09_information/ into lean4/WitnessedDifference/F2/; their
        // receipts are scoped replays of test_f2_registration and test_f2_minimum_polynomial.
        "WitnessedDifference.F2.IntervalDomain",
        "WitnessedDifference.F2.MinimumPolynomial",
    ] {
        assert!(expected.remove(scoped), "{scoped} missing from the DAG inventory");
    }
    assert!(expected.contains("IncidenceIdentity"));
    // Batch 01 fixture proofs are DAG nodes DER-9711..DER-9718, so their registered receipts
    // are part of the core DAG inventory.
    for fixture in [
        "WitnessedDifference.LggrRecovery.Batch01.Cochains",
        "WitnessedDifference.LggrRecovery.Batch01.CompletionFinite",
        "WitnessedDifference.LggrRecovery.Batch01.Contextual",
        "WitnessedDifference.LggrRecovery.Batch01.FiniteStructures",
        "WitnessedDifference.LggrRecovery.Batch01.Histories",
        "WitnessedDifference.LggrRecovery.Batch01.Holonomy",
        "WitnessedDifference.LggrRecovery.Batch01.HostRule",
        "WitnessedDifference.LggrRecovery.Batch01.Reports",
    ] {
        assert!(expected.contains(fixture), "{fixture} missing from the DAG inventory");
    }
    let registered: BTreeSet<_> = modules.iter().map(|entry| text(entry.g("module"))).collect();
    assert_eq!(registered.len(), modules.len());
    assert_eq!(registered, expected);
    for module in modules {
        let path = module.g("receipt").as_str().expect("registered receipt path");
        assert!(load(path).g("verified").truthy(), "{path}");
    }
}

// F14: claim hygiene
#[test]
fn tier1_f14_no_forbidden_terms_in_dag_text() {
    scan_forbidden_terms(text(dag().g("title")), "DAG title").unwrap();
    scan_forbidden_terms(text(dag().g("description")), "DAG description").unwrap();
}

#[test]
fn tier1_f14_no_forbidden_terms_in_audit_text() {
    scan_forbidden_terms(text(audit().g("title")), "Audit title").unwrap();
    for (k, v) in audit().g("claim_hygiene_scope").members() {
        if let Some(s) = v.as_str() {
            scan_forbidden_terms(s, &format!("Audit claim_hygiene_scope.{k}")).unwrap();
        }
    }
}

#[test]
fn tier1_f14_no_forbidden_terms_in_gap_catalog() {
    scan_forbidden_terms(text(artifacts().gap_catalog.g("title")), "Gap Catalog title").unwrap();
}

#[test]
fn tier1_f14_narrowest_defensible_claim_presence() {
    let scope = dag().g("claim_hygiene_scope");
    for key in ["supports", "does_not_support", "narrowest_defensible_claim", "next_test_needed"] {
        let value = scope.g(key).as_str().unwrap_or_else(|| panic!("no {key}"));
        assert!(!value.trim().is_empty());
        scan_forbidden_terms(value, &format!("claim_hygiene_scope.{key}")).unwrap();
    }
}

#[test]
fn tier1_f14_eight_bridge_obligations_are_not_perfected() {
    for id in ["OWE-05", "OWE-06", "OWE-07", "OWE-08", "OWE-09", "OWE-10", "OWE-12", "OWE-13"] {
        assert_ne!(classification(id), "PERFECTED", "{id}");
    }
}

// ===========================================================================
// Tier 2: boundary cases
// ===========================================================================

#[test]
fn tier2_f01_trotter_boundary_zero_and_negative_m() {
    for bad_m in [0, -1, -5] {
        assert!(build_trotter_response_matrix(bad_m, &tenth()).is_err_and(|e| e.contains("M must be a positive integer")));
    }
}

#[test]
fn tier2_f01_trotter_boundary_singular_coupling() {
    assert!(build_trotter_response_matrix(1, &r(-1, 1)).is_err_and(|e| e.contains("Singular Trotter coupling")));
    assert!(trotter_closed_form_m1(&r(-2, 1)).is_err());
}

#[test]
fn tier2_f01_trotter_boundary_zero_coupling_limit() {
    assert_eq!(trotter_closed_form_m1(&Rat::zero()), Ok(Rat::zero()));
}

#[test]
fn tier2_f02_negative_variance_decays_from_m1_to_m2() {
    assert!(trotter_closed_form_m1(&tenth()).unwrap().abs() > trotter_closed_form_m2(&tenth()).unwrap().abs());
}

#[test]
fn tier2_f02_staggered_rayleigh_quotient_is_negative() {
    assert!(trotter_m1().rayleigh_stag.is_negative());
}

#[test]
fn tier2_f02_number_operator_trace_on_fock_space() {
    // n_0 has trace dim / 2 = 8
    let (_, _, n) = car_fock_operators();
    assert_eq!(rat_trace(&n[0]), r(8, 1));
}

#[test]
fn tier2_f03_boundary_zero_budget_rejection() {
    assert!(!comp(0, (1, 1, 1, 5), (0, 0, 0, 1)).admissible);
}

#[test]
fn tier2_f03_boundary_negative_cost_rejection() {
    assert!(costs(-1, 0, 0, 0).is_err_and(|e| e.contains("Costs must be non-negative")));
}

#[test]
fn tier2_f03_boundary_extreme_large_costs() {
    let big_cost = 1_000_000_000;
    assert!(comp(big_cost, (big_cost, big_cost, big_cost, big_cost), (1, 1, 1, 1)).admissible);
}

#[test]
fn tier2_f03_boundary_empty_trace_preservation() {
    assert!(comp(0, (10, 10, 10, 10), (0, 0, 0, 0)).admissible);
}

#[test]
fn tier2_f03_boundary_budget_exhaustion_at_exact_step() {
    assert!(comp(5, (0, 0, 0, 5), (0, 0, 0, 1)).admissible);
    assert!(!comp(5, (0, 0, 0, 5), (0, 0, 0, 2)).admissible);
}

#[test]
fn tier2_f04_boundary_empty_world_projection() {
    let empty = RepresentedWorldState { data_count: 0, form_count: 0, instance_count: 0, budget: 0 };
    assert_eq!(HWorldState::new(0, &[], &[], 0).to_represented(), empty);
}

#[test]
fn tier2_f04_boundary_single_event_spends_the_whole_budget() {
    assert_eq!(step_hworld(&HWorldState::new(0, &[], &[], 5), &Event::Datum, 5).unwrap().budget, 0);
}

#[test]
fn tier2_f04_boundary_instance_without_forms_is_refused() {
    let rep = RepresentedWorldState { data_count: 0, form_count: 0, instance_count: 0, budget: 10 };
    assert!(step_represented(&rep, &instance(0, &[]), 1).is_none());
}

#[test]
fn tier2_f04_boundary_hundred_rounds() {
    let mut hw = HWorldState::new(0, &[], &[], 1000);
    for _ in 0..100 {
        hw = step_hworld(&hw, &Event::Datum, 1).unwrap();
    }
    assert_eq!((hw.data, hw.budget), (100, 900));
}

#[test]
fn tier2_f04_boundary_alternating_accept_refuse() {
    let hw = HWorldState::new(1, &[1], &[], 10);
    let accepted = step_hworld(&hw, &instance(0, &[0]), 1).unwrap();
    assert!(step_hworld(&accepted, &instance(0, &[99]), 1).is_none());
}

#[test]
fn tier2_f05_boundary_zero_initial_supply() {
    assert!(!GuardedSchedule::is_prefix_safe(0, &[false]));
    assert!(GuardedSchedule::is_prefix_safe(0, &[]));
}

#[test]
fn tier2_f05_boundary_capacity_overflow_refusal() {
    assert_eq!(GuardedSchedule::new(0).unwrap().execute(&FIVE_GATES[..2]), Err("Capacity exhausted".to_string()));
}

#[test]
fn tier2_f05_boundary_illegal_bypass_attempt() {
    let err = GuardedSchedule::new(5).unwrap().execute(&["G0_INIT", "G4_TERM"]).unwrap_err();
    assert!(err.contains("Illegal gate sequence"));
    assert!(GuardedSchedule::new(5).unwrap().execute(&["G9_NONE"]).is_err());
}

#[test]
fn tier2_f05_boundary_negative_capacity_refusal() {
    assert!(GuardedSchedule::new(-1).is_err_and(|e| e.contains("non-negative")));
}

#[test]
fn tier2_f06_boundary_equal_sides_cancel() {
    assert_eq!(simplify_pair(&pair(&["0"], &["0"])), pair(&[], &[]));
}

#[test]
fn tier2_f06_boundary_distinct_differences_are_not_equivalent() {
    assert!(!are_equivalent(&pair(&["a"], &["b"]), &pair(&["c"], &["d"])));
}

#[test]
fn tier2_f06_boundary_zero_plus_zero() {
    let zero = pair(&[], &[]);
    assert_eq!(formal_add(&zero, &zero), zero);
}

#[test]
fn tier2_f06_boundary_fifty_distinct_words_do_not_cancel() {
    let many: Words = (0..50).map(|i| format!("w{i}")).collect();
    assert_eq!(simplify_pair(&(many, Vec::new())).0.len(), 50);
}

#[test]
fn tier2_f06_boundary_adding_zero_changes_nothing() {
    assert_eq!(formal_add(&pair(&["x"], &["y"]), &pair(&[], &[])), pair(&["x"], &["y"]));
}

#[test]
fn tier2_f07_boundary_anti_linear_scalar_scaling() {
    // <i u, v> = conj(i) <u, v> = -i for u = v = 1
    assert_eq!(sesquilinear_pairing(&[g_mul((0, 1), (1, 0))], &[(1, 0)]), (0, -1));
}

#[test]
fn tier2_f07_boundary_orthogonal_vectors() {
    assert_eq!(sesquilinear_pairing(&[(1, 0), (0, 0)], &[(0, 0), (1, 0)]), (0, 0));
}

#[test]
fn tier2_f07_boundary_squared_norm_of_the_identity() {
    let identity = [(1, 0), (0, 0), (0, 0), (1, 0)];
    assert_eq!(sesquilinear_pairing(&identity, &identity), (2, 0));
}

#[test]
fn tier2_f08_boundary_constant_potential_has_zero_differences() {
    assert_eq!(d0([42, 42, 42, 42]), [0; 6]);
}

#[test]
fn tier2_f08_boundary_single_vertex_potential_is_closed() {
    assert_eq!(d1(d0([1, 0, 0, 0])), [0, 0, 0, 0]);
}

#[test]
fn tier2_f09_boundary_identity_step() {
    let state = vec![r(1, 1), r(2, 1)];
    assert_eq!(transport_step(&state, &rat_eye(2)), state);
}

#[test]
fn tier2_f09_boundary_singular_transport_operator() {
    let singular = mat2([(1, 1), (0, 1), (0, 1), (0, 1)]);
    assert_eq!(transport_step(&[r(0, 1), r(5, 1)], &singular), vec![Rat::zero(), Rat::zero()]);
}

#[test]
fn tier2_f09_boundary_norm_of_a_permutation_is_one() {
    assert_eq!(operator_norm_inf(&mat2([(0, 1), (1, 1), (1, 1), (0, 1)])), Rat::one());
}

#[test]
fn tier2_f09_boundary_composition_does_not_commute() {
    let (a, b) = (mat2([(1, 1), (2, 1), (3, 1), (4, 1)]), mat2([(0, 1), (1, 1), (1, 1), (0, 1)]));
    assert_ne!(rat_mul(&a, &b), rat_mul(&b, &a));
}

#[test]
fn tier2_f09_boundary_swap_squared_is_the_identity() {
    let swap = mat2([(0, 1), (1, 1), (1, 1), (0, 1)]);
    assert_eq!(rat_mul(&swap, &swap), rat_eye(2));
}

#[test]
fn tier2_f10_mutation_back_edge_and_self_loop_are_cycles() {
    let nodes = dag().g("nodes").items();
    for (from, to) in [("DER-02", "DER-01"), ("DER-01", "DER-01")] {
        let mut edges = dag().g("edges").items().to_vec();
        edges.push(J::obj(vec![("from", J::s(from)), ("to", J::s(to)), ("kind", J::s("derives"))]));
        assert!(check_dag_cycles(nodes, &edges).is_err_and(|e| e.contains("Cycle detected")), "{from} -> {to}");
    }
}

#[test]
fn tier2_f11_unregistered_module_is_not_in_the_inventory() {
    assert!(!inventory().iter().any(|e| e.g("module").as_str() == Some("WitnessedDifference.NonExistentModule")));
}

#[test]
fn tier2_f12_boundary_perfected_and_conditional_lists_are_disjoint() {
    let perfected: BTreeSet<&str> = audit().g("perfected_nodes").items().iter().map(text).collect();
    assert!(audit().g("conditionally_perfected_nodes").items().iter().all(|n| !perfected.contains(text(n))));
}

#[test]
fn tier2_f12_boundary_no_node_named_owe_99() {
    assert!(!id_set(dag().g("nodes")).contains("OWE-99"));
}

#[test]
fn tier2_f12_boundary_terms_catalog_providers_are_owe_or_img() {
    for (adm, provider) in dag().g("terms_catalog").members() {
        assert!(text(provider).starts_with("OWE-") || text(provider).starts_with("IMG-"), "{adm}");
    }
}

#[test]
fn tier2_f12_boundary_audit_summary_total() {
    assert_eq!(summary("total_nodes"), Some(4793));
}

#[test]
fn tier2_f13_boundary_corrupted_json_is_refused() {
    assert!(J::parse("{ corrupted json : true").is_err());
}

#[test]
fn tier2_f13_boundary_missing_receipt_file() {
    assert!(!Source::repo().is_file("docs/non_existent_module_verification.json"));
}

#[test]
fn tier2_f13_boundary_every_module_has_at_least_one_theorem() {
    for e in inventory() {
        assert!(e.g("theorems_checked").as_i64().unwrap() > 0);
    }
}

#[test]
fn tier2_f14_boundary_case_insensitive_forbidden_terms() {
    for bad in ["PROVES", "Guarantees", "UNIVERSAL", "Clearly"] {
        assert!(forbidden_term(bad).is_some(), "{bad}");
    }
    assert_eq!(FORBIDDEN_PHRASES.len(), 21);
}

#[test]
fn tier2_f14_boundary_word_boundary_detection() {
    // "improve" must not trigger the entry inside it
    assert!(forbidden_term("improve").is_none());
    assert!(forbidden_term(&["pro", "ve"].concat()).is_some());
}

#[test]
fn tier2_f14_boundary_unhedged_claim_fails_closed() {
    let sentence = format!("This formal theorem {} the result.", ["pro", "ves"].concat());
    assert!(scan_forbidden_terms(&sentence, "test context").is_err_and(|e| e.contains("Claim Hygiene forbidden term")));
}

#[test]
fn tier2_f14_boundary_continuum_claim_refusal() {
    let scope = text(dag().g("claim_hygiene_scope").g("does_not_support")).to_lowercase();
    assert!(scope.contains("continuous") || scope.contains("continuum"));
}

#[test]
fn tier2_f14_boundary_owe_12_is_not_perfected() {
    assert_ne!(classification("OWE-12"), "PERFECTED");
}

// ===========================================================================
// Tier 3: cross-feature interactions
// ===========================================================================

#[test]
fn tier3_cross01_trotter_matrix_feeds_its_characteristic_polynomial() {
    let cp = charpoly_faddeev_leverrier(&trotter_m1().matrix);
    assert_eq!(cp.len(), 9);
    assert!(eval_poly(&cp, &trotter_m1().rayleigh_stag).is_zero());
}

#[test]
fn tier3_cross02_compensated_budget_under_step_transitions() {
    let c = costs(1, 2, 3, 1).unwrap();
    let compensated = evaluate_budget_compensation(10, c, (1, 1, 1, 2)).unwrap().compensated_budget;
    let mut hw = HWorldState::new(0, &[], &[], compensated);
    let mut rep = hw.to_represented();
    for cost in [c.c_adm, c.c_ev] {
        hw = step_hworld(&hw, &Event::Datum, cost).unwrap();
        rep = step_represented(&rep, &Event::Datum, cost).unwrap();
        assert_eq!(hw.to_represented(), rep);
    }
}

#[test]
fn tier3_cross03_schedule_state_and_one_transport_step() {
    assert_eq!(GuardedSchedule::new(3).unwrap().execute(&FIVE_GATES[..3]).unwrap().0, "ACTIVE");
    let v = transport_step(&[r(1, 1), r(0, 1)], &hundredths([90, 10, 10, 90]));
    assert_eq!(v, vec![r(9, 10), r(1, 10)]);
}

#[test]
fn tier3_cross04_simplified_pair_sizes_a_gram_entry() {
    let (a, b) = simplify_pair(&pair(&["u1", "u2"], &["v1"]));
    let dim = a.len() + b.len();
    assert_eq!(gram_matrix(&[vec![(1, 0); dim]])[0][0], (dim as i64, 0));
}

#[test]
fn tier3_cross06_acyclic_dag_matches_the_audit_node_census() {
    assert_eq!(Some(dag_order().len() as i64), summary("total_nodes"));
}

#[test]
fn tier3_cross07_first_ten_receipts_count_and_axioms() {
    for entry in &inventory()[..10] {
        let deps = receipt_of(entry).g("dependencies").members();
        assert_eq!(Some(deps.len() as i64), entry.g("theorems_checked").as_i64());
        for (_, axioms) in deps {
            assert!(!axioms.items().iter().any(|a| matches!(a.as_str(), Some("sorryAx") | Some("Classical.choice"))));
        }
    }
}

#[test]
fn tier3_cross08_audit_node_titles_pass_claim_hygiene() {
    for node in audit().g("nodes").items() {
        scan_forbidden_terms(text(node.g("title")), &format!("Node {} title", text(node.g("id")))).unwrap();
    }
}

#[test]
fn tier3_cross09_owe_12_is_owed_and_non_perfected_in_the_audit() {
    let owe12 = audit().g("nodes").items().iter().find(|n| n.g("id").as_str() == Some("OWE-12")).unwrap();
    assert_eq!(owe12.g("bucket").as_str(), Some("OWED"));
    assert_eq!(owe12.g("classification").as_str(), Some("NON_PERFECTED"));
}

#[test]
fn tier3_cross10_scope_says_constructive_and_refuses_the_continuum() {
    let scope = dag().g("claim_hygiene_scope");
    assert!(text(scope.g("supports")).to_lowercase().contains("constructive"));
    let not_supported = text(scope.g("does_not_support")).to_lowercase();
    assert!(not_supported.contains("continuous") || not_supported.contains("continuum"));
}

// ===========================================================================
// Tier 4: workflows
// ===========================================================================

#[test]
fn tier4_scenario01_dag_and_tripartite_audit_census() {
    assert_eq!(dag_order().len(), 4793);
    assert_eq!(bucket_counts(), (2092, 2691, 10));
    assert_eq!(admission_edges(), 4969);
    assert_eq!(dag().g("edges").items().len(), 11197);
    assert_eq!(summary("perfected_count"), Some(942));
    assert_eq!(summary("conditionally_perfected_count"), Some(20));
    assert_eq!(summary("non_perfected_count"), Some(3831));
}

#[test]
fn tier4_scenario02_budget_compensated_replay() {
    // aux = 2*5 + 3*10 + 4*5 = 60, events = 20, total = 80
    let res = comp(20, (2, 3, 4, 1), (5, 10, 5, 20));
    assert_eq!((res.aux_cost, res.compensated_budget, res.admissible), (60, 80, true));
    let mut hw = HWorldState::new(0, &[], &[], 80);
    let mut rep = hw.to_represented();
    for _ in 0..10 {
        hw = step_hworld(&hw, &Event::Datum, 3).unwrap();
        rep = step_represented(&rep, &Event::Datum, 3).unwrap();
        assert_eq!(hw.to_represented(), rep);
    }
    assert_eq!((hw.data, hw.budget), (10, 50));
}

#[test]
fn tier4_scenario03_trotter_zero_modes_and_closed_forms() {
    let t = trotter_m1();
    assert_eq!(t.dim, 8);
    assert_eq!(t.rayleigh_stag, r(-1, 706440));
    let cp = charpoly_faddeev_leverrier(&t.matrix);
    assert!(cp[0].is_zero() && cp[1].is_zero() && cp[2].is_zero() && !cp[3].is_zero());
    let ray2 = trotter_closed_form_m2(&tenth()).unwrap();
    assert_eq!(ray2, big("-35281", "90644998440"));
    assert!(t.rayleigh_stag.abs() > ray2.abs());
}

#[test]
fn tier4_scenario04_transport_composition_and_cochain_identities() {
    let f = d1(d0([3, 7, 11, 19]));
    assert_eq!(f, [0, 0, 0, 0]);
    assert_eq!(bianchi_sum(f), 0);
    // thirteen compositions of a substochastic step stay within norm 1
    let step = hundredths([95, 2, 1, 94]);
    let mut composed = rat_eye(2);
    for _ in 0..13 {
        composed = rat_mul(&composed, &step);
    }
    assert!(operator_norm_inf(&composed) <= Rat::one());
}

#[test]
fn tier4_scenario05_claim_hygiene_and_receipt_gate() {
    // 1. titles and descriptions of the three top-level JSON artifacts
    for (name, data) in [("DAG", dag()), ("Audit", audit()), ("GapCatalog", &artifacts().gap_catalog)] {
        scan_forbidden_terms(text(data.g("title")), &format!("{name} title")).unwrap();
        scan_forbidden_terms(text(data.g("description")), &format!("{name} description")).unwrap();
    }
    // 2. receipt inventory census
    let mut total = 0;
    for entry in inventory() {
        let rec = receipt_of(entry);
        assert!(rec.g("verified").truthy());
        total += entry.g("theorems_checked").as_i64().unwrap();
        for (_, axioms) in rec.g("dependencies").members() {
            assert!(!axioms.items().iter().any(|a| matches!(a.as_str(), Some("sorryAx") | Some("Classical.choice"))));
        }
    }
    assert_eq!((inventory().len(), total), (964, 23105));
    // 3. historical and current bridge obligations are not perfected
    for id in ["OWE-05", "OWE-06", "OWE-07", "OWE-08", "OWE-09", "OWE-10", "OWE-12", "OWE-13", "OWE-14", "OWE-15", "OWE-16", "OWE-17"] {
        assert_ne!(classification(id), "PERFECTED", "{id}");
    }
}

#[test]
fn tier4_scenario06_wdp_lean_files_and_education_levels() {
    let src = Source::repo();
    // 1. every registered lean4/WitnessedDifference file exists and is bound to a DAG node
    let wdp_files: BTreeSet<&str> =
        inventory().iter().map(|e| text(e.g("source"))).filter(|f| f.starts_with("lean4/WitnessedDifference/")).collect();
    assert_eq!(wdp_files.len(), 517);
    let mut bound: BTreeSet<&str> = BTreeSet::new();
    for n in dag().g("nodes").items() {
        let artifacts = n.g("artifacts");
        bound.extend(artifacts.g("lean_file").as_str());
        bound.extend(artifacts.g("lean_files").items().iter().filter_map(J::as_str));
    }
    for rel in &wdp_files {
        assert!(src.is_file(rel), "missing {rel}");
        assert!(bound.contains(rel), "{rel} is bound to no node");
    }
    // 2. the 25 level files and the three domain registers of the education package
    let levels = src.path("education/8_witnessed_difference_programme/levels");
    let level_files: Vec<_> = std::fs::read_dir(&levels)
        .unwrap()
        .flatten()
        .filter(|e| {
            let name = e.file_name().to_string_lossy().into_owned();
            name.starts_with("level_") && name.ends_with(".md")
        })
        .collect();
    assert_eq!(level_files.len(), 25);
    for f in level_files {
        assert!(f.metadata().unwrap().len() > 0);
    }
    for sub in ["coda", "prime", "ddc"] {
        assert!(levels.join(sub).is_dir(), "{sub}");
    }
}

// Not carried from the Python suite, each because nothing was computed:
//   tier1 f02 zero_mode_multiplicity_law (4 M - 1 against literals), m2 and m3
//   characteristic_polynomial_roots (a*num - b*den with a = den and b = num),
//   total_degree_census (sums of literals); tier1 f06 commutative_monoid_laws (sorting two
//   concatenations of literals); tier1 f08 tetrahedral_cochain lengths (fixed by the types);
//   tier1 f09 three_axis_genesis_verdict_record (a literal record read back);
//   tier2 f02 spectrum_m4_extrapolation_bound and eval_cleared_identity (literal products);
//   tier2 f07 zero_vector_degenerate_norm (same as the tier 1 zero vector test) and
//   non_hermitian_pairing_refusal (a number against its conjugate); tier2 f08
//   flat_hinge_zero_deficit (same as tier 1), non_orientable_coboundary_refusal (1+1+1+1 != 0)
//   and scale_invariance_dichotomy (one call compared with itself); tier2 f10
//   dropping_single_admission_edge, bucket_tampering, duplicate_edge_introduction (lengths of
//   edited lists; no validator was called); tier2 f11 source_sha256_tampering,
//   theorem_removal, forbidden_axiom_classical_choice, forbidden_axiom_sorry (literal lists);
//   tier2 f12 missing_bridge_obligation (69 - 1 = 68); tier2 f13
//   extra_unregistered_theorem (the total again) and axiom_widening_rejection (literal sets);
//   tier3 cross05 (the exactness test again with an identity product).
// The validator refusals those names describe are tested in test_dag_mutations.rs and
// test_adversarial_dag_stress.rs against the real validator.
