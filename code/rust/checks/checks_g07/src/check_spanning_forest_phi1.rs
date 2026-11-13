//! Exact finite check: a spanning-forest oracle for Phi_1 against the repository's own
//! exact solver `omega_codex_kernels::wdp::exact_quotient_l1`, on seeded small weighted
//! graphs.
//!
//! Phi_1(c) = min over potentials s of D(s) = sum_e w_e |c_e - (s(v) - s(u))| for claims c
//! on the oriented edges (u, v) of a finite graph. TASK: that minimum. COMPARISON CLASS:
//! all rational potentials. COST MEASURE: the weighted L1 defect D.
//!
//! Oracle (written anew from the source description). D is a sum over connected
//! components, so each component is minimised separately. On one component the problem is
//! a linear program over a totally unimodular system, so a minimum is attained at a basic
//! solution: a potential that agrees with the claims on the edges of some spanning tree.
//! The oracle evaluates the zero potential first, then every spanning tree in
//! include-before-exclude edge order, keeping the first strict minimum, with every
//! enumeration step charged to a budget (default 10^6) whose exhaustion is a refusal.
//!
//! What is recomputed on 150 seeded graphs (the graphs CPython's `random.Random(4302)`
//! gave the Python script: 2 to 7 vertices, every pair an edge with probability 3/5 and a
//! random orientation, integer weights 1..1000, claims with denominators 1..3 and
//! numerators -12..12):
//!  1. oracle value = exact_quotient_l1 value, exactly, through `differential`, which runs
//!     both solvers and refuses a disagreement (R_ORACLE_DISAGREES);
//!  2. the oracle's potential attains its value, and the solver's potential attains the
//!     same value (both evaluated by the one defect function written here);
//!  3. the solver's certificate is accepted by `verify_quotient_certificate`;
//!  4. the oracle value is at most the defect of 20 seeded random potentials per graph;
//!  5. additivity over components: the oracle value is the sum of its component values,
//!     and on every graph with two or more components the solver value equals that sum.
//!
//! Refusal controls (each must be refused with its code): weight 0 and weight 1001
//! (R_WEIGHT_RANGE; the solver also refuses weight 0 with INVALID_INPUT); a claim on an
//! undeclared edge (R_UNDECLARED_EDGE); a loop edge (R_SCHEMA); a step budget of 5 on K4
//! (R_BUDGET_EXCEEDED); the triangle with claims 1, 1, 1 run through `differential` with
//! the claim on (0, 2) passed to the solver changed to 2 (R_ORACLE_DISAGREES); a solver
//! certificate with its value increased by 1, which the repository checker refuses
//! (CERTIFICATE_MISMATCH, recorded as R_REFERENCE_CERT_REFUSED). The Python control "a
//! float claim (R_NOT_EXACT)" has no counterpart: claims are exact rationals by type.
//!
//! Source: PFP at revision 8050c66900899771766f33e8f5fdd200b7dd9120, path
//! pfp_lab/core/obstruction.py with pfp_lab/tests/test_obstruction.py. Written anew;
//! nothing is imported from the legacy tree. The reference solver is an exact two-phase
//! simplex over Q, a different algorithm. Ported from scripts/check_spanning_forest_phi1.py.
//!
//! Admissions: weights integers 1..1000; at most 7 vertices; budget 10^6 steps; the
//! basic-solution argument for the oracle is the standard LP vertex argument, stated, not
//! shown here.
//!
//! A pass shows: agreement of two exact algorithms on these 150 graphs, attainment, the
//! repository certificate check, the sampled lower bounds, additivity, and every refusal.
//! A pass does not show: agreement on other graphs, any running-time statement, or
//! anything about the idempotent projection P_S of the source (not carried). DAG node
//! DER-51 (lean4/WitnessedDifference/Obstruction.lean).
//!
//! The oracle is always built; the comparison with the reference solver, and so the check
//! itself, needs the crate feature `wdp`.
//!
//! AuthorityEffect: None; finite rational check.

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};

pub type Rat = BigRational;
pub type Vertex = i64;
pub type Edge = (Vertex, Vertex);
pub type Claims = BTreeMap<Edge, Rat>;
pub type Potential = BTreeMap<Vertex, Rat>;

pub const LABEL: &str = "FINITE_COMPUTATION";
pub const SOURCE: &str = "PFP@8050c66900899771766f33e8f5fdd200b7dd9120";
pub const SEED: u64 = 4302;
pub const GRAPHS: i64 = 150;
pub const SAMPLES: usize = 20;
pub const DEFAULT_BUDGET: i64 = 1_000_000;

#[derive(Clone, Debug, PartialEq)]
pub struct Refusal {
    pub code: &'static str,
    pub detail: String,
}

fn require(cond: bool, code: &'static str, detail: impl FnOnce() -> String) -> Result<(), Refusal> {
    if cond {
        Ok(())
    } else {
        Err(Refusal { code, detail: detail() })
    }
}

pub fn rat(n: i64, d: i64) -> Rat {
    BigRational::new(BigInt::from(n), BigInt::from(d))
}

// ------------------------------------------------------------------ the oracle

pub fn admit(vertices: &[Vertex], edges: &[Edge], weights: &[i64], claims: &Claims) -> Result<(), Refusal> {
    let none = String::new;
    require(vertices.iter().collect::<BTreeSet<_>>().len() == vertices.len(), "R_SCHEMA", none)?;
    require(edges.iter().collect::<BTreeSet<_>>().len() == edges.len(), "R_SCHEMA", none)?;
    for &(u, v) in edges {
        require(vertices.contains(&u) && vertices.contains(&v) && u != v, "R_SCHEMA", || format!("({u}, {v})"))?;
    }
    require(weights.len() == edges.len(), "R_SCHEMA", none)?;
    for &w in weights {
        require((1..=1000).contains(&w), "R_WEIGHT_RANGE", || w.to_string())?;
    }
    for key in claims.keys() {
        require(edges.contains(key), "R_UNDECLARED_EDGE", || format!("({}, {})", key.0, key.1))?;
    }
    Ok(())
}

fn claim(claims: &Claims, e: &Edge) -> Rat {
    claims.get(e).cloned().unwrap_or_else(Rat::zero)
}

/// D(s) = sum_e w_e |c_e - (s(v) - s(u))|; a missing claim is 0.
pub fn defect(edges: &[Edge], weights: &[i64], claims: &Claims, s: &Potential) -> Rat {
    let mut total = Rat::zero();
    for (e, &w) in edges.iter().zip(weights) {
        total += Rat::from_integer(BigInt::from(w)) * (claim(claims, e) - (&s[&e.1] - &s[&e.0])).abs();
    }
    total
}

/// Connected components, in the order of their first vertex.
pub fn components(vertices: &[Vertex], edges: &[Edge]) -> Vec<Vec<Vertex>> {
    let mut parent: BTreeMap<Vertex, Vertex> = vertices.iter().map(|&v| (v, v)).collect();
    fn root(parent: &BTreeMap<Vertex, Vertex>, mut x: Vertex) -> Vertex {
        while parent[&x] != x {
            x = parent[&x];
        }
        x
    }
    for &(u, v) in edges {
        let (a, b) = (root(&parent, u), root(&parent, v));
        if a != b {
            parent.insert(a, b);
        }
    }
    let mut groups: Vec<(Vertex, Vec<Vertex>)> = Vec::new();
    for &v in vertices {
        let r = root(&parent, v);
        match groups.iter_mut().find(|(g, _)| *g == r) {
            Some((_, members)) => members.push(v),
            None => groups.push((r, vec![v])),
        }
    }
    groups.into_iter().map(|(_, g)| g).collect()
}

pub struct Budget {
    pub remaining: i64,
}

impl Budget {
    pub fn new(steps: i64) -> Result<Budget, Refusal> {
        require(steps >= 1, "R_BUDGET", String::new)?;
        Ok(Budget { remaining: steps })
    }

    pub fn charge(&mut self) -> Result<(), Refusal> {
        require(self.remaining > 0, "R_BUDGET_EXCEEDED", String::new)?;
        self.remaining -= 1;
        Ok(())
    }
}

/// Spanning trees of one component (as lists of global edge indices), passed to `visit`
/// in include-before-exclude order; `edges` are the component's (index, edge) pairs.
pub fn spanning_trees(
    component: &[Vertex],
    edges: &[(usize, Edge)],
    budget: &mut Budget,
    visit: &mut dyn FnMut(&[usize]) -> Result<(), Refusal>,
) -> Result<(), Refusal> {
    if component.len() < 2 {
        return Ok(());
    }
    let needed = component.len() - 1;

    fn root(p: &BTreeMap<Vertex, Vertex>, mut x: Vertex) -> Vertex {
        while p[&x] != x {
            x = p[&x];
        }
        x
    }

    #[allow(clippy::too_many_arguments)]
    fn extend(
        index: usize,
        chosen: &mut Vec<usize>,
        parents: &BTreeMap<Vertex, Vertex>,
        needed: usize,
        edges: &[(usize, Edge)],
        budget: &mut Budget,
        visit: &mut dyn FnMut(&[usize]) -> Result<(), Refusal>,
    ) -> Result<(), Refusal> {
        budget.charge()?;
        if chosen.len() == needed {
            return visit(chosen);
        }
        if chosen.len() + (edges.len() - index) < needed {
            return Ok(());
        }
        let (i, (u, v)) = edges[index];
        let (ru, rv) = (root(parents, u), root(parents, v));
        if ru != rv {
            let mut joined = parents.clone();
            joined.insert(ru, rv);
            chosen.push(i);
            let r = extend(index + 1, chosen, &joined, needed, edges, budget, visit);
            chosen.pop();
            r?;
        }
        extend(index + 1, chosen, parents, needed, edges, budget, visit)
    }

    let parents: BTreeMap<Vertex, Vertex> = component.iter().map(|&x| (x, x)).collect();
    extend(0, &mut Vec::new(), &parents, needed, edges, budget, visit)
}

/// The potential that is 0 at the component's first vertex and agrees with the claims on
/// the tree edges.
pub fn tree_potential(component: &[Vertex], edges: &[Edge], tree: &[usize], claims: &Claims) -> Potential {
    let mut steps: BTreeMap<Vertex, Vec<(Vertex, Rat)>> = component.iter().map(|&x| (x, Vec::new())).collect();
    for &i in tree {
        let (u, v) = edges[i];
        let c = claim(claims, &(u, v));
        steps.get_mut(&u).expect("tree edge inside the component").push((v, c.clone()));
        steps.get_mut(&v).expect("tree edge inside the component").push((u, -c));
    }
    let mut pot: Potential = BTreeMap::new();
    pot.insert(component[0], Rat::zero());
    let mut stack = vec![component[0]];
    while let Some(x) = stack.pop() {
        for (y, d) in &steps[&x] {
            if !pot.contains_key(y) {
                let value = &pot[&x] + d;
                pot.insert(*y, value);
                stack.push(*y);
            }
        }
    }
    pot
}

/// (Phi_1, a potential attaining it, per-component values).
pub fn oracle(vertices: &[Vertex], edges: &[Edge], weights: &[i64], claims: &Claims, budget: i64) -> Result<(Rat, Potential, Vec<Rat>), Refusal> {
    admit(vertices, edges, weights, claims)?;
    let mut counter = Budget::new(budget)?;
    let mut total = Rat::zero();
    let mut potential = Potential::new();
    let mut parts = Vec::new();
    for comp in components(vertices, edges) {
        let local: Vec<(usize, Edge)> = edges.iter().copied().enumerate().filter(|(_, e)| comp.contains(&e.0)).collect();
        let local_edges: Vec<Edge> = local.iter().map(|&(_, e)| e).collect();
        let local_w: Vec<i64> = local.iter().map(|&(i, _)| weights[i]).collect();
        let mut best: Potential = comp.iter().map(|&x| (x, Rat::zero())).collect();
        let mut best_val = defect(&local_edges, &local_w, claims, &best);
        spanning_trees(&comp, &local, &mut counter, &mut |tree| {
            let cand = tree_potential(&comp, edges, tree, claims);
            let val = defect(&local_edges, &local_w, claims, &cand);
            if val < best_val {
                best = cand;
                best_val = val;
            }
            Ok(())
        })?;
        total += &best_val;
        potential.extend(best);
        parts.push(best_val);
    }
    Ok((total, potential, parts))
}

pub fn compare(oracle_value: &Rat, reference_value: &Rat) -> Result<bool, Refusal> {
    require(oracle_value == reference_value, "R_ORACLE_DISAGREES", || format!("{oracle_value} != {reference_value}"))?;
    Ok(true)
}

#[cfg(feature = "wdp")]
pub use with_reference::*;

#[cfg(feature = "wdp")]
mod with_reference {
    use super::*;
    use crate::check_complexity_small_instances::pyrandom::{PyRandom, P_0_5, P_0_6};
    use crate::pyjson::{obj, Style, J};
    use omega_codex_kernels::wdp::{exact_quotient_l1, verify_quotient_certificate, FiniteComplex, QuotientCertificate};

    pub struct Differential {
        pub value: Rat,
        pub potential: Potential,
        pub parts: Vec<Rat>,
        pub certificate: QuotientCertificate,
    }

    /// Oracle on `claims`, exact_quotient_l1 on `reference_claims` (default: the same
    /// claims), then the exact comparison.
    pub fn differential(vertices: &[Vertex], edges: &[Edge], weights: &[i64], claims: &Claims, reference_claims: Option<&Claims>) -> Result<Differential, Refusal> {
        let ref_claims = reference_claims.unwrap_or(claims);
        let (value, potential, parts) = oracle(vertices, edges, weights, claims, DEFAULT_BUDGET)?;
        let cx = FiniteComplex::new(vertices.to_vec(), edges.to_vec());
        let cochain: Vec<Rat> = edges.iter().map(|e| claim(ref_claims, e)).collect();
        let w: Vec<Rat> = weights.iter().map(|&w| rat(w, 1)).collect();
        let certificate = exact_quotient_l1(&cx, &cochain, Some(&w)).map_err(|r| Refusal { code: "R_REFERENCE_REFUSED", detail: r.to_string() })?;
        compare(&value, &certificate.value)?;
        Ok(Differential { value, potential, parts, certificate })
    }

    // ------------------------------------------------------------------ instances

    pub type Instance = (Vec<Vertex>, Vec<Edge>, Vec<i64>, Claims);

    pub fn random_graph(rng: &mut PyRandom) -> Instance {
        let n = rng.randint(2, 7);
        let vertices: Vec<Vertex> = (0..n).collect();
        let mut edges = Vec::new();
        for a in 0..n {
            for b in (a + 1)..n {
                if rng.random53() < P_0_6 {
                    edges.push(if rng.random53() < P_0_5 { (a, b) } else { (b, a) });
                }
            }
        }
        let weights: Vec<i64> = edges.iter().map(|_| rng.randint(1, 1000)).collect();
        let mut claims = Claims::new();
        for &e in &edges {
            let num = rng.randint(-12, 12);
            let den = rng.randint(1, 3);
            claims.insert(e, rat(num, den));
        }
        (vertices, edges, weights, claims)
    }

    pub type Counts = BTreeMap<String, i64>;

    pub fn compute() -> Result<Counts, Refusal> {
        let mut rng = PyRandom::new(SEED);
        let mut out = Counts::new();
        for k in [
            "graphs", "edges_total", "multi_component", "edgeless", "value_agree", "oracle_attains", "reference_attains",
            "reference_certificate_accepted", "sampled_lower_bound", "additive", "multi_component_reference_additive", "positive_value",
        ] {
            out.insert(k.to_string(), 0);
        }
        let add = |out: &mut Counts, k: &str, v: i64| *out.get_mut(k).expect("declared count") += v;
        for _ in 0..GRAPHS {
            let (vertices, edges, weights, claims) = random_graph(&mut rng);
            add(&mut out, "graphs", 1);
            add(&mut out, "edges_total", edges.len() as i64);
            let d = differential(&vertices, &edges, &weights, &claims, None)?;
            let cert = &d.certificate;
            let ref_pot: Potential = vertices.iter().copied().zip(cert.potential.iter().cloned()).collect();
            let multi = components(&vertices, &edges).len() > 1;
            add(&mut out, "multi_component", multi as i64);
            add(&mut out, "edgeless", edges.is_empty() as i64);
            add(&mut out, "positive_value", d.value.is_positive() as i64);
            add(&mut out, "value_agree", (d.value == cert.value) as i64);
            add(&mut out, "oracle_attains", (defect(&edges, &weights, &claims, &d.potential) == d.value) as i64);
            add(&mut out, "reference_attains", (defect(&edges, &weights, &claims, &ref_pot) == cert.value) as i64);
            add(&mut out, "reference_certificate_accepted", verify_quotient_certificate(cert).is_ok() as i64);
            let mut ok = true;
            for _ in 0..SAMPLES {
                let mut s = Potential::new();
                for &v in &vertices {
                    let num = rng.randint(-15, 15);
                    let den = rng.randint(1, 3);
                    s.insert(v, rat(num, den));
                }
                ok = ok && d.value <= defect(&edges, &weights, &claims, &s);
            }
            add(&mut out, "sampled_lower_bound", ok as i64);
            let sum: Rat = d.parts.iter().sum();
            add(&mut out, "additive", (sum == d.value) as i64);
            if multi {
                add(&mut out, "multi_component_reference_additive", (cert.value == sum) as i64);
            }
        }
        Ok(out)
    }

    /// One refusal control: name, the code it must be refused with (None: must be
    /// accepted), the code it was refused with (None: accepted).
    pub type ControlRow = (&'static str, Option<&'static str>, Option<String>);

    pub fn refusal_controls() -> Vec<ControlRow> {
        fn raised<T>(r: Result<T, Refusal>) -> Option<String> {
            r.err().map(|e| e.code.to_string())
        }
        let ones = |n: usize| vec![rat(1, 1); n];
        let mut rows: Vec<ControlRow> = Vec::new();
        let v = vec![0, 1, 2];
        let e = vec![(0, 1), (1, 2), (0, 2)];
        let c: Claims = e.iter().map(|&x| (x, rat(1, 1))).collect();
        rows.push(("weight_zero", Some("R_WEIGHT_RANGE"), raised(oracle(&v, &e, &[0, 1, 1], &c, DEFAULT_BUDGET))));
        rows.push(("weight_1001", Some("R_WEIGHT_RANGE"), raised(oracle(&v, &e, &[1001, 1, 1], &c, DEFAULT_BUDGET))));
        let cx = FiniteComplex::new(v.clone(), e.clone());
        let reference = exact_quotient_l1(&cx, &ones(3), Some(&[rat(0, 1), rat(1, 1), rat(1, 1)]));
        rows.push(("reference_weight_zero", Some("INVALID_INPUT"), reference.err().map(|r| r.code.as_str().to_string())));
        let mut bad = c.clone();
        bad.insert((2, 0), rat(1, 1));
        rows.push(("undeclared_edge", Some("R_UNDECLARED_EDGE"), raised(oracle(&v, &e, &[1, 1, 1], &bad, DEFAULT_BUDGET))));
        let mut looped = e.clone();
        looped.push((1, 1));
        rows.push(("loop_edge", Some("R_SCHEMA"), raised(oracle(&v, &looped, &[1, 1, 1, 1], &c, DEFAULT_BUDGET))));
        let k4v = vec![0, 1, 2, 3];
        let mut k4e = Vec::new();
        for a in 0..4 {
            for b in (a + 1)..4 {
                k4e.push((a, b));
            }
        }
        let k4c: Claims = k4e.iter().map(|&x| (x, rat(1, 1))).collect();
        rows.push(("budget_5_on_k4", Some("R_BUDGET_EXCEEDED"), raised(oracle(&k4v, &k4e, &[1; 6], &k4c, 5))));
        let mut shifted = c.clone();
        shifted.insert((0, 2), rat(2, 1));
        rows.push(("reference_claim_corrupted", Some("R_ORACLE_DISAGREES"), raised(differential(&v, &e, &[1, 1, 1], &c, Some(&shifted)))));
        rows.push(("reference_claims_equal_accepted", None, raised(differential(&v, &e, &[1, 1, 1], &c, None))));
        let forged = match exact_quotient_l1(&cx, &ones(3), Some(&ones(3))) {
            Ok(mut cert) => {
                cert.value += rat(1, 1);
                match verify_quotient_certificate(&cert) {
                    Ok(_) => None,
                    Err(r) if r.code.as_str() == "CERTIFICATE_MISMATCH" => Some("R_REFERENCE_CERT_REFUSED".to_string()),
                    Err(r) => Some(r.code.as_str().to_string()),
                }
            }
            Err(r) => Some(format!("no certificate to forge: {}", r.code.as_str())),
        };
        rows.push(("reference_cert_value_plus_one", Some("R_REFERENCE_CERT_REFUSED"), forged));
        rows
    }

    /// Expected counts. `refusals_refused` is 8: the Python script's ninth control (a
    /// float claim) cannot be written against the typed oracle.
    pub fn expected() -> Counts {
        [
            ("graphs", GRAPHS),
            ("value_agree", GRAPHS),
            ("oracle_attains", GRAPHS),
            ("reference_attains", GRAPHS),
            ("reference_certificate_accepted", GRAPHS),
            ("sampled_lower_bound", GRAPHS),
            ("additive", GRAPHS),
            ("multi_component", 29),
            ("positive_value", 90),
            ("edgeless", 13),
            ("edges_total", 830),
            ("refusals_refused", 8),
        ]
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect()
    }

    fn mismatch(count: &str, got: J, expected: J) -> J {
        obj(vec![("count", J::from(count)), ("got", got), ("expected", expected)])
    }

    /// Compare `computed` (default: `compute()`) with `expected` and run the refusal
    /// controls. Returns the report; its "ok" member is the verdict.
    pub fn run_checks(expected: &Counts, computed: Option<&Counts>) -> J {
        let got = match computed {
            Some(c) => c.clone(),
            None => match compute() {
                Ok(c) => c,
                Err(r) => {
                    return obj(vec![
                        ("ok", J::from(false)),
                        ("mismatches", J::Arr(vec![mismatch("compute", J::from(r.code), J::Null)])),
                        ("label", J::from(LABEL)),
                        ("source", J::from(SOURCE)),
                        ("results", obj::<&str>(vec![])),
                    ]);
                }
            },
        };
        let get = |k: &str| got.get(k).copied();
        let mut mism = Vec::new();
        for (k, &e) in expected {
            if k != "refusals_refused" && get(k) != Some(e) {
                mism.push(mismatch(k, J::from(get(k)), J::from(e)));
            }
        }
        if get("multi_component_reference_additive") != get("multi_component") {
            mism.push(mismatch("multi_component_reference_additive", J::from(get("multi_component_reference_additive")), J::from(get("multi_component"))));
        }
        for k in ["multi_component", "positive_value"] {
            if get(k).unwrap_or(0) == 0 {
                mism.push(mismatch(k, J::from(get(k)), J::from(">= 1")));
            }
        }
        let rows = refusal_controls();
        let mut refused = 0i64;
        for (name, code, raised) in &rows {
            if raised.as_deref() != *code {
                mism.push(mismatch(&format!("refusal:{name}"), J::from(raised.clone()), J::from(*code)));
            } else if code.is_some() {
                refused += 1;
            }
        }
        let exp_refused = expected.get("refusals_refused").copied();
        if Some(refused) != exp_refused {
            mism.push(mismatch("refusals_refused", J::from(refused), J::from(exp_refused)));
        }
        let mut results: Vec<(String, J)> = got.iter().map(|(k, &v)| (k.clone(), J::from(v))).collect();
        results.push((
            "refusals".to_string(),
            J::Arr(rows.iter().map(|(n, c, r)| obj(vec![("name", J::from(*n)), ("expected", J::from(*c)), ("raised", J::from(r.clone()))])).collect()),
        ));
        obj(vec![
            ("ok", J::from(mism.is_empty())),
            ("mismatches", J::Arr(mism)),
            ("label", J::from(LABEL)),
            ("source", J::from(SOURCE)),
            ("seed", J::from(SEED)),
            ("results", J::Obj(results)),
        ])
    }

    /// Prints the sorted JSON result and PASS (exit code 0) or FAIL (exit code 1).
    pub fn main() -> i32 {
        let r = run_checks(&expected(), None);
        println!("{}", r.dumps(Style::SORTED));
        let ok = r.get("ok") == Some(&J::Bool(true));
        println!("{}", if ok { "PASS" } else { "FAIL" });
        if ok {
            0
        } else {
            1
        }
    }
}

/// Without the `wdp` feature there is no reference solver to compare with: nothing is
/// checked, and the exit code is 2.
#[cfg(not(feature = "wdp"))]
pub fn main() -> i32 {
    eprintln!("check_spanning_forest_phi1: built without the `wdp` feature, so the reference solver exact_quotient_l1 is absent; nothing was checked");
    2
}
