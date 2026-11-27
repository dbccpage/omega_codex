//! Finite reasoning, incidence, rejection-reuse, relation and transfer checks.
//!
//! Port of `code/python/src/wdp/standalone_calculi/witnessed_reasoning.py`.
//! Reconstructed from the Python and, where the Python used literals, from the
//! cited Lean modules in `lean4/WitnessedDifference/`. Each check runs on the
//! finite data given; none of them proves the Lean theorem it is named after.
//!
//! Differences from the Python:
//! - `verify_triangle_incidence_and_betti`: the Python used literal ranks
//!   (2 and 1) for the boundary maps. Here the ranks are computed from the
//!   boundary matrices by exact elimination.
//! - `verify_local_recoverability_and_no_signalling`: the Python decided
//!   `dumpRight` was not recoverable by comparing two literal tuples. Here the
//!   map `Composition.dumpRight` is evaluated on all of `Bool × Bool` and
//!   injectivity is checked; the swap kernel's column sums are checked too.
//! - `verify_kraus_instrument_adapter`: the Python returned literal matrices
//!   and vectors, and its prepare-instrument (`[[0,0],[1,0]]` on outcome
//!   false) is not the one in `InstrumentAdapter.lean`. Here `ludersK` and
//!   `prepareK` are the Lean definitions; completeness, the effects `K†K` and
//!   the post-measurement vectors on `(0, 1)` for outcome true are computed.
//! - `verify_observer_lift_fiber_compatibility`: an observed report missing for
//!   a queried index is refused (the Python raised `KeyError`). Note that once
//!   empty allowed-report sets are refused, "compatible" and "lifted" can
//!   differ only for queried indices outside `queries`, so that comparison is a
//!   weak check.

use super::outcome::{refuse, Outcome, RefusalCode};
use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};
use std::collections::{BTreeMap, BTreeSet};

// ===========================================================================
// 1. WitnessedReasoning (TFQ-0702)
// ===========================================================================

/// Horn rule `premises -> conclusion`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HornRule<A> {
    pub premises: Vec<A>,
    pub conclusion: A,
}

/// Finite Horn theory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HornTheory<A: Ord> {
    pub universe: Vec<A>,
    pub facts: BTreeSet<A>,
    pub rules: Vec<HornRule<A>>,
}

/// Least fixed point of forward rule application from the facts.
pub fn compute_derivable_closure<A: Ord + Clone>(theory: &HornTheory<A>) -> BTreeSet<A> {
    let mut derived = theory.facts.clone();
    let mut changed = true;
    while changed {
        changed = false;
        for rule in &theory.rules {
            if !derived.contains(&rule.conclusion) && rule.premises.iter().all(|p| derived.contains(p)) {
                derived.insert(rule.conclusion.clone());
                changed = true;
            }
        }
    }
    derived
}

/// `valuation` contains the facts and is closed under every rule.
pub fn check_model<A: Ord>(theory: &HornTheory<A>, valuation: &BTreeSet<A>) -> bool {
    theory.facts.is_subset(valuation)
        && theory.rules.iter().all(|r| {
            !(r.premises.iter().all(|p| valuation.contains(p)) && !valuation.contains(&r.conclusion))
        })
}

/// Each atom of `trace` is a fact or the conclusion of a rule whose premises
/// appeared earlier in the trace.
pub fn verify_checked_trace<A: Ord + Clone>(theory: &HornTheory<A>, trace: &[A]) -> bool {
    let mut known: BTreeSet<A> = BTreeSet::new();
    for atom in trace {
        let is_fact = theory.facts.contains(atom);
        let fired = theory
            .rules
            .iter()
            .any(|r| r.conclusion == *atom && r.premises.iter().all(|p| known.contains(p)));
        if !(is_fact || fired) {
            return false;
        }
        known.insert(atom.clone());
    }
    true
}

/// The forward closure is a model and equals the intersection of all models
/// over the universe, checked over all `2^|U|` valuations (`|U| <= 12`).
pub fn verify_horn_closure_soundness_and_completeness<A: Ord + Clone>(
    theory: &HornTheory<A>,
) -> Outcome<BTreeSet<A>> {
    if theory.universe.len() > 12 {
        return refuse(
            RefusalCode::BudgetExhausted,
            "Universe cardinality exceeds exhaustive valuation bound (12)",
        );
    }
    let closure = compute_derivable_closure(theory);
    if !check_model(theory, &closure) {
        return refuse(RefusalCode::CertificateMismatch, "Least fixed-point closure failed model check");
    }
    let atoms = &theory.universe;
    let n = atoms.len();
    let mut entailed: BTreeSet<A> = atoms.iter().cloned().collect();
    for mask in 0u32..(1u32 << n) {
        let val: BTreeSet<A> = (0..n).filter(|i| (mask >> i) & 1 == 1).map(|i| atoms[i].clone()).collect();
        if check_model(theory, &val) {
            entailed = entailed.intersection(&val).cloned().collect();
        }
    }
    if entailed != closure {
        return refuse(
            RefusalCode::CertificateMismatch,
            "Forward Horn closure differs from intersection of all satisfying models",
        );
    }
    Ok(closure)
}

/// A decoder `report -> answer` exists on `worlds` iff no two worlds share a
/// report but differ in answer. Returns `(decodable, first colliding pair)`.
pub fn verify_report_collision_obstruction<W: Clone, R: Ord, Q: PartialEq>(
    worlds: &[W],
    report_map: impl Fn(&W) -> R,
    question_map: impl Fn(&W) -> Q,
) -> (bool, Option<(W, W)>) {
    let mut seen: BTreeMap<R, (W, Q)> = BTreeMap::new();
    for w in worlds {
        let rep = report_map(w);
        let ans = question_map(w);
        if let Some((prev_w, prev_ans)) = seen.get(&rep) {
            if *prev_ans != ans {
                return (false, Some((prev_w.clone(), w.clone())));
            }
        } else {
            seen.insert(rep, (w.clone(), ans));
        }
    }
    (true, None)
}

// ===========================================================================
// 2. ExecutableReasoning (TFQ-0691)
// ===========================================================================

/// Indexed Horn rule.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FiniteRule {
    pub premises: Vec<i64>,
    pub conclusion: i64,
}

/// Indexed finite theory over named atoms.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FiniteTheory {
    pub atoms: Vec<String>,
    pub facts: Vec<i64>,
    pub rules: Vec<FiniteRule>,
}

impl FiniteTheory {
    fn in_range(&self, i: i64) -> bool {
        i >= 0 && (i as u64) < self.atoms.len() as u64
    }

    /// Distinct non-empty atom names and all indices in range.
    pub fn is_valid(&self) -> bool {
        let names: BTreeSet<&String> = self.atoms.iter().collect();
        names.len() == self.atoms.len()
            && self.atoms.iter().all(|a| !a.is_empty())
            && self.facts.iter().all(|&f| self.in_range(f))
            && self
                .rules
                .iter()
                .all(|r| self.in_range(r.conclusion) && r.premises.iter().all(|&p| self.in_range(p)))
    }
}

/// One proof step: a fact (`rule == None`) or a rule application whose
/// premises point at earlier positions of the replayed list.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndexStep {
    pub conclusion: i64,
    pub rule: Option<i64>,
    pub premises: Vec<i64>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofCertificate {
    pub theory: FiniteTheory,
    pub goal: i64,
    pub steps: Vec<IndexStep>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelCertificate {
    pub theory: FiniteTheory,
    pub goal: i64,
    pub values: Vec<bool>,
}

/// `known[idx] == expected` pointwise for the step's premise positions.
pub fn check_references(known: &[i64], step_premise_indices: &[i64], rule_premises: &[i64]) -> bool {
    step_premise_indices.len() == rule_premises.len()
        && step_premise_indices.iter().zip(rule_premises).all(|(&idx, &atom)| {
            idx >= 0 && (idx as u64) < known.len() as u64 && known[idx as usize] == atom
        })
}

/// Check one step against the atoms derived so far.
pub fn check_step(theory: &FiniteTheory, known: &[i64], step: &IndexStep) -> bool {
    if !theory.in_range(step.conclusion) {
        return false;
    }
    match step.rule {
        None => theory.facts.contains(&step.conclusion) && step.premises.is_empty(),
        Some(r) => {
            if r < 0 || (r as u64) >= theory.rules.len() as u64 {
                return false;
            }
            let rule = &theory.rules[r as usize];
            step.conclusion == rule.conclusion && check_references(known, &step.premises, &rule.premises)
        }
    }
}

/// Replay steps after `known`; `None` at the first failing step.
pub fn replay_steps(theory: &FiniteTheory, known: &[i64], steps: &[IndexStep]) -> Option<Vec<i64>> {
    let mut acc = known.to_vec();
    for step in steps {
        if !check_step(theory, &acc, step) {
            return None;
        }
        acc.push(step.conclusion);
    }
    Some(acc)
}

fn certificate_header_ok(theory: &FiniteTheory, goal: i64, cert_theory: &FiniteTheory, cert_goal: i64) -> bool {
    theory.is_valid() && theory.in_range(goal) && cert_theory == theory && cert_goal == goal
}

/// Valid theory, matching header, and the replayed steps end at `goal`.
pub fn check_proof_certificate(theory: &FiniteTheory, goal: i64, cert: &ProofCertificate) -> bool {
    if !certificate_header_ok(theory, goal, &cert.theory, cert.goal) {
        return false;
    }
    matches!(replay_steps(theory, &[], &cert.steps), Some(r) if r.last() == Some(&goal))
}

/// Valid theory, matching header, and `values` is a model with `goal` false.
pub fn check_countermodel_certificate(theory: &FiniteTheory, goal: i64, cert: &ModelCertificate) -> bool {
    if !certificate_header_ok(theory, goal, &cert.theory, cert.goal) {
        return false;
    }
    let v = &cert.values;
    if v.len() != theory.atoms.len() || v[goal as usize] {
        return false;
    }
    theory.facts.iter().all(|&a| v[a as usize])
        && theory.rules.iter().all(|r| {
            !(r.premises.iter().all(|&p| v[p as usize]) && !v[r.conclusion as usize])
        })
}

/// Reachability theory: fact `start`, one rule `u -> v` per edge.
pub fn build_graph_theory(atoms: &[&str], edges: &[(i64, i64)], start: i64) -> FiniteTheory {
    FiniteTheory {
        atoms: atoms.iter().map(|s| s.to_string()).collect(),
        facts: vec![start],
        rules: edges
            .iter()
            .map(|&(u, v)| FiniteRule {
                premises: vec![u],
                conclusion: v,
            })
            .collect(),
    }
}

// ===========================================================================
// 3. GenesisIncidence (TFQ-0692)
// ===========================================================================

/// Boundary `d1` on edge coefficients `(01, 02, 12)` to vertex coefficients.
pub fn d1_boundary(x: &BigInt, y: &BigInt, z: &BigInt) -> (BigInt, BigInt, BigInt) {
    (-x - y, x - z, y + z)
}

/// Boundary of `w` times the 2-simplex `012`, in the edge basis `(01, 02, 12)`.
pub fn d2_boundary(w: &BigInt) -> (BigInt, BigInt, BigInt) {
    (w.clone(), -w, w.clone())
}

/// `max(0, dim C_k - rank d_k - rank d_{k+1})`.
pub fn betti_number(dim_c: usize, rank_in: usize, rank_out: usize) -> usize {
    dim_c.saturating_sub(rank_in).saturating_sub(rank_out)
}

/// Rank of an integer matrix over the rationals.
pub fn rational_rank(rows: &[Vec<BigInt>]) -> usize {
    let mut m: Vec<Vec<BigRational>> = rows
        .iter()
        .map(|r| r.iter().map(|v| BigRational::from_integer(v.clone())).collect())
        .collect();
    let ncols = m.first().map_or(0, Vec::len);
    let mut rank = 0;
    for col in 0..ncols {
        let Some(p) = (rank..m.len()).find(|&r| !m[r][col].is_zero()) else {
            continue;
        };
        m.swap(rank, p);
        let pivot_row = m[rank].clone();
        for r in 0..m.len() {
            if r != rank && !m[r][col].is_zero() {
                let f = &m[r][col] / &pivot_row[col];
                for (v, pv) in m[r].iter_mut().zip(&pivot_row) {
                    *v = &*v - &f * pv;
                }
            }
        }
        rank += 1;
    }
    rank
}

/// Simplicial family check: cells non-empty, strictly increasing, non-negative,
/// distinct; every vertex `0..=max` present; closed under deleting one vertex.
pub fn incidence_reading(cells: &[Vec<i64>]) -> Option<Vec<Vec<i64>>> {
    if cells.is_empty() {
        return None;
    }
    for c in cells {
        if c.is_empty() || c.iter().any(|&v| v < 0) || c.windows(2).any(|w| w[0] >= w[1]) {
            return None;
        }
    }
    let set: BTreeSet<&Vec<i64>> = cells.iter().collect();
    if set.len() != cells.len() {
        return None;
    }
    let max_v = cells.iter().flat_map(|c| c.iter()).copied().max()?;
    for v in 0..=max_v {
        if !set.contains(&vec![v]) {
            return None;
        }
    }
    for c in cells {
        if c.len() > 1 {
            for idx in 0..c.len() {
                let mut face = c.clone();
                face.remove(idx);
                if !set.contains(&face) {
                    return None;
                }
            }
        }
    }
    Some(cells.to_vec())
}

/// Result of [`verify_triangle_incidence_and_betti`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TriangleIncidenceReport {
    pub d1_image_rank: usize,
    pub d1_kernel_dim: usize,
    pub d2_rank: usize,
    pub cycle_betti: (usize, usize),
    pub filled_betti: (usize, usize, usize),
}

/// On the triangle: `d1 ∘ d2 = 0` for `w` in `-5..=5`; the incidence reading
/// accepts the hollow and filled triangle and rejects three malformed
/// families; the Betti numbers from the computed ranks are `(1, 1)` hollow
/// and `(1, 0, 0)` filled.
pub fn verify_triangle_incidence_and_betti() -> Outcome<TriangleIncidenceReport> {
    for w in -5i64..=5 {
        let (bx, by, bz) = d2_boundary(&BigInt::from(w));
        let image = d1_boundary(&bx, &by, &bz);
        if !(image.0.is_zero() && image.1.is_zero() && image.2.is_zero()) {
            return refuse(
                RefusalCode::CertificateMismatch,
                format!("Boundary-of-boundary d1(d2({w})) is non-zero"),
            );
        }
    }
    let cycle: Vec<Vec<i64>> = vec![vec![0], vec![1], vec![2], vec![0, 1], vec![0, 2], vec![1, 2]];
    let mut filled = cycle.clone();
    filled.push(vec![0, 1, 2]);
    if incidence_reading(&cycle).is_none() || incidence_reading(&filled).is_none() {
        return refuse(
            RefusalCode::CertificateMismatch,
            "Valid cycle or filled triangle simplices rejected by incidence_reading",
        );
    }
    let bad: [Vec<Vec<i64>>; 3] = [
        vec![vec![0], vec![1], vec![1, 0]],
        vec![vec![0], vec![1], vec![2], vec![0, 2], vec![1, 2], vec![0, 1, 2]],
        vec![vec![0], vec![1], vec![2], vec![0, 1], vec![0, 2], vec![1, 2], vec![0, 1]],
    ];
    if bad.iter().any(|f| incidence_reading(f).is_some()) {
        return refuse(
            RefusalCode::CertificateMismatch,
            "Invalid simplicial complex accepted by incidence_reading",
        );
    }

    // Matrices from the boundary maps: columns are images of basis vectors.
    let i = |v: i64| BigInt::from(v);
    let basis = [(i(1), i(0), i(0)), (i(0), i(1), i(0)), (i(0), i(0), i(1))];
    let cols: Vec<(BigInt, BigInt, BigInt)> = basis.iter().map(|(x, y, z)| d1_boundary(x, y, z)).collect();
    let d1_rows: Vec<Vec<BigInt>> = vec![
        cols.iter().map(|c| c.0.clone()).collect(),
        cols.iter().map(|c| c.1.clone()).collect(),
        cols.iter().map(|c| c.2.clone()).collect(),
    ];
    let col2 = d2_boundary(&i(1));
    let d2_rows: Vec<Vec<BigInt>> = vec![vec![col2.0], vec![col2.1], vec![col2.2]];
    let r1 = rational_rank(&d1_rows);
    let r2 = rational_rank(&d2_rows);

    let cycle_betti = (betti_number(3, 0, r1), betti_number(3, r1, 0));
    let filled_betti = (betti_number(3, 0, r1), betti_number(3, r1, r2), betti_number(1, r2, 0));
    if cycle_betti != (1, 1) || filled_betti != (1, 0, 0) {
        return refuse(
            RefusalCode::CertificateMismatch,
            "Betti numbers mismatch on unfilled or filled triangle",
        );
    }
    Ok(TriangleIncidenceReport {
        d1_image_rank: r1,
        d1_kernel_dim: 3 - r1,
        d2_rank: r2,
        cycle_betti,
        filled_betti,
    })
}

// ===========================================================================
// 4. RejectionReuse (TFQ-0696)
// ===========================================================================

pub type Pair = (BigInt, BigInt);

fn f01(p: &Pair) -> Pair {
    (&p.0 + &p.1, &p.0 - &p.1)
}

fn g10_int(q: &Pair) -> Pair {
    let two = BigInt::from(2);
    ((&q.0 + &q.1).div_floor(&two), (&q.0 - &q.1).div_floor(&two))
}

fn f12(q: &Pair) -> Pair {
    (q.0.clone(), &q.1 + &q.0)
}

fn g21(r: &Pair) -> Pair {
    (r.0.clone(), &r.1 - &r.0)
}

/// `f12 ∘ f01`: `(x, y) -> (x + y, 2x)`.
pub fn encode2(p: &Pair) -> Pair {
    f12(&f01(p))
}

/// `g10 ∘ g21`, with floor division by 2.
pub fn decode2(r: &Pair) -> Pair {
    g10_int(&g21(r))
}

/// `(9 - v) * 6 + 8`.
pub fn bare2_cost(v: &BigInt) -> BigInt {
    (BigInt::from(9) - v) * 6 + 8
}

/// `(9 - v - s) * 7 + s * 3 + 9`.
pub fn guarded2_cost(v: &BigInt, s: &BigInt) -> BigInt {
    (BigInt::from(9) - v - s) * 7 + s * 3 + 9
}

/// Result of [`verify_retraction_tower_and_pullback_reuse`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetractionReuseReport {
    pub c0_cardinality: usize,
    pub c2_cardinality: usize,
    pub maximal_guard_v1: BigInt,
}

/// On `{-1,0,1}^2`: `decode2 ∘ encode2 = id`, `encode2 ∘ decode2 = id` on the
/// image, and `x + y == d` iff the encoded first coordinate is `d`. For
/// `0 <= v <= 9`, `0 <= s <= 9 - v`: the closed forms `62 - 6v` and
/// `72 - 7v - 4s`, and the two threshold equivalences.
pub fn verify_retraction_tower_and_pullback_reuse(d_target: &BigInt) -> Outcome<RetractionReuseReport> {
    let pts: Vec<Pair> = [-1i64, 0, 1]
        .iter()
        .flat_map(|&x| [-1i64, 0, 1].iter().map(move |&y| (BigInt::from(x), BigInt::from(y))))
        .collect();
    let images: Vec<Pair> = pts.iter().map(encode2).collect();
    for (p, q) in pts.iter().zip(&images) {
        let d = decode2(q);
        if d != *p {
            return refuse(RefusalCode::CertificateMismatch, "Retraction decode2(encode2(p)) != p");
        }
        if encode2(&d) != *q {
            return refuse(RefusalCode::CertificateMismatch, "Section on image encode2(decode2(q)) != q");
        }
        if ((&d.0 + &d.1) == *d_target) != (q.0 == *d_target) {
            return refuse(
                RefusalCode::CertificateMismatch,
                "Pullback validity mismatch between level-2 and level-0 predicates",
            );
        }
    }
    for v in 0i64..10 {
        let vb = BigInt::from(v);
        if bare2_cost(&vb) != BigInt::from(62 - 6 * v) {
            return refuse(RefusalCode::CertificateMismatch, "bare_formula mismatch");
        }
        for s in 0i64..(10 - v) {
            let sb = BigInt::from(s);
            let g = guarded2_cost(&vb, &sb);
            if g != BigInt::from(72 - 7 * v - 4 * s) {
                return refuse(RefusalCode::CertificateMismatch, "guarded_formula mismatch");
            }
            if (g <= bare2_cost(&vb)) != (10 - v <= 4 * s) {
                return refuse(RefusalCode::CertificateMismatch, "operating_threshold mismatch");
            }
            if (&g + 6 <= bare2_cost(&vb)) != (16 - v <= 4 * s) {
                return refuse(RefusalCode::CertificateMismatch, "setup_threshold mismatch");
            }
        }
    }
    Ok(RetractionReuseReport {
        c0_cardinality: pts.len(),
        c2_cardinality: images.len(),
        maximal_guard_v1: guarded2_cost(&BigInt::from(1), &BigInt::from(8)),
    })
}

// ===========================================================================
// 5. RelationLaws (TFQ-0697)
// ===========================================================================

/// `(x, y')` such that some `y` has `(x, y) ∈ z`, `(y, y') ∈ step`, and `report[y'] == o`.
pub fn compose_relational_update<X: Ord + Clone, O: PartialEq>(
    z_rel: &BTreeSet<(X, X)>,
    step_rel: &BTreeSet<(X, X)>,
    report_map: &BTreeMap<X, O>,
    observed_report: &O,
) -> BTreeSet<(X, X)> {
    let mut out = BTreeSet::new();
    for (x, y) in z_rel {
        for (u, y2) in step_rel {
            if y == u && report_map.get(y2) == Some(observed_report) {
                out.insert((x.clone(), y2.clone()));
            }
        }
    }
    out
}

/// Result of [`verify_coordinate_retention_vs_overwrite`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetentionReport {
    pub current_state_projection: Vec<bool>,
    pub retained_decodable: bool,
    pub overwritten_decodable: bool,
}

/// On `{(F,F)}` versus `{(F,F),(T,F)}`: the current-state projections agree,
/// but only the first determines the initial coordinate.
pub fn verify_coordinate_retention_vs_overwrite() -> Outcome<RetentionReport> {
    let r_ret: BTreeSet<(bool, bool)> = [(false, false)].into_iter().collect();
    let r_over: BTreeSet<(bool, bool)> = [(false, false), (true, false)].into_iter().collect();
    let current = |r: &BTreeSet<(bool, bool)>| r.iter().map(|p| p.1).collect::<BTreeSet<bool>>();
    let unique_initial = |r: &BTreeSet<(bool, bool)>| r.iter().map(|p| p.0).collect::<BTreeSet<bool>>().len() == 1;
    if current(&r_ret) != current(&r_over) {
        return refuse(
            RefusalCode::CertificateMismatch,
            "Current-state projection sets should be identical ({False})",
        );
    }
    let retained = unique_initial(&r_ret);
    let overwritten = unique_initial(&r_over);
    if !retained || overwritten {
        return refuse(
            RefusalCode::CertificateMismatch,
            "Coordinate retention vs overwrite separation failed",
        );
    }
    Ok(RetentionReport {
        current_state_projection: current(&r_ret).into_iter().collect(),
        retained_decodable: retained,
        overwritten_decodable: overwritten,
    })
}

// ===========================================================================
// 6. TransferLaws (TFQ-0701)
// ===========================================================================

/// Result of [`verify_observer_lift_fiber_compatibility`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TransferReport<A> {
    pub compatible_states: Vec<i64>,
    pub verified_answer: Option<A>,
    pub abstain_required: bool,
}

/// Compatible states (visible value matches and every queried observed report
/// is allowed), compared with the lifted states (same, with any allowed
/// report on unqueried indices); a unique answer if the question is constant
/// on the compatible states, otherwise abstention.
#[allow(clippy::too_many_arguments)]
pub fn verify_observer_lift_fiber_compatibility<A: Ord + Clone>(
    states: &[i64],
    queries: &[i64],
    allowed_reports: impl Fn(i64, i64) -> BTreeSet<i64>,
    visible_map: impl Fn(i64) -> i64,
    visible_target: i64,
    queried_set: &BTreeSet<i64>,
    observed_partial_report: &BTreeMap<i64, i64>,
    question_map: impl Fn(i64) -> A,
) -> Outcome<TransferReport<A>> {
    if let Some(i) = queried_set.iter().find(|i| !observed_partial_report.contains_key(i)) {
        return refuse(
            RefusalCode::InvalidInput,
            format!("Queried index {i} has no observed report"),
        );
    }
    let mut compatible = Vec::new();
    let mut lifted = Vec::new();
    for &x in states {
        if queries.iter().any(|&i| allowed_reports(x, i).is_empty()) {
            return refuse(
                RefusalCode::InvalidInput,
                format!("State {x} has empty allowed report set for some query (violating h_fallback)"),
            );
        }
        let visible = visible_map(x) == visible_target;
        if visible
            && queried_set
                .iter()
                .all(|i| allowed_reports(x, *i).contains(&observed_partial_report[i]))
        {
            compatible.push(x);
        }
        if visible
            && queries.iter().all(|&i| {
                if queried_set.contains(&i) {
                    allowed_reports(x, i).contains(&observed_partial_report[&i])
                } else {
                    !allowed_reports(x, i).is_empty()
                }
            })
        {
            lifted.push(x);
        }
    }
    if compatible != lifted {
        return refuse(RefusalCode::CertificateMismatch, "compatible_iff_lifted equivalence failed");
    }
    let answers: BTreeSet<A> = compatible.iter().map(|&x| question_map(x)).collect();
    let verified_answer = if answers.len() == 1 {
        answers.iter().next().cloned()
    } else {
        None
    };
    Ok(TransferReport {
        compatible_states: compatible,
        verified_answer,
        abstain_required: answers.len() > 1,
    })
}

// ===========================================================================
// 7. Composition (TFQ-0688), InstrumentAdapter (TFQ-0694), ToleranceAdapter (TFQ-0700)
// ===========================================================================

/// Result of [`verify_local_recoverability_and_no_signalling`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompositionReport {
    pub dump_right_recoverable: bool,
    pub dump_right_collision: Option<((bool, bool), (bool, bool))>,
    pub no_signalling_ok: bool,
    pub marginal_left: (BigInt, BigInt),
    pub marginal_right: (BigInt, BigInt),
}

/// `Composition.dumpRight (p) = p.1` evaluated on all of `Bool × Bool`: it is
/// not injective, so not locally recoverable. For the joint table
/// `(2, 3, 5, 7)` and the swap kernel (columns summing to 1), applying the
/// kernel on one side leaves the other side's marginal unchanged.
pub fn verify_local_recoverability_and_no_signalling() -> Outcome<CompositionReport> {
    let dump_right = |p: (bool, bool)| p.0;
    let domain = [(false, false), (false, true), (true, false), (true, true)];
    let mut collision = None;
    'outer: for (k, &p) in domain.iter().enumerate() {
        for &q in &domain[k + 1..] {
            if dump_right(p) == dump_right(q) {
                collision = Some((p, q));
                break 'outer;
            }
        }
    }
    let recoverable = collision.is_none();

    let i = |v: i64| BigInt::from(v);
    let (p00, p01, p10, p11) = (i(2), i(3), i(5), i(7));
    let (ta, tb, tc, td) = (i(0), i(1), i(1), i(0));
    let kernel_ok = (&ta + &tc).is_one() && (&tb + &td).is_one() && [&ta, &tb, &tc, &td].iter().all(|v| !v.is_negative());
    let marg_left = (&p00 + &p01, &p10 + &p11);
    let marg_right = (&p00 + &p10, &p01 + &p11);
    let right = (
        &ta * &p00 + &tb * &p01,
        &tc * &p00 + &td * &p01,
        &ta * &p10 + &tb * &p11,
        &tc * &p10 + &td * &p11,
    );
    let left = (
        &ta * &p00 + &tb * &p10,
        &ta * &p01 + &tb * &p11,
        &tc * &p00 + &td * &p10,
        &tc * &p01 + &td * &p11,
    );
    let ml_after = (&right.0 + &right.1, &right.2 + &right.3);
    let mr_after = (&left.0 + &left.2, &left.1 + &left.3);
    let no_signalling = kernel_ok && ml_after == marg_left && mr_after == marg_right;
    if recoverable || !no_signalling {
        return refuse(RefusalCode::CertificateMismatch, "Composition no-signalling check failed");
    }
    Ok(CompositionReport {
        dump_right_recoverable: recoverable,
        dump_right_collision: collision,
        no_signalling_ok: no_signalling,
        marginal_left: marg_left,
        marginal_right: marg_right,
    })
}

/// 2x2 integer matrix `[[a, b], [c, d]]` (all entries of the Lean instruments
/// have zero imaginary part, so integers suffice and the adjoint is the transpose).
pub type Mat2 = [[i64; 2]; 2];

fn mat_t_mul(k: &Mat2) -> Mat2 {
    let mut out = [[0; 2]; 2];
    for (r, row) in out.iter_mut().enumerate() {
        for (c, slot) in row.iter_mut().enumerate() {
            *slot = (0..2).map(|j| k[j][r] * k[j][c]).sum();
        }
    }
    out
}

fn mul_vec(k: &Mat2, v: (i64, i64)) -> (i64, i64) {
    (k[0][0] * v.0 + k[0][1] * v.1, k[1][0] * v.0 + k[1][1] * v.1)
}

/// `InstrumentAdapter.ludersK`.
pub fn luders_k(o: bool) -> Mat2 {
    if o { [[0, 0], [0, 1]] } else { [[1, 0], [0, 0]] }
}

/// `InstrumentAdapter.prepareK`.
pub fn prepare_k(o: bool) -> Mat2 {
    if o { [[0, 1], [0, 0]] } else { [[1, 0], [0, 0]] }
}

/// Result of [`verify_kraus_instrument_adapter`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstrumentReport {
    pub both_complete: bool,
    pub same_effects: bool,
    pub post_vectors_differ: bool,
    pub post_luders_true: (i64, i64),
    pub post_prepare_true: (i64, i64),
}

/// For the Lean `ludersK` and `prepareK`: both satisfy `Σ_o K_o†K_o = I`,
/// their effects `K_o†K_o` agree for both outcomes, and on `(0, 1)` with
/// outcome true they give different post-measurement vectors.
pub fn verify_kraus_instrument_adapter() -> Outcome<InstrumentReport> {
    let complete = |k: fn(bool) -> Mat2| {
        let (e0, e1) = (mat_t_mul(&k(false)), mat_t_mul(&k(true)));
        let mut s = [[0; 2]; 2];
        for r in 0..2 {
            for c in 0..2 {
                s[r][c] = e0[r][c] + e1[r][c];
            }
        }
        s == [[1, 0], [0, 1]]
    };
    let both_complete = complete(luders_k) && complete(prepare_k);
    let same_effects = [false, true]
        .iter()
        .all(|&o| mat_t_mul(&luders_k(o)) == mat_t_mul(&prepare_k(o)));
    let post_l = mul_vec(&luders_k(true), (0, 1));
    let post_p = mul_vec(&prepare_k(true), (0, 1));
    let differ = post_l != post_p;
    if !(both_complete && same_effects && differ) {
        return refuse(
            RefusalCode::CertificateMismatch,
            "InstrumentAdapter POVM non-uniqueness check failed",
        );
    }
    Ok(InstrumentReport {
        both_complete,
        same_effects,
        post_vectors_differ: differ,
        post_luders_true: post_l,
        post_prepare_true: post_p,
    })
}

/// Result of [`verify_tolerance_adapter_repair`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ToleranceReport {
    pub marginal_repaired: (BigInt, BigInt),
    pub l1_4_cost: BigInt,
    pub l1_2_defect: BigInt,
    pub post_repair_defect: BigInt,
}

/// `ToleranceAdapter.repairDist4`: shift `p00`, `p10` so the row marginal
/// becomes `q`; checks the repaired marginal is `q`, the four-entry `l1` cost
/// equals the marginal `l1` defect, and the defect after repair is zero.
pub fn verify_tolerance_adapter_repair(
    p00: &BigInt,
    p01: &BigInt,
    p10: &BigInt,
    p11: &BigInt,
    q0: &BigInt,
    q1: &BigInt,
) -> Outcome<ToleranceReport> {
    let marg = (p00 + p01, p10 + p11);
    let rep00 = p00 + (q0 - &marg.0);
    let rep10 = p10 + (q1 - &marg.1);
    let marg_rep = (&rep00 + p01, &rep10 + p11);
    let l1_4 = (&rep00 - p00).abs() + (&rep10 - p10).abs();
    let l1_2 = (&marg.0 - q0).abs() + (&marg.1 - q1).abs();
    let post = (&marg_rep.0 - q0).abs() + (&marg_rep.1 - q1).abs();
    if marg_rep != (q0.clone(), q1.clone()) || l1_4 != l1_2 || !post.is_zero() {
        return refuse(RefusalCode::CertificateMismatch, "ToleranceAdapter repair identity failed");
    }
    Ok(ToleranceReport {
        marginal_repaired: marg_rep,
        l1_4_cost: l1_4,
        l1_2_defect: l1_2,
        post_repair_defect: post,
    })
}
