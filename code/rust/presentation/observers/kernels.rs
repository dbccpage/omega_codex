//! Kernel order, image along a report map, report-level decision, and
//! answer transfer. Observers on a carrier `0..n` are readout vectors.

use super::finite::{canonical, factor_through, fiber_constant, merge, Res};
use std::collections::BTreeMap;

// ---------------------------------------------------------------------------
// DER-158 — `fm/lean/Math/WitnessedDifference/KernelJoin.lean`.
// Mirrors `Join`, `CommonInvariant`, `joinObserver`, `pairObserver`,
// `kernelLeBool`, and `join_equivalence`, `common_invariant_const_on_join`,
// `join_observer_common`, `join_observer_finest`, `join_is_least_upper_bound`,
// `nonconstant_common_iff_join_not_total`, `bool_nonconstant_same_kernel`,
// `fin3_join_total`, `fin3_common_invariant_constant`,
// `pair_observer_recovers_left`, `fin4_aligned_pair_recovers_parity`,
// `fin4_misaligned_pair_fails`, `kernel_le_not_identifiable_from_left_alone`,
// `kernel_le_not_identifiable_misaligned`, `kernel_le_decided_aligned`,
// `r3A_le_r3A`, `r3A_not_le_r3B`.
// Provenance: new (the Lean module reconstructs CW@15df75f
// `ObserverBridge.lean`; no Rust source at the pinned legacy revisions).
// `KernelLe O P` is `fiber_constant(O, P)`: O at least as fine as P. No
// minimum is claimed; the least upper bound is an order statement.
// ---------------------------------------------------------------------------

/// `KernelLe O P`: the kernel of `O` is inside the kernel of `P`.
pub fn kernel_le<A: Eq, B: Eq>(o: &[A], p: &[B]) -> Res<bool> {
    fiber_constant(o, p)
}

/// Classes of Lean `Join O P`; the label vector is `joinObserver O P`.
pub fn join_observer<A: Eq, B: Eq>(o: &[A], p: &[B]) -> Res<Vec<usize>> {
    if o.len() != p.len() {
        return Err("carrier length mismatch refused");
    }
    let mut labels: Vec<usize> = (0..o.len()).collect();
    for x in 0..o.len() {
        for y in 0..x {
            if o[x] == o[y] || p[x] == p[y] {
                merge(&mut labels, x, y);
            }
        }
    }
    Ok(canonical(&labels))
}

/// Lean `CommonInvariant O P R`.
pub fn is_common_invariant<A: Eq, B: Eq, C: Eq>(o: &[A], p: &[B], r: &[C]) -> Res<bool> {
    Ok(kernel_le(o, r)? && kernel_le(p, r)?)
}

pub fn is_constant<A: Eq>(r: &[A]) -> bool {
    r.windows(2).all(|w| w[0] == w[1])
}

/// Lean `pairObserver QB QA`.
pub fn pair_observer<A: Clone, B: Clone>(qb: &[A], qa: &[B]) -> Res<Vec<(A, B)>> {
    if qb.len() != qa.len() {
        return Err("carrier length mismatch refused");
    }
    Ok(qb.iter().cloned().zip(qa.iter().cloned()).collect())
}

/// Read `observer` at the relabelled occurrence `tau s`.
pub fn relabel<A: Clone>(observer: &[A], tau: &[usize]) -> Res<Vec<A>> {
    tau.iter().map(|&t| observer.get(t).cloned().ok_or("relabelling outside carrier refused")).collect()
}

// ---------------------------------------------------------------------------
// DER-118 — `fm/lean/Math/WitnessedDifference/UniversalImageDescent.lean`.
// Mirrors `allAlong`, `PropFiberConstant`, and `allAlong_adjunction`,
// `allAlong_sound`, `allAlong_maximal`, `allAlong_greatest_sound`,
// `allAlong_exact_iff`, `propFiberConstant_iff_descent`, `allAlong_comp`,
// `allAlong_and`, `allAlong_off_image`, `offImage_vacuous`,
// `mixed_fiber_exact_fails`, `disjunction_not_distributed`.
// Provenance: new (the Lean module reconstructs LGGR@0b026fa
// `AuthorityDescent.lean`; no Rust source at the pinned legacy revisions).
// Finite version: predicates are Bool vectors on `0..n` and `0..m`. An
// order statement about predicates along a given map; no authority reading.
// ---------------------------------------------------------------------------

/// `allAlong q A y := forall x, q x = y -> A x`, for every `y < m`.
pub fn all_along(q: &[usize], a: &[bool], m: usize) -> Res<Vec<bool>> {
    if q.len() != a.len() {
        return Err("carrier length mismatch refused");
    }
    if q.iter().any(|&y| y >= m) {
        return Err("report outside its carrier refused");
    }
    Ok((0..m).map(|y| (0..q.len()).all(|x| q[x] != y || a[x])).collect())
}

/// Pullback of a predicate on reports: `x |-> B (q x)`.
pub fn pullback(q: &[usize], b: &[bool]) -> Res<Vec<bool>> {
    q.iter().map(|&y| b.get(y).copied().ok_or("report outside its carrier refused")).collect()
}

/// Pointwise implication between predicates on one carrier.
pub fn entails(a: &[bool], b: &[bool]) -> Res<bool> {
    if a.len() != b.len() {
        return Err("carrier length mismatch refused");
    }
    Ok(a.iter().zip(b).all(|(&x, &y)| !x || y))
}

/// `candidate` is right adjoint to pullback at `A`: for every predicate `B`
/// on reports, `pullback B <= A` exactly when `B <= candidate`.
pub fn is_right_adjoint_value(q: &[usize], a: &[bool], candidate: &[bool]) -> Res<bool> {
    let m = candidate.len();
    for bits in super::finite::all_maps(m, 2)? {
        let b: Vec<bool> = bits.iter().map(|&v| v == 1).collect();
        if entails(&pullback(q, &b)?, a)? != entails(&b, candidate)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Lean `PropFiberConstant q A`.
pub fn prop_fiber_constant(q: &[usize], a: &[bool]) -> Res<bool> {
    fiber_constant(q, a)
}

// ---------------------------------------------------------------------------
// TFQ-0322 — `lean4/ProjectionObstruction/GaugeRigidity/DiscreteCoordinateL1.lean`.
// Mirrors `basisVector`, `CoordNatL1Axioms`, and `ce1_quadratic_not_l1_scalar`,
// `ce2_weighted_l1_not_uniform`, `ce3_cross_edge_coupling_not_edge_local`,
// `ce5_lp_not_homogeneous`, `edge_uniformity_collapses_two_edge_l1`,
// `list_weighted_sum_uniform`.
// Provenance: new (arithmetic cores only; no Rust source at the pinned
// legacy revisions). The node's prose about a comparison residual and an
// observer gauge is not in the Lean module and is not carried here.
// ---------------------------------------------------------------------------

/// Checked `w * sum x`: the uniform coordinate l1 gauge.
pub fn uniform_l1(w: u64, x: &[u64]) -> Res<u64> {
    let mut total: u64 = 0;
    for &v in x {
        total = total.checked_add(v).ok_or("l1 sum overflow refused")?;
    }
    w.checked_mul(total).ok_or("l1 weight overflow refused")
}

/// Checked `sum (w * x_i)`: the weight applied edge by edge.
pub fn edgewise_weighted_sum(w: u64, x: &[u64]) -> Res<u64> {
    let mut total: u64 = 0;
    for &v in x {
        let term = w.checked_mul(v).ok_or("l1 weight overflow refused")?;
        total = total.checked_add(term).ok_or("l1 sum overflow refused")?;
    }
    Ok(total)
}

/// Checked `sum (w_i * x_i)`.
pub fn weighted_l1(weights: &[u64], x: &[u64]) -> Res<u64> {
    if weights.len() != x.len() {
        return Err("weight length mismatch refused");
    }
    let mut total: u64 = 0;
    for (&w, &v) in weights.iter().zip(x) {
        let term = w.checked_mul(v).ok_or("l1 weight overflow refused")?;
        total = total.checked_add(term).ok_or("l1 sum overflow refused")?;
    }
    Ok(total)
}

/// Checked `sum x_i^2`.
pub fn quadratic_gauge(x: &[u64]) -> Res<u64> {
    let mut total: u64 = 0;
    for &v in x {
        let term = v.checked_mul(v).ok_or("square overflow refused")?;
        total = total.checked_add(term).ok_or("square sum overflow refused")?;
    }
    Ok(total)
}

/// For a proposed scalar `w`, a pair `(x, y)` at which
/// `gauge [x, y] != w * (x + y)`, searched over `0..=bound`.
pub fn scalar_l1_refutation(
    gauge: impl Fn(&[u64]) -> Res<u64>,
    w: u64,
    bound: u64,
) -> Res<Option<(u64, u64)>> {
    for x in 0..=bound {
        for y in 0..=bound {
            if gauge(&[x, y])? != uniform_l1(w, &[x, y])? {
                return Ok(Some((x, y)));
            }
        }
    }
    Ok(None)
}

/// `h(1,1) + h(0,0) - h(1,0) - h(0,1)`: zero for every edge-local
/// `h a b = f a + g b`, so a nonzero value refutes edge locality (ce3).
pub fn mixed_second_difference(h: impl Fn(u64, u64) -> Res<u64>) -> Res<i128> {
    let plus = (h(1, 1)? as i128).checked_add(h(0, 0)? as i128).ok_or("difference overflow refused")?;
    let minus = (h(1, 0)? as i128).checked_add(h(0, 1)? as i128).ok_or("difference overflow refused")?;
    plus.checked_sub(minus).ok_or("difference overflow refused")
}

/// The four fields of Lean `CoordNatL1Axioms k` for a gauge, checked on all
/// vectors with entries in `0..=bound` (a bounded check of the axioms).
pub fn coord_l1_axioms_hold(gauge: impl Fn(&[u64]) -> Res<u64>, k: usize, bound: u64) -> Res<bool> {
    let basis = |i: usize, n: u64| -> Vec<u64> { (0..k).map(|j| if j == i { n } else { 0 }).collect() };
    if gauge(&vec![0; k])? != 0 {
        return Ok(false);
    }
    let vectors: Vec<Vec<u64>> = super::finite::all_maps(k, bound as usize + 1)?
        .into_iter()
        .map(|v| v.into_iter().map(|e| e as u64).collect())
        .collect();
    for x in &vectors {
        for y in &vectors {
            if x.iter().zip(y).all(|(&a, &b)| a == 0 || b == 0) {
                let sum: Vec<u64> = x.iter().zip(y).map(|(&a, &b)| a + b).collect();
                let split = gauge(x)?.checked_add(gauge(y)?).ok_or("gauge overflow refused")?;
                if gauge(&sum)? != split {
                    return Ok(false);
                }
            }
        }
    }
    for i in 0..k {
        for n in 0..=bound {
            let scaled = n.checked_mul(gauge(&basis(i, 1))?).ok_or("gauge overflow refused")?;
            if gauge(&basis(i, n))? != scaled {
                return Ok(false);
            }
        }
        if gauge(&basis(i, 1))? != gauge(&basis(0, 1))? {
            return Ok(false);
        }
    }
    Ok(true)
}

// ---------------------------------------------------------------------------
// TFQ-0323, TFQ-0324 —
// `lean4/ProjectionObstruction/Factorization/AuthorizationBoundary.lean`.
// Mirrors `FactorsThrough`, `FiberConstant`, `decideFromSection`, `withExtra`,
// `pNeg`/`validNeg`, `pPos`/`validPos`/`sPos`, and `no_report_decision`,
// `report_decision_if_fiber_constant`, `negative_fiber`, `negative_model`,
// `positive_fiber_constant`, `positive_model`, `extra_recovers_negative`.
// Provenance: new (no Rust source at the pinned legacy revisions).
// ---------------------------------------------------------------------------

/// Lean `FactorsThrough p valid decide`.
pub fn factors_through(p: &[usize], valid: &[bool], decide: &[bool]) -> Res<bool> {
    if p.len() != valid.len() {
        return Err("carrier length mismatch refused");
    }
    if p.iter().any(|&m| m >= decide.len()) {
        return Err("report outside its carrier refused");
    }
    Ok((0..p.len()).all(|x| decide[p[x]] == valid[x]))
}

/// Two points with one report and different validity (`negative_fiber`).
pub fn mixed_fiber(p: &[usize], valid: &[bool]) -> Res<Option<(usize, usize)>> {
    if p.len() != valid.len() {
        return Err("carrier length mismatch refused");
    }
    for x in 0..p.len() {
        for y in 0..x {
            if p[x] == p[y] && valid[x] != valid[y] {
                return Ok(Some((y, x)));
            }
        }
    }
    Ok(None)
}

/// Lean `decideFromSection`: refused unless `s` is a section of `p`.
pub fn decide_from_section(p: &[usize], s: &[usize], valid: &[bool]) -> Res<Vec<bool>> {
    if p.len() != valid.len() {
        return Err("carrier length mismatch refused");
    }
    for (m, &x) in s.iter().enumerate() {
        if p.get(x) != Some(&m) {
            return Err("not a section of the report map: refused");
        }
    }
    Ok(s.iter().map(|&x| valid[x]).collect())
}

/// Every report-only decider that reproduces `valid` (none on a mixed fibre).
pub fn report_deciders(p: &[usize], valid: &[bool], reports: usize) -> Res<Vec<Vec<bool>>> {
    let mut found = Vec::new();
    for bits in super::finite::all_maps(reports, 2)? {
        let decide: Vec<bool> = bits.iter().map(|&v| v == 1).collect();
        if factors_through(p, valid, &decide)? {
            found.push(decide);
        }
    }
    Ok(found)
}

/// Lean `withExtra`: the decider also reads an added input.
pub fn with_extra<E: Clone>(
    p: &[usize],
    extra: &[E],
    k: impl Fn(usize, &E) -> bool,
) -> Res<Vec<bool>> {
    if p.len() != extra.len() {
        return Err("carrier length mismatch refused");
    }
    Ok(p.iter().zip(extra).map(|(&m, e)| k(m, e)).collect())
}

// ---------------------------------------------------------------------------
// TFQ-0701 — `fm/lean/WitnessedDifference/TransferLaws.lean`.
// Mirrors `Compatible`, `Lifted`, and `partial_report_extends`,
// `compatible_iff_lifted`, `answer_transfers_to_lift`, `outer_support_sound`,
// `verified_answer_correct`, `shared_report_forces_abstention`.
// Provenance: new (no Rust source at the pinned legacy revisions).
// `allowed x i o` is a Bool function on finite `X`, `I`, `O`.
// ---------------------------------------------------------------------------

/// Lean `Compatible allowed visible p queried report x`.
pub fn compatible<P: Eq>(
    allowed: &dyn Fn(usize, usize, usize) -> bool,
    visible: &[P],
    p: &P,
    queried: &[bool],
    report: &[usize],
    x: usize,
) -> Res<bool> {
    if queried.len() != report.len() {
        return Err("query shape refused");
    }
    let seen = visible.get(x).ok_or("state outside carrier refused")?;
    Ok(seen == p && (0..queried.len()).all(|i| !queried[i] || allowed(x, i, report[i])))
}

/// Lean `Lifted allowed x reports`.
pub fn lifted(allowed: &dyn Fn(usize, usize, usize) -> bool, x: usize, reports: &[usize]) -> bool {
    (0..reports.len()).all(|i| allowed(x, i, reports[i]))
}

/// The witness of `partial_report_extends`: the report on queried indices,
/// the fallback elsewhere.
pub fn extend_report(queried: &[bool], report: &[usize], fallback: &[usize]) -> Res<Vec<usize>> {
    if queried.len() != report.len() || queried.len() != fallback.len() {
        return Err("query shape refused");
    }
    Ok((0..queried.len()).map(|i| if queried[i] { report[i] } else { fallback[i] }).collect())
}

/// A decoder `report -> answer` correct for every possible `(state, report)`
/// pair; refused when two states with different answers share a report
/// (`shared_report_forces_abstention`). Unreached reports stay `None`.
pub fn report_decoder<A: Eq + Clone>(
    possible: &dyn Fn(usize, usize) -> bool,
    q: &[A],
    reports: usize,
) -> Res<Vec<Option<A>>> {
    let mut decoder: Vec<Option<A>> = vec![None; reports];
    for (x, answer) in q.iter().enumerate() {
        for (r, slot) in decoder.iter_mut().enumerate() {
            if possible(x, r) {
                match slot {
                    Some(old) if old != answer => {
                        return Err("shared report with different answers: abstain")
                    }
                    _ => *slot = Some(answer.clone()),
                }
            }
        }
    }
    Ok(decoder)
}

/// `verified_answer_correct`: the common answer of all candidates, refused
/// when the candidates disagree or there is none.
pub fn verified_answer<A: Eq + Clone>(candidates: &[bool], q: &[A]) -> Res<A> {
    if candidates.len() != q.len() {
        return Err("carrier length mismatch refused");
    }
    let mut answer: Option<&A> = None;
    for x in 0..q.len() {
        if candidates[x] {
            match answer {
                Some(a) if *a != q[x] => return Err("candidates disagree: no verified answer"),
                _ => answer = Some(&q[x]),
            }
        }
    }
    answer.cloned().ok_or("no candidate: no verified answer")
}

// ---------------------------------------------------------------------------
// TFQ-0556 — `fm/lean/WitnessedDifference/WdpBatch4.lean`, section 5 only.
// Mirrors `OccupiedReport`, `liftToOccupied`, `FiberConstant`,
// `clampedFold`, and `report_quotient_decoder_iff`,
// `report_fiber_decoder_iff`, `event_multiset_loses_final_state`,
// `final_state_loses_occurrence_count`. The other theorems of the batch
// module are not named by the node statement and are not mirrored.
// Provenance: new (no Rust source at the pinned legacy revisions).
// ---------------------------------------------------------------------------

/// The decoder on the occupied report image; refused unless the decision is
/// constant on report fibres. Its keys are exactly the occupied reports.
pub fn report_fiber_decoder<R: Ord + Clone, D: Eq + Clone>(
    report: &[R],
    decision: &[D],
) -> Res<BTreeMap<R, D>> {
    factor_through(report, decision)
}

/// Lean `clampedFold`: `s <- max(0, s + delta)`, head first.
pub fn clamped_fold(trace: &[i64], start: i64) -> Res<i64> {
    let mut s = start;
    for &delta in trace {
        let next = s.checked_add(delta).ok_or("clamped fold overflow refused")?;
        s = if next < 0 { 0 } else { next };
    }
    Ok(s)
}

pub fn occurrence_count(trace: &[i64], value: i64) -> usize {
    trace.iter().filter(|&&d| d == value).count()
}
