//! Report descent and additive transport (Milestone 10.3, DER-13002, DER-13003).
//!
//! Rust form of `lean4/Reasoning/ReportDescent.lean` and
//! `lean4/Reasoning/WalkHolonomy.lean`. Exact integers only; no floating point.
//! Link tallies are `i64`; walk tallies and potentials are computed in `i128`
//! with checked arithmetic, so no input can wrap into a false certificate: a
//! sum of fewer than 2^64 tallies of size at most 2^63 always fits, and any
//! arithmetic refusal is its own result, never read as exact or non-exact.
//! Every table and graph is checked against its declared carrier first.
//!
//! [`descent_check`] is the gate an engine runs before an inference of the form
//! "same report, so same readout" (for example "we are back where we were"):
//! it returns the factored readout, or the first pair of records that share a
//! report and differ in the readout. [`joint_states_needed`] is the number of
//! (report, readout) states an actor must keep to answer without surprise.
//! [`exactness`] finds a potential for a common integer tally on a finite
//! graph, or a closed walk with nonzero tally (a scream witness).

use std::collections::{BTreeMap, BTreeSet};

/// Two records with one report and different readouts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DescentFailure {
    pub first: usize,
    pub second: usize,
}

/// The report and readout tables do not share one record domain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LengthMismatch {
    pub report: usize,
    pub readout: usize,
}

/// Why a descent check gives no factor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DescentRefusal {
    /// The tables break the common-record-domain term.
    Shape(LengthMismatch),
    /// Two records share a report and differ in the readout.
    Differs(DescentFailure),
}

fn same_domain(report: usize, readout: usize) -> Result<(), LengthMismatch> {
    if report == readout { Ok(()) } else { Err(LengthMismatch { report, readout }) }
}

/// The readout as a function of the report, or why not.
pub fn descent_check<R: Ord + Clone>(
    report: &[R],
    readout: &[i64],
) -> Result<BTreeMap<R, i64>, DescentRefusal> {
    same_domain(report.len(), readout.len()).map_err(DescentRefusal::Shape)?;
    let mut seen: BTreeMap<R, (usize, i64)> = BTreeMap::new();
    for (x, (r, &a)) in report.iter().zip(readout).enumerate() {
        match seen.get(r) {
            Some(&(first, v)) if v != a => {
                return Err(DescentRefusal::Differs(DescentFailure { first, second: x }))
            }
            Some(_) => {}
            None => {
                seen.insert(r.clone(), (x, a));
            }
        }
    }
    Ok(seen.into_iter().map(|(r, (_, v))| (r, v)).collect())
}

/// |image(report, readout)|: the joint states an actor must keep.
pub fn joint_states_needed<R: Ord + Clone>(report: &[R], readout: &[i64]) -> Result<usize, LengthMismatch> {
    same_domain(report.len(), readout.len())?;
    Ok(report.iter().cloned().zip(readout.iter().copied()).collect::<BTreeSet<_>>().len())
}

/// The largest number of distinct readouts in one report fibre: the memory
/// states needed beside the report.
pub fn memory_states_needed<R: Ord + Clone>(report: &[R], readout: &[i64]) -> Result<usize, LengthMismatch> {
    same_domain(report.len(), readout.len())?;
    let mut fibres: BTreeMap<R, BTreeSet<i64>> = BTreeMap::new();
    for (r, &a) in report.iter().zip(readout) {
        fibres.entry(r.clone()).or_default().insert(a);
    }
    Ok(fibres.values().map(BTreeSet::len).max().unwrap_or(0))
}

/// A link of a finite graph: from, to, integer tally.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Link {
    pub from: usize,
    pub to: usize,
    pub tally: i64,
}

/// A walk step: link index and direction (`true` forward).
pub type Step = (usize, bool);

/// Why a graph or walk gives no answer. None of these reads as exact or as a
/// nonzero closed tally.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GraphRefusal {
    /// A link names a place outside `0..places` (Lean `Fin n`).
    EndpointOutOfRange { link: usize },
    /// A step names no link.
    UnknownLink { step: usize },
    /// A step does not start where the walk stands.
    NotChained { step: usize },
    /// Checked `i128` arithmetic refused (unreachable for fewer than 2^64 steps).
    Arithmetic,
}

/// The answer of [`exactness`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Exactness {
    /// A potential with `tally = phi(to) - phi(from)` on every link.
    Exact(Vec<i128>),
    /// A closed walk from `root` with nonzero tally `gap`.
    Scream { root: usize, walk: Vec<Step>, gap: i128 },
}

fn validate(places: usize, links: &[Link]) -> Result<(), GraphRefusal> {
    match links.iter().position(|l| l.from >= places || l.to >= places) {
        Some(link) => Err(GraphRefusal::EndpointOutOfRange { link }),
        None => Ok(()),
    }
}

fn signed(l: &Link, fwd: bool) -> (usize, usize, i128) {
    let w = l.tally as i128; // every i64, including i64::MIN, negates in i128
    if fwd { (l.from, l.to, w) } else { (l.to, l.from, -w) }
}

/// The signed tally of a formal walk from `start`, with its end place.
pub fn walk_tally(places: usize, links: &[Link], start: usize, walk: &[Step]) -> Result<(usize, i128), GraphRefusal> {
    validate(places, links)?;
    if start >= places {
        return Err(GraphRefusal::NotChained { step: 0 });
    }
    let mut at = start;
    let mut total: i128 = 0;
    for (k, &(e, fwd)) in walk.iter().enumerate() {
        let l = links.get(e).ok_or(GraphRefusal::UnknownLink { step: k })?;
        let (s, t, w) = signed(l, fwd);
        if s != at {
            return Err(GraphRefusal::NotChained { step: k });
        }
        total = total.checked_add(w).ok_or(GraphRefusal::Arithmetic)?;
        at = t;
    }
    Ok((at, total))
}

/// Additive transport `T_walk(z) = z + W(walk)`.
pub fn transport(places: usize, links: &[Link], start: usize, walk: &[Step], z: i128) -> Result<i128, GraphRefusal> {
    let (_, w) = walk_tally(places, links, start, walk)?;
    z.checked_add(w).ok_or(GraphRefusal::Arithmetic)
}

/// Exactness of a common tally: a potential (zero at the first place reached
/// in each component), or a closed walk with nonzero tally.
pub fn exactness(places: usize, links: &[Link]) -> Result<Exactness, GraphRefusal> {
    validate(places, links)?;
    let mut phi: Vec<Option<i128>> = vec![None; places];
    // Walk from the root of the component to each place, for witnesses.
    let mut route: Vec<Vec<Step>> = vec![Vec::new(); places];
    for root in 0..places {
        if phi[root].is_some() {
            continue;
        }
        phi[root] = Some(0);
        let mut stack = vec![root];
        while let Some(v) = stack.pop() {
            let pv = phi[v].ok_or(GraphRefusal::Arithmetic)?;
            for (e, l) in links.iter().enumerate() {
                for fwd in [true, false] {
                    let (s, t, w) = signed(l, fwd);
                    if s != v {
                        continue;
                    }
                    let want = pv.checked_add(w).ok_or(GraphRefusal::Arithmetic)?;
                    match phi[t] {
                        None => {
                            phi[t] = Some(want);
                            let mut r = route[v].clone();
                            r.push((e, fwd));
                            route[t] = r;
                            stack.push(t);
                        }
                        Some(have) if have != want => {
                            // route[v] + step + reverse(route[t]) is closed at root.
                            let mut closed = route[v].clone();
                            closed.push((e, fwd));
                            closed.extend(route[t].iter().rev().map(|&(e2, f2)| (e2, !f2)));
                            let gap = want.checked_sub(have).ok_or(GraphRefusal::Arithmetic)?;
                            return Ok(Exactness::Scream { root, walk: closed, gap });
                        }
                        Some(_) => {}
                    }
                }
            }
        }
    }
    Ok(Exactness::Exact(phi.into_iter().map(|p| p.unwrap_or(0)).collect()))
}

/// The reunion graph of the Lean fixture: P1 → P2 (1), P2 → P3 (1), P1 → P3 (40).
pub fn reunion_graph() -> Vec<Link> {
    vec![
        Link { from: 0, to: 1, tally: 1 },
        Link { from: 1, to: 2, tally: 1 },
        Link { from: 0, to: 2, tally: 40 },
    ]
}
