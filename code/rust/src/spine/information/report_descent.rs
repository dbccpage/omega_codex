//! Report descent and additive transport (Milestone 10.3, DER-13002, DER-13003).
//!
//! Rust form of `lean4/Reasoning/ReportDescent.lean` and
//! `lean4/Reasoning/WalkHolonomy.lean`. Exact integers only; no floating point.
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

/// The readout as a function of the report, or the first failing pair.
pub fn descent_check<R: Ord + Clone>(
    report: &[R],
    readout: &[i64],
) -> Result<BTreeMap<R, i64>, DescentFailure> {
    assert_eq!(report.len(), readout.len(), "one report and one readout per record");
    let mut seen: BTreeMap<R, (usize, i64)> = BTreeMap::new();
    for (x, (r, &a)) in report.iter().zip(readout).enumerate() {
        match seen.get(r) {
            Some(&(first, v)) if v != a => return Err(DescentFailure { first, second: x }),
            Some(_) => {}
            None => {
                seen.insert(r.clone(), (x, a));
            }
        }
    }
    Ok(seen.into_iter().map(|(r, (_, v))| (r, v)).collect())
}

/// |image(report, readout)|: the joint states an actor must keep.
pub fn joint_states_needed<R: Ord + Clone>(report: &[R], readout: &[i64]) -> usize {
    report.iter().cloned().zip(readout.iter().copied()).collect::<BTreeSet<_>>().len()
}

/// The largest number of distinct readouts in one report fibre: the memory
/// states needed beside the report.
pub fn memory_states_needed<R: Ord + Clone>(report: &[R], readout: &[i64]) -> usize {
    let mut fibres: BTreeMap<R, BTreeSet<i64>> = BTreeMap::new();
    for (r, &a) in report.iter().zip(readout) {
        fibres.entry(r.clone()).or_default().insert(a);
    }
    fibres.values().map(BTreeSet::len).max().unwrap_or(0)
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

/// The signed tally of a formal walk, or `None` if the steps do not chain from
/// `start`. Returns the end place with the tally.
pub fn walk_tally(links: &[Link], start: usize, walk: &[Step]) -> Option<(usize, i64)> {
    let mut at = start;
    let mut total: i64 = 0;
    for &(e, fwd) in walk {
        let l = links.get(e)?;
        let (s, t, w) = if fwd { (l.from, l.to, l.tally) } else { (l.to, l.from, -l.tally) };
        if s != at {
            return None;
        }
        total = total.checked_add(w)?;
        at = t;
    }
    Some((at, total))
}

/// Additive transport `T_walk(z) = z + W(walk)`.
pub fn transport(links: &[Link], start: usize, walk: &[Step], z: i64) -> Option<i64> {
    walk_tally(links, start, walk).and_then(|(_, w)| z.checked_add(w))
}

/// Exactness of a common tally: a potential with `tally = φ(to) - φ(from)` on
/// every link (zero at the first place reached in each component), or a closed
/// walk with nonzero tally.
pub fn exactness(places: usize, links: &[Link]) -> Result<Vec<i64>, (usize, Vec<Step>, i64)> {
    let mut phi: Vec<Option<i64>> = vec![None; places];
    // Walk from the root of the component to each place, for witnesses.
    let mut route: Vec<Vec<Step>> = vec![Vec::new(); places];
    for root in 0..places {
        if phi[root].is_some() {
            continue;
        }
        phi[root] = Some(0);
        let mut stack = vec![root];
        while let Some(v) = stack.pop() {
            for (e, l) in links.iter().enumerate() {
                for (s, t, w, fwd) in [(l.from, l.to, l.tally, true), (l.to, l.from, -l.tally, false)] {
                    if s != v {
                        continue;
                    }
                    let want = phi[v].unwrap() + w;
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
                            return Err((root, closed, want - have));
                        }
                        Some(_) => {}
                    }
                }
            }
        }
    }
    Ok(phi.into_iter().map(|p| p.unwrap_or(0)).collect())
}

/// The reunion graph of the Lean fixture: P1 → P2 (1), P2 → P3 (1), P1 → P3 (40).
pub fn reunion_graph() -> Vec<Link> {
    vec![
        Link { from: 0, to: 1, tally: 1 },
        Link { from: 1, to: 2, tally: 1 },
        Link { from: 0, to: 2, tally: 40 },
    ]
}
