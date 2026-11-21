//! Kuran (1995) threshold cascades on public dissent counts. Lean: `kstep`, `cascade`.
//!
//! Actor `i` dissents publicly once at least `tau[i]` actors already do, counting the
//! current public dissenters (A8). Thresholds are counts, not shares.
//! `tau` is stipulated; Kuran's model takes the threshold distribution as given.

/// One round: number of actors whose threshold is met by `d` public dissenters.
pub fn step(tau: &[usize], d: usize) -> usize {
    tau.iter().filter(|&&t| t <= d).count()
}

/// Iterate from zero public dissent to the least fixed point; returns the trace.
/// `step` is monotone and bounded by `tau.len()`, so this stops within `len + 1` rounds.
pub fn cascade(tau: &[usize]) -> Vec<usize> {
    let mut trace = vec![0];
    loop {
        let d = *trace.last().unwrap();
        let next = step(tau, d);
        if next == d {
            return trace;
        }
        trace.push(next);
    }
}

pub fn outcome(tau: &[usize]) -> usize {
    *cascade(tau).last().unwrap()
}

/// Smallest number of unconditional (threshold 0) dissenters to add so that everyone
/// ends up dissenting publicly. Always at most `tau.len()`.
pub fn tipping_gap(tau: &[usize]) -> usize {
    (0..=tau.len())
        .find(|&m| {
            let mut t = vec![0; m];
            t.extend_from_slice(tau);
            outcome(&t) == t.len()
        })
        .expect("adding len zero-threshold actors always tips")
}

/// Preference falsification: private dissenters minus public dissenters at the fixed point.
pub fn falsification_gap(tau: &[usize], private_dissent: usize) -> isize {
    private_dissent as isize - outcome(tau) as isize
}
