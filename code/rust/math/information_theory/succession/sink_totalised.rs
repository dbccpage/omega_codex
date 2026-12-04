//! DER-251 (TFQM-SINK-TOTALISED-PARTIAL-DYNAMICS).
//!
//! Lean module mirrored on finite instances:
//! `fm/lean/Math/WitnessedDifference/SinkTotalisedDynamics.lean` (`prun_cons`, `prun_append`,
//! `sink_absorbing`, `trun_some`, `tobs_trun`, `partial_equiv_iff_behavioral`,
//! `answer_none_iff`, `sink_alone`, `partial_equiv_step`, `shortest_distinguishing_word`,
//! `availability_distinguishes`, `avail_fixture`, `orders_enable_singles`,
//! `unavailable_not_independent`, `distinguished_not_independent`,
//! `unavailable_or_available`, `independent_swap_answer`, `independent_symm`,
//! `raw_commute_independent`, `swapAt_symm`, `traceRel_symm`, `trace_class_invariant`,
//! `trace_enabled`, `trace_end_partial_equiv`, `trace_exact_invariant`,
//! `same_row_partial_equiv`, `diamond_independent`, `diamond_protected_step`,
//! `diamond_not_exact`, `diamond_context_sensitive`, `diamond_distinguished`,
//! `ctx_exact_step`, `ctx_swap_not_reused`, `clip_values`, `short_words_legal`,
//! `removals_refused`, `separating_removals`, `separator_minimal`, `legal_classes_iff_clip`,
//! `separator_within_depth`, `observe_native`, `depth_zero_exhausted`, `native_guard`,
//! `native_ok_short`, `report_separator`, `report_separator_minimal`,
//! `extension_adds_availability`).
//!
//! Legacy source: reconstructed from the Lean definitions. The Lean header cites
//! TFQM@127b1519 `code/rust/src/category_theory/finite_continuation.rs`,
//! `finite_independence.rs`, `finite_trace.rs`, `bounded_counter.rs`, `finite_simulation.rs`.
//! Those files exist at TFQM@e45ed2e1 (the local checkout, a later revision) and at
//! anomalon@cdbd787a `omega_engine/crates_rs/omega_category_theory/src/`; they were located
//! but not read, and no code is ported from them.
//!
//! `PartialEquiv` quantifies over all words in Lean. Here it is the stable refinement on the
//! sink-totalised machine (that identification is `partial_equiv_iff_behavioral` together
//! with the stabilisation theorem of `BehavioralQuotient`), cross-checked against direct
//! word enumeration. `TraceRel` is decided by closing a word under certified adjacent swaps.
//! The separator length is a minimum: task = tell counters `a < b` apart by legality of a
//! word; comparison class = all words over add/remove; cost measure = word length; the
//! least length is `a + 1`. A mirror, not a proof.

use std::collections::BTreeSet;

/// A partial deterministic machine with a report: `step[s][a]`, `report[s]`.
#[derive(Clone, Debug)]
pub struct Partial {
    pub step: Vec<Vec<Option<usize>>>,
    pub report: Vec<usize>,
}

/// The two trace modes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    ExactState,
    ProtectedFutures,
}

impl Partial {
    /// A machine from `(state, letter, target)` triples.
    pub fn new(states: usize, letters: usize, triples: &[(usize, usize, usize)], report: Vec<usize>) -> Self {
        let mut step = vec![vec![None; letters]; states];
        for &(s, a, t) in triples {
            step[s][a] = Some(t);
        }
        Partial { step, report }
    }

    fn letters(&self) -> usize {
        self.step.first().map_or(0, Vec::len)
    }

    /// `prun step s w`.
    pub fn prun(&self, s: usize, w: &[usize]) -> Option<usize> {
        w.iter().try_fold(s, |x, &a| self.step[x][a])
    }

    /// `run (tstep step) w x` on the sink-totalised carrier `Option S`.
    pub fn trun(&self, x: Option<usize>, w: &[usize]) -> Option<usize> {
        w.iter().fold(x, |y, &a| y.and_then(|s| self.step[s][a]))
    }

    /// `answer step report s w`.
    pub fn answer(&self, s: usize, w: &[usize]) -> Option<usize> {
        self.prun(s, w).map(|t| self.report[t])
    }

    /// `PartialEquiv` on all pairs, as the stable refinement on the totalised machine.
    /// Index `n` of the returned matrix is the sink.
    pub fn behavioral(&self) -> Vec<Vec<bool>> {
        let n = self.step.len();
        let obs = |x: usize| if x == n { None } else { Some(self.report[x]) };
        let nxt = |x: usize, a: usize| if x == n { n } else { self.step[x][a].unwrap_or(n) };
        let mut r: Vec<Vec<bool>> = (0..=n).map(|x| (0..=n).map(|y| obs(x) == obs(y)).collect()).collect();
        loop {
            let next: Vec<Vec<bool>> = (0..=n)
                .map(|x| {
                    (0..=n)
                        .map(|y| r[x][y] && (0..self.letters()).all(|a| r[nxt(x, a)][nxt(y, a)]))
                        .collect()
                })
                .collect();
            if next == r {
                return r;
            }
            r = next;
        }
    }

    /// `PartialEquiv step report s t`.
    pub fn partial_equiv(&self, s: usize, t: usize) -> bool {
        self.behavioral()[s][t]
    }

    /// A shortest word with different answers at `s` and `t`, if any. The search stops at
    /// length `|S|`: the totalised machine has `|S| + 1` states, and two states of a Moore
    /// machine with `N` states that differ at all differ on a word shorter than `N` (the
    /// horizon bound mirrored in `finite_distinction`).
    pub fn distinguishing_word(&self, s: usize, t: usize) -> Option<Vec<usize>> {
        words(self.letters(), self.step.len())
            .into_iter()
            .find(|w| self.answer(s, w) != self.answer(t, w))
    }

    /// `Independent step report s a b`.
    pub fn independent(&self, s: usize, a: usize, b: usize) -> bool {
        match (self.prun(s, &[a, b]), self.prun(s, &[b, a])) {
            (Some(x), Some(y)) => self.partial_equiv(x, y),
            _ => false,
        }
    }

    /// `SwapAt mode step report s0 u a b`.
    pub fn swap_at(&self, mode: Mode, s0: usize, u: &[usize], a: usize, b: usize) -> bool {
        let Some(s) = self.prun(s0, u) else { return false };
        a != b
            && self.independent(s, a, b)
            && (mode != Mode::ExactState || self.prun(s, &[a, b]) == self.prun(s, &[b, a]))
    }

    /// The `TraceRel` class of a word: closure under certified adjacent swaps.
    pub fn trace_class(&self, mode: Mode, s0: usize, w: &[usize]) -> BTreeSet<Vec<usize>> {
        let mut seen: BTreeSet<Vec<usize>> = BTreeSet::new();
        seen.insert(w.to_vec());
        let mut frontier = vec![w.to_vec()];
        while let Some(v) = frontier.pop() {
            for i in 0..v.len().saturating_sub(1) {
                if self.swap_at(mode, s0, &v[..i], v[i], v[i + 1]) {
                    let mut x = v.clone();
                    x.swap(i, i + 1);
                    if seen.insert(x.clone()) {
                        frontier.push(x);
                    }
                }
            }
        }
        seen
    }
}

/// All words of length at most `max_len` over `0..letters`.
pub fn words(letters: usize, max_len: usize) -> Vec<Vec<usize>> {
    let mut out = vec![vec![]];
    let mut frontier = vec![vec![]];
    for _ in 0..max_len {
        let mut next = Vec::new();
        for w in &frontier {
            for a in 0..letters {
                let mut v: Vec<usize> = w.clone();
                v.push(a);
                next.push(v);
            }
        }
        out.extend(next.iter().cloned());
        frontier = next;
    }
    out
}

/// `countStep c e`: `true` adds, `false` removes and is refused at zero.
pub fn count_step(c: u64, e: bool) -> Option<u64> {
    if e {
        Some(c + 1)
    } else {
        c.checked_sub(1)
    }
}

/// `prun countStep c w`.
pub fn count_run(c: u64, w: &[bool]) -> Option<u64> {
    w.iter().try_fold(c, |x, &e| count_step(x, e))
}

/// `Boundary`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Boundary {
    GuardRefusal,
    ContextExhausted,
}

/// `CounterReport`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CounterReport {
    pub remaining: u64,
    pub clipped: u64,
}

/// `advance R e`.
pub fn advance(r: CounterReport, e: bool) -> Result<CounterReport, Boundary> {
    let Some(n) = r.remaining.checked_sub(1) else { return Err(Boundary::ContextExhausted) };
    if e {
        Ok(CounterReport { remaining: n, clipped: if n <= r.clipped { n } else { r.clipped + 1 } })
    } else {
        match r.clipped.checked_sub(1) {
            None => Err(Boundary::GuardRefusal),
            Some(k) => Ok(CounterReport { remaining: n, clipped: k.min(n) }),
        }
    }
}

/// `observeR R w`.
pub fn observe_r(r: CounterReport, w: &[bool]) -> Result<CounterReport, Boundary> {
    w.iter().try_fold(r, |acc, &e| advance(acc, e))
}

/// `native d c w`: the unclipped counter run with a depth budget, reported at the end.
pub fn native(d: u64, c: u64, w: &[bool]) -> Result<(u64, u64), Boundary> {
    let (mut d, mut c) = (d, c);
    for &e in w {
        d = d.checked_sub(1).ok_or(Boundary::ContextExhausted)?;
        c = count_step(c, e).ok_or(Boundary::GuardRefusal)?;
    }
    Ok((d, c.min(d)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn diamond(report: Vec<usize>) -> Partial {
        Partial::new(5, 2, &[(0, 0, 1), (0, 1, 2), (1, 1, 3), (2, 0, 4)], report)
    }

    fn ctx() -> Partial {
        Partial::new(3, 3, &[(0, 0, 0), (0, 1, 0), (0, 2, 1), (1, 0, 2), (1, 1, 1), (1, 2, 1)], vec![0; 3])
    }

    fn family() -> Vec<Partial> {
        // Three states, two letters, sampled partial tables (4 options per cell), two reports.
        let mut out = Vec::new();
        for code in (0..4096usize).step_by(37) {
            let step: Vec<Vec<Option<usize>>> = (0..3)
                .map(|s| (0..2).map(|a| (code >> (2 * (2 * s + a)) & 3).checked_sub(1)).collect())
                .collect();
            for report in [vec![0, 0, 0], vec![0, 1, 0]] {
                out.push(Partial { step: step.clone(), report });
            }
        }
        out
    }

    #[test]
    fn avail_fixture() {
        // availStep: only (1, 0) -> 1 is available; constant report.
        let m = Partial::new(2, 1, &[(1, 0, 1)], vec![0, 0]);
        assert_eq!(m.answer(0, &[]), m.answer(1, &[]));
        assert_ne!(m.answer(0, &[0]), m.answer(1, &[0]));
        assert!(!m.partial_equiv(0, 1));
        assert_eq!(m.distinguishing_word(0, 1), Some(vec![0]));
    }

    #[test]
    fn diamond_fixtures() {
        let d = diamond(vec![0; 5]);
        // diamond_independent: independent at 0 with different raw end states
        assert!(d.independent(0, 0, 1));
        assert_eq!((d.prun(0, &[0, 1]), d.prun(0, &[1, 0])), (Some(3), Some(4)));
        // diamond_protected_step / diamond_not_exact
        assert!(d.trace_class(Mode::ProtectedFutures, 0, &[0, 1]).contains(&vec![1, 0]));
        assert!(!d.trace_class(Mode::ExactState, 0, &[0, 1]).contains(&vec![1, 0]));
        // diamond_context_sensitive
        assert!(!d.independent(1, 0, 1));
        // diamond_distinguished: a report separating 3 from 4
        let d2 = diamond(vec![0, 0, 0, 1, 0]);
        assert!(!d2.independent(0, 0, 1));
        assert_ne!(d2.answer(3, &[]), d2.answer(4, &[]));
    }

    #[test]
    fn ctx_fixtures() {
        let c = ctx();
        // ctx_exact_step
        assert!(c.trace_class(Mode::ExactState, 0, &[0, 1]).contains(&vec![1, 0]));
        // ctx_swap_not_reused
        assert_eq!(c.prun(0, &[2, 1, 0]), Some(2));
        assert_eq!(c.prun(0, &[2, 0, 1]), None);
        for mode in [Mode::ExactState, Mode::ProtectedFutures] {
            assert!(!c.trace_class(mode, 0, &[2, 1, 0]).contains(&vec![2, 0, 1]));
        }
    }

    #[test]
    fn sink_totalisation_laws_on_a_family() {
        let ws = words(2, 4);
        for m in family() {
            let b = m.behavioral();
            for s in 0..3 {
                // sink_alone: no live state is equivalent to the sink
                assert!(!b[s][3] && b[3][3]);
                for w in &ws {
                    // sink_absorbing, trun_some, tobs_trun, answer_none_iff
                    assert_eq!(m.trun(None, w), None);
                    assert_eq!(m.trun(Some(s), w), m.prun(s, w));
                    assert_eq!(m.answer(s, w).is_none(), m.prun(s, w).is_none());
                    for cut in 0..=w.len() {
                        // prun_append
                        assert_eq!(m.prun(s, w), m.prun(s, &w[..cut]).and_then(|t| m.prun(t, &w[cut..])));
                    }
                }
                for t in 0..3 {
                    // partial_equiv_iff_behavioral, against all words of length <= 4 (the
                    // totalised machine has 4 states, so depth 3 already stabilises)
                    let direct = ws.iter().all(|w| m.answer(s, w) == m.answer(t, w));
                    assert_eq!(b[s][t], direct);
                    assert_eq!(b[s][t], m.distinguishing_word(s, t).is_none());
                    if b[s][t] {
                        for a in 0..2 {
                            // partial_equiv_step
                            match (m.step[s][a], m.step[t][a]) {
                                (None, None) => {}
                                (Some(x), Some(y)) => assert!(b[x][y]),
                                _ => panic!("availability must agree on equivalent states"),
                            }
                        }
                    }
                    // same_row_partial_equiv
                    if m.report[s] == m.report[t] && m.step[s] == m.step[t] {
                        assert!(b[s][t]);
                    }
                }
            }
        }
    }

    #[test]
    fn independence_and_trace_laws_on_a_family() {
        let ws = words(2, 3);
        let mut independent_seen = 0;
        for m in family() {
            for s in 0..3 {
                let ind = m.independent(s, 0, 1);
                // independent_symm, unavailable_or_available, unavailable_not_independent
                assert_eq!(ind, m.independent(s, 1, 0));
                let unavailable = m.prun(s, &[0, 1]).is_none() || m.prun(s, &[1, 0]).is_none();
                assert!(!(unavailable && ind));
                if ind {
                    independent_seen += 1;
                    // orders_enable_singles
                    assert!(m.step[s][0].is_some() && m.step[s][1].is_some());
                    for u in &ws {
                        // independent_swap_answer
                        let (ab, ba) = ([vec![0, 1], u.clone()].concat(), [vec![1, 0], u.clone()].concat());
                        assert_eq!(m.answer(s, &ab), m.answer(s, &ba));
                    }
                }
                // raw_commute_independent
                if m.prun(s, &[0, 1]).is_some() && m.prun(s, &[0, 1]) == m.prun(s, &[1, 0]) {
                    assert!(ind);
                }
                for w in ws.iter().filter(|w| w.len() == 3) {
                    for mode in [Mode::ExactState, Mode::ProtectedFutures] {
                        let class = m.trace_class(mode, s, w);
                        for v in &class {
                            // traceRel_symm
                            assert!(m.trace_class(mode, s, v).contains(w));
                            // trace_enabled
                            assert_eq!(m.prun(s, w).is_some(), m.prun(s, v).is_some());
                            // trace_end_partial_equiv / trace_class_invariant
                            if let (Some(r), Some(r2)) = (m.prun(s, w), m.prun(s, v)) {
                                assert!(m.partial_equiv(r, r2));
                                // trace_exact_invariant
                                if mode == Mode::ExactState {
                                    assert_eq!(r, r2);
                                }
                            }
                        }
                    }
                    // the exact-state class is inside the protected-futures class
                    assert!(m
                        .trace_class(Mode::ExactState, s, w)
                        .is_subset(&m.trace_class(Mode::ProtectedFutures, s, w)));
                }
            }
        }
        assert!(independent_seen > 0);
    }

    fn bool_words(max_len: usize) -> Vec<Vec<bool>> {
        words(2, max_len).into_iter().map(|w| w.into_iter().map(|a| a == 1).collect()).collect()
    }

    #[test]
    fn bounded_counter_separators() {
        let ws = bool_words(6);
        for a in 0..5u64 {
            // removals_refused
            assert_eq!(count_run(a, &vec![false; a as usize + 1]), None);
            for w in &ws {
                // short_words_legal
                if w.len() as u64 <= a {
                    assert!(count_run(a, w).is_some());
                }
            }
            for b in a + 1..6 {
                // separating_removals; separator_minimal: no shorter word separates
                assert!(count_run(b, &vec![false; a as usize + 1]).is_some());
                let shortest = ws
                    .iter()
                    .filter(|w| count_run(a, w).is_some() != count_run(b, w).is_some())
                    .map(Vec::len)
                    .min();
                assert_eq!(shortest, Some(a as usize + 1));
            }
            for b in 0..6u64 {
                for r in 0..=5u64 {
                    // legal_classes_iff_clip
                    let same = ws
                        .iter()
                        .filter(|w| w.len() as u64 <= r)
                        .all(|w| count_run(a, w).is_some() == count_run(b, w).is_some());
                    assert_eq!(same, a.min(r) == b.min(r));
                    // separator_within_depth
                    if a.min(r) != b.min(r) {
                        assert!(a.min(b) + 1 <= r);
                    }
                    // clip_values
                    assert_eq!((0..8u64).any(|c| c.min(r) == b), b <= r);
                }
            }
        }
    }

    #[test]
    fn counter_report_agrees_with_the_native_run() {
        let ws = bool_words(6);
        for r in 0..=5u64 {
            for c in 0..=7u64 {
                let start = CounterReport { remaining: r, clipped: c.min(r) };
                for w in &ws {
                    // observe_native
                    assert_eq!(observe_r(start, w).map(|x| (x.remaining, x.clipped)), native(r, c, w));
                    // native_ok_short
                    if w.len() as u64 <= r && w.len() as u64 <= c {
                        assert!(native(r, c, w).is_ok());
                    }
                }
                // native_guard
                if c + 1 <= r {
                    assert_eq!(native(r, c, &vec![false; c as usize + 1]), Err(Boundary::GuardRefusal));
                }
            }
            // depth_zero_exhausted
            assert_eq!(observe_r(CounterReport { remaining: 0, clipped: r }, &[true]), Err(Boundary::ContextExhausted));
            for a in 0..r {
                for b in a + 1..=r {
                    // report_separator
                    let sep = vec![false; a as usize + 1];
                    assert_eq!(observe_r(CounterReport { remaining: r, clipped: a }, &sep), Err(Boundary::GuardRefusal));
                    assert!(observe_r(CounterReport { remaining: r, clipped: b }, &sep).is_ok());
                }
            }
        }
    }

    #[test]
    fn extension_adds_availability() {
        // Source: one state, the letter unavailable. Target: the letter available.
        let source = Partial::new(1, 1, &[], vec![0]);
        let target = Partial::new(1, 1, &[(0, 0, 0)], vec![0]);
        assert_eq!(source.prun(0, &[0]), None);
        assert_eq!(target.prun(0, &[0]), Some(0));
    }
}
