//! DER-31 (WDP-GENERATIVE-HISTORY-COMPRESSION).
//!
//! Lean module mirrored on finite instances:
//! `lean4/WitnessedDifference/GenerativeHistoryCompression.lean` (`Path.nil_comp`,
//! `Path.comp_nil`, `Path.comp_assoc`, `replay_transitionEvents`, `transitionEvents_comp`,
//! `Path.fold_comp`, `contextEq_refl/symm/trans`, `contextEq_preserves_question`,
//! `contextEq_prefix`, `contextEq_suffix`, `compressed_left_identity`,
//! `compressed_right_identity`, `compressed_associative`, `compressedAsk_mk`,
//! `Path.vertexBoundary_telescopes`, `parallel_comparison_boundary_zero`).
//!
//! Legacy source: new, no legacy source (written from the Lean statements).
//!
//! Carrier and bounds. A transition system is a partial step table; a path is a source with
//! the event word it replays (the Lean `Path (transitionSignature step)`). An interpretation
//! is a finite monoid with one generator value per event (a one-object target, a special
//! case of the Lean `Interpretation`). A question theory asks the fold of a path in such a
//! monoid, together with its endpoints. `ContextEq` quantifies over all contexts in Lean;
//! `context_eq_bounded` checks contexts up to a stated length only, so it is an upper
//! approximation of the Lean relation (it can only relate more). The uniqueness statements
//! `Path.fold_unique` and `greatest_question_preserving_congruence` quantify over all
//! functions or relations on paths and are not enumerated. A mirror, not a proof.

/// A partial deterministic transition system: `step[state][event]`.
#[derive(Clone, Debug)]
pub struct Transitions {
    pub step: Vec<Vec<Option<usize>>>,
}

/// A path: its source and its event word.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Path {
    pub source: usize,
    pub events: Vec<usize>,
}

/// A finite monoid interpretation: multiplication table, unit, one value per event.
#[derive(Clone, Debug)]
pub struct Interpretation {
    pub unit: usize,
    pub mul: Vec<Vec<usize>>,
    pub generator: Vec<usize>,
}

impl Transitions {
    /// `replay step events state`.
    pub fn replay(&self, events: &[usize], state: usize) -> Option<usize> {
        events.iter().try_fold(state, |s, &e| self.step[s][e])
    }

    /// The target of a path, `None` if the word does not replay from the source.
    pub fn target(&self, p: &Path) -> Option<usize> {
        self.replay(&p.events, p.source)
    }

    /// `Path.comp p q`, defined when `p` ends where `q` starts.
    pub fn comp(&self, p: &Path, q: &Path) -> Option<Path> {
        if self.target(p)? != q.source {
            return None;
        }
        self.target(q)?;
        Some(Path { source: p.source, events: p.events.iter().chain(&q.events).copied().collect() })
    }

    /// All paths with at most `max_len` events.
    pub fn paths(&self, max_len: usize) -> Vec<Path> {
        let events = self.step.first().map_or(0, Vec::len);
        let mut out: Vec<Path> =
            (0..self.step.len()).map(|s| Path { source: s, events: Vec::new() }).collect();
        let mut frontier = out.clone();
        for _ in 0..max_len {
            let mut next = Vec::new();
            for p in &frontier {
                let at = self.target(p).unwrap();
                for e in 0..events {
                    if self.step[at][e].is_some() {
                        let mut q = p.clone();
                        q.events.push(e);
                        next.push(q);
                    }
                }
            }
            out.extend(next.iter().cloned());
            frontier = next;
        }
        out
    }

    /// `Path.vertexBoundary p vertex`, summed edge by edge as in the Lean definition.
    pub fn vertex_boundary(&self, p: &Path, vertex: usize) -> Option<i64> {
        let mut at = p.source;
        let mut total = 0i64;
        for &e in &p.events {
            let next = self.step[at][e]?;
            total += i64::from(vertex == next) - i64::from(vertex == at);
            at = next;
        }
        Some(total)
    }

    /// `ContextEq` restricted to contexts `u`, `v` of at most `ctx_len` events each, for the
    /// question theory "fold in `interp`, at the composite's endpoints".
    pub fn context_eq_bounded(&self, interp: &Interpretation, ctx_len: usize, p: &Path, q: &Path) -> bool {
        if p.source != q.source || self.target(p) != self.target(q) || self.target(p).is_none() {
            return false;
        }
        let ctx = self.paths(ctx_len);
        ctx.iter().all(|u| {
            ctx.iter().all(|v| {
                match (self.comp(u, p).and_then(|x| self.comp(&x, v)), self.comp(u, q).and_then(|x| self.comp(&x, v))) {
                    (Some(a), Some(b)) => interp.fold(&a.events) == interp.fold(&b.events),
                    (None, None) => true,
                    _ => false,
                }
            })
        })
    }
}

impl Interpretation {
    /// `Path.fold I` on an event word, folding from the right as the Lean does.
    pub fn fold(&self, events: &[usize]) -> usize {
        events.iter().rev().fold(self.unit, |acc, &e| self.mul[self.generator[e]][acc])
    }

    /// The monoid laws of the table.
    pub fn laws_hold(&self) -> bool {
        let n = self.mul.len();
        (0..n).all(|x| self.mul[self.unit][x] == x && self.mul[x][self.unit] == x)
            && (0..n).all(|x| {
                (0..n).all(|y| (0..n).all(|z| self.mul[self.mul[x][y]][z] == self.mul[x][self.mul[y][z]]))
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Three states, two events. Event 0 cycles 0 -> 1 -> 2 -> 0; event 1 is a loop at 0
    /// and at 1, and is refused at 2.
    fn system() -> Transitions {
        Transitions {
            step: vec![vec![Some(1), Some(0)], vec![Some(2), Some(1)], vec![Some(0), None]],
        }
    }

    /// Z/2, counting occurrences of event 1 only.
    fn parity_of_event_one() -> Interpretation {
        Interpretation { unit: 0, mul: vec![vec![0, 1], vec![1, 0]], generator: vec![0, 1] }
    }

    /// The non-commutative left-zero-with-unit monoid {e, a, b}: x * y = x unless x = e.
    fn first_event() -> Interpretation {
        Interpretation {
            unit: 0,
            mul: vec![vec![0, 1, 2], vec![1, 1, 1], vec![2, 2, 2]],
            generator: vec![1, 2],
        }
    }

    #[test]
    fn free_path_category_laws_and_replay() {
        let t = system();
        let ps = t.paths(3);
        // 3 + 5 + 9 + 16 paths by length: at state 2 only event 0 is enabled.
        assert_eq!(ps.len(), 33);
        for p in &ps {
            let y = t.target(p).unwrap();
            // replay_transitionEvents
            assert_eq!(t.replay(&p.events, p.source), Some(y));
            // Path.nil_comp, Path.comp_nil
            assert_eq!(t.comp(&Path { source: p.source, events: vec![] }, p).as_ref(), Some(p));
            assert_eq!(t.comp(p, &Path { source: y, events: vec![] }).as_ref(), Some(p));
            for q in &ps {
                let Some(pq) = t.comp(p, q) else {
                    assert_ne!(y, q.source);
                    continue;
                };
                // transitionEvents_comp
                assert_eq!(pq.events, [p.events.clone(), q.events.clone()].concat());
                for r in ps.iter().filter(|r| r.events.len() <= 1) {
                    if let Some(qr) = t.comp(q, r) {
                        // Path.comp_assoc
                        assert_eq!(t.comp(&pq, r), t.comp(p, &qr));
                    }
                }
            }
        }
        // A refused event does not replay.
        assert_eq!(t.replay(&[0, 0, 1], 0), None);
    }

    #[test]
    fn fold_is_functorial() {
        let t = system();
        let ps = t.paths(3);
        for interp in [parity_of_event_one(), first_event()] {
            assert!(interp.laws_hold());
            for p in &ps {
                for q in &ps {
                    if let Some(pq) = t.comp(p, q) {
                        // Path.fold_comp
                        assert_eq!(interp.fold(&pq.events), interp.mul[interp.fold(&p.events)][interp.fold(&q.events)]);
                    }
                }
            }
        }
    }

    #[test]
    fn bounded_context_equivalence_is_a_congruence_and_compresses() {
        let t = system();
        let interp = parity_of_event_one();
        let ps = t.paths(3);
        let eq = |p: &Path, q: &Path| t.context_eq_bounded(&interp, 2, p, q);
        // Two loops at 0: [1, 1] and the empty path have the same parity in every context.
        let (nil0, twice) = (Path { source: 0, events: vec![] }, Path { source: 0, events: vec![1, 1] });
        let once = Path { source: 0, events: vec![1] };
        assert!(eq(&nil0, &twice));
        assert!(!eq(&nil0, &once));
        // Under the first-event question the same two paths are told apart.
        assert!(!t.context_eq_bounded(&first_event(), 2, &nil0, &twice));
        let mut related = 0;
        for p in &ps {
            // contextEq_refl
            assert!(eq(p, p));
            for q in &ps {
                if !eq(p, q) {
                    continue;
                }
                related += 1;
                // contextEq_symm, contextEq_preserves_question / compressedAsk_mk
                assert!(eq(q, p));
                assert_eq!(interp.fold(&p.events), interp.fold(&q.events));
                for r in &ps {
                    // contextEq_trans
                    if eq(q, r) {
                        assert!(eq(p, r));
                    }
                }
                // contextEq_prefix / contextEq_suffix with one-event contexts, checked
                // against contexts one shorter (the bound shrinks by the context used).
                for u in t.paths(1) {
                    if let (Some(up), Some(uq)) = (t.comp(&u, p), t.comp(&u, q)) {
                        assert!(t.context_eq_bounded(&interp, 1, &up, &uq));
                    }
                    if let (Some(pu), Some(qu)) = (t.comp(p, &u), t.comp(q, &u)) {
                        assert!(t.context_eq_bounded(&interp, 1, &pu, &qu));
                    }
                }
            }
        }
        assert!(related > ps.len());
        // Compressed classes at (0, 0) among paths of length <= 3 for the parity question.
        let loops: Vec<&Path> = ps.iter().filter(|p| p.source == 0 && t.target(p) == Some(0)).collect();
        let mut reps: Vec<&Path> = Vec::new();
        for p in &loops {
            if !reps.iter().any(|r| eq(r, p)) {
                reps.push(p);
            }
        }
        assert_eq!(reps.len(), 2);
    }

    #[test]
    fn vertex_boundary_telescopes_and_parallel_paths_agree() {
        let t = system();
        let ps = t.paths(4);
        for p in &ps {
            let y = t.target(p).unwrap();
            for v in 0..3 {
                // Path.vertexBoundary_telescopes
                assert_eq!(t.vertex_boundary(p, v), Some(i64::from(v == y) - i64::from(v == p.source)));
                for q in ps.iter().filter(|q| q.source == p.source && t.target(q) == Some(y)) {
                    // parallel_comparison_boundary_zero
                    assert_eq!(t.vertex_boundary(q, v).unwrap() - t.vertex_boundary(p, v).unwrap(), 0);
                }
            }
        }
    }
}
