//! DER-34 (WDP-FINITE-DISTINCTION-HORIZON-AND-MINIMAL-QUOTIENT) and TFQ-0541
//! (PGW-WDP-RETENTION-PACKET).
//!
//! Lean modules mirrored on finite instances:
//! * `lean4/WitnessedDifference/FiniteDistinction.lean`: `related_refl/symm/trans/mono`,
//!   `related_stable`, `sharp_m5_bound`, `word_kernel_agreement`,
//!   `strict_refinement_count_lower_bound`, `stabilization_horizon_le_card_sub_b0`,
//!   `runWord_sharpUpdate_replicate`, `sharp_chain_general_witness`,
//!   `isUpdateCongruence_iff_r1_eq_r0`, `r1_eq_r0_iff_forall_rn_eq_r0`,
//!   `forall_rn_eq_r0_iff_no_separating_word`, `no_escape_equivalence`,
//!   `shortest_separating_word`, `factored_report_preserves_related`,
//!   `unfactored_report_splits_r0`, `rInfinity_iff_word_kernel`,
//!   `rInfinity_coarsest_congruence`, `stabilized_polyRelated_iff_rInfinity`,
//!   `minimal_runWord`, `minimal_deterministic_quotient_factorization`.
//! * `lean4/WitnessedDifference/BehavioralQuotient.lean`: `behavioral_eq_observation`,
//!   `behavioral_eq_action`, `greatest_invariant_relation`, `bounded_zero_iff_observation`,
//!   `bounded_succ_iff`, `behavioral_eq_implies_bounded`,
//!   `stabilized_bounded_relation_iff_behavioral`, `quotient_run`,
//!   `quotient_word_observation`, `quotient_eq_iff_behavioral_eq`,
//!   `unequal_classes_have_distinguishing_word`, `comparison_preserves_readout`,
//!   `comparison_intertwines_action`, `comparison_surjective`, `quotient_is_observable`.
//!   The two modules state the same Moore-machine facts with the arguments of `run` in
//!   different order; one kernel serves both.
//!
//! Legacy source: reconstructed from the Lean statements. The legacy counterpart is
//! anomalon@cdbd787a `omega_engine/crates_rs/omega_category_theory/src/finite_moore.rs`; it
//! was located but not read, and no code is ported.
//!
//! Minimum stated by the Lean (`stabilization_horizon_le_card_sub_b0`, with
//! `sharp_chain_general_witness` for attainment): task = reach the stable indistinguishability
//! partition of a finite Moore machine; comparison class = the horizon-by-horizon refinement
//! chain `R_0 ⊇ R_1 ⊇ ...`; cost measure = number of strict refinement steps `N`, bounded by
//! `|S| - b_0` where `b_0` is the number of `R_0` classes.
//!
//! `R_∞` / `BehavioralEq` quantify over all words in Lean; here they are the stable member of
//! the chain, cross-checked against enumeration of words. A mirror, not a proof.

/// A finite deterministic Moore machine on states `0..n`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Moore {
    /// `observe[s]`.
    pub observe: Vec<usize>,
    /// `update[s][symbol]`.
    pub update: Vec<Vec<usize>>,
}

/// A relation as a boolean matrix.
pub type Rel = Vec<Vec<bool>>;

impl Moore {
    /// The machine `sharpObserve size`, `sharpUpdate size` on states `0..size`, with the
    /// one-letter alphabet `[0]`.
    pub fn sharp(size: usize) -> Self {
        Moore {
            observe: (0..size).map(|s| usize::from(s + 1 == size)).collect(),
            update: (0..size).map(|s| vec![(s + 1).min(size - 1)]).collect(),
        }
    }

    fn n(&self) -> usize {
        self.observe.len()
    }

    fn symbols(&self) -> usize {
        self.update.first().map_or(0, Vec::len)
    }

    /// `runWord update s w`.
    pub fn run_word(&self, s: usize, w: &[usize]) -> usize {
        w.iter().fold(s, |x, &a| self.update[x][a])
    }

    /// `related observe update alphabet n` as a table (`PolyRelated n`,
    /// `BoundedBehavioralEq n`).
    pub fn related(&self, depth: usize) -> Rel {
        let n = self.n();
        let mut r: Rel =
            (0..n).map(|s| (0..n).map(|t| self.observe[s] == self.observe[t]).collect()).collect();
        for _ in 0..depth {
            r = (0..n)
                .map(|s| {
                    (0..n)
                        .map(|t| {
                            self.observe[s] == self.observe[t]
                                && (0..self.symbols()).all(|a| r[self.update[s][a]][self.update[t][a]])
                        })
                        .collect()
                })
                .collect();
        }
        r
    }

    /// The stabilisation horizon `N` and the stable relation `R_∞`.
    pub fn stabilized(&self) -> (usize, Rel) {
        let mut depth = 0;
        loop {
            let (a, b) = (self.related(depth), self.related(depth + 1));
            if a == b {
                return (depth, a);
            }
            depth += 1;
        }
    }

    /// Number of classes of `R_depth`.
    pub fn class_count(&self, depth: usize) -> usize {
        let r = self.related(depth);
        (0..self.n()).filter(|&s| (0..s).all(|t| !r[s][t])).count()
    }

    /// A shortest word on which `s` and `t` observe differently, if any (breadth first).
    pub fn separating_word(&self, s: usize, t: usize) -> Option<Vec<usize>> {
        let mut frontier: Vec<(usize, usize, Vec<usize>)> = vec![(s, t, Vec::new())];
        let mut seen = vec![vec![false; self.n()]; self.n()];
        seen[s][t] = true;
        while !frontier.is_empty() {
            let mut next = Vec::new();
            for (a, b, w) in frontier {
                if self.observe[a] != self.observe[b] {
                    return Some(w);
                }
                for sym in 0..self.symbols() {
                    let (a2, b2) = (self.update[a][sym], self.update[b][sym]);
                    if !seen[a2][b2] {
                        seen[a2][b2] = true;
                        let mut w2 = w.clone();
                        w2.push(sym);
                        next.push((a2, b2, w2));
                    }
                }
            }
            frontier = next;
        }
        None
    }

    /// `IsUpdateCongruence observe update`.
    pub fn is_update_congruence(&self) -> bool {
        let n = self.n();
        (0..n).all(|s| {
            (0..n).all(|t| {
                self.observe[s] != self.observe[t]
                    || (0..self.symbols())
                        .all(|a| self.observe[self.update[s][a]] == self.observe[self.update[t][a]])
            })
        })
    }

    /// The minimal deterministic quotient `S / R_∞`, with the class of each state.
    pub fn minimal_quotient(&self) -> (Moore, Vec<usize>) {
        let r = self.stabilized().1;
        let reps: Vec<usize> = (0..self.n()).filter(|&s| (0..s).all(|t| !r[s][t])).collect();
        let class: Vec<usize> =
            (0..self.n()).map(|s| reps.iter().position(|&p| r[s][p]).unwrap()).collect();
        let q = Moore {
            observe: reps.iter().map(|&p| self.observe[p]).collect(),
            update: reps
                .iter()
                .map(|&p| (0..self.symbols()).map(|a| class[self.update[p][a]]).collect())
                .collect(),
        };
        (q, class)
    }

    /// `reportTrace update report s w` for the endpoint-factored report
    /// `g (observe x) σ (observe (update x σ))`.
    pub fn factored_trace(&self, g: &dyn Fn(usize, usize, usize) -> usize, s: usize, w: &[usize]) -> Vec<usize> {
        let mut out = Vec::new();
        let mut x = s;
        for &a in w {
            let y = self.update[x][a];
            out.push(g(self.observe[x], a, self.observe[y]));
            x = y;
        }
        out
    }
}

/// All words of length at most `max_len` over `0..symbols`.
pub fn words(symbols: usize, max_len: usize) -> Vec<Vec<usize>> {
    let mut out = vec![vec![]];
    let mut frontier = vec![vec![]];
    for _ in 0..max_len {
        let mut next = Vec::new();
        for w in &frontier {
            for a in 0..symbols {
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

#[cfg(test)]
mod tests {
    use super::*;

    fn machines() -> Vec<Moore> {
        // Three states, two symbols (a spread of the 729 update tables), three observations.
        let mut out = Vec::new();
        for um in (0..729usize).step_by(11) {
            let update: Vec<Vec<usize>> = (0..3)
                .map(|x| vec![um / 3usize.pow(x as u32) % 3, um / 3usize.pow(3 + x as u32) % 3])
                .collect();
            for observe in [vec![0, 0, 0], vec![0, 0, 1], vec![0, 1, 0], vec![0, 1, 2]] {
                out.push(Moore { observe, update: update.clone() });
            }
        }
        out
    }

    #[test]
    fn sharp_m5_bound() {
        let m = Moore::sharp(5);
        let r3 = m.related(3);
        assert!((0..5).all(|s| r3[s][s]));
        assert!(m.related(0)[0][1]);
        assert!(!r3[0][1]);
        assert!(!r3[0][4]);
        // The chain refines strictly three times: b_0 = 2 classes, |S| = 5, N = 3 = 5 - 2.
        assert_eq!((0..5).map(|d| m.class_count(d)).collect::<Vec<_>>(), vec![2, 3, 4, 5, 5]);
        assert_eq!(m.stabilized().0, 3);
    }

    #[test]
    fn sharp_chain_general_witness_and_horizon_bound() {
        for size in 2..=9 {
            let m = Moore::sharp(size);
            let w = vec![0; size - 2];
            // runWord_sharpUpdate_replicate
            for s in 0..size {
                for k in 0..=size {
                    assert_eq!(m.run_word(s, &vec![0; k]), (s + k).min(size - 1));
                }
            }
            assert_eq!(m.observe[m.run_word(0, &w)], 0);
            assert_eq!(m.observe[m.run_word(1, &w)], 1);
            // shortest_separating_word: 0 and 1 first separate at length size - 2.
            assert_eq!(m.separating_word(0, 1), Some(w));
            // stabilization_horizon_le_card_sub_b0, attained: N = |S| - b_0.
            assert_eq!(m.stabilized().0, size - m.class_count(0));
        }
    }

    #[test]
    fn horizon_bound_and_strict_refinement_count_on_sampled_machines() {
        for m in machines() {
            let (horizon, _) = m.stabilized();
            // strict_refinement_count_lower_bound: b_0 + N <= b_N
            assert!(m.class_count(0) + horizon <= m.class_count(horizon));
            for k in 0..horizon {
                assert!(m.class_count(k) < m.class_count(k + 1));
            }
            assert!(horizon <= 3 - m.class_count(0));
        }
    }

    #[test]
    fn word_kernel_agreement_and_equivalence_laws() {
        let ws = words(2, 4);
        for m in machines() {
            for depth in 0..=4 {
                let r = m.related(depth);
                for s in 0..3 {
                    assert!(r[s][s]);
                    for t in 0..3 {
                        assert_eq!(r[s][t], r[t][s]);
                        // word_kernel_agreement / bounded_succ_iff
                        let kernel = ws
                            .iter()
                            .filter(|w| w.len() <= depth)
                            .all(|w| m.observe[m.run_word(s, w)] == m.observe[m.run_word(t, w)]);
                        assert_eq!(r[s][t], kernel);
                        // related_mono
                        assert!(!m.related(depth + 1)[s][t] || r[s][t]);
                        for u in 0..3 {
                            assert!(!(r[s][t] && r[t][u]) || r[s][u]);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn no_escape_equivalence() {
        let ws = words(2, 5);
        let (mut congruent, mut escaping) = (0, 0);
        for m in machines() {
            let a = m.is_update_congruence();
            let b = m.related(1) == m.related(0);
            let c = (0..=5).all(|n| m.related(n) == m.related(0));
            let d = (0..3).all(|s| {
                (0..3).all(|t| {
                    m.observe[s] != m.observe[t]
                        || ws.iter().all(|w| m.observe[m.run_word(s, w)] == m.observe[m.run_word(t, w)])
                })
            });
            assert!(a == b && b == c && c == d);
            if a {
                congruent += 1;
            } else {
                escaping += 1;
            }
        }
        assert!(congruent > 0 && escaping > 0);
    }

    #[test]
    fn shortest_separating_word_sits_exactly_between_horizons() {
        for m in machines() {
            for s in 0..3 {
                for t in 0..3 {
                    match m.separating_word(s, t) {
                        None => assert!(m.stabilized().1[s][t]),
                        Some(w) if w.is_empty() => assert!(!m.related(0)[s][t]),
                        Some(w) => {
                            // in R_{len-1}, out of R_len
                            assert!(m.related(w.len() - 1)[s][t]);
                            assert!(!m.related(w.len())[s][t]);
                            assert_ne!(m.observe[m.run_word(s, &w)], m.observe[m.run_word(t, &w)]);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn factored_report_preserves_and_unfactored_report_splits() {
        let g = |o: usize, a: usize, o2: usize| 9 * o + 3 * a + o2;
        let ws = words(2, 3);
        for m in machines() {
            for depth in 0..=3 {
                let r = m.related(depth);
                for s in 0..3 {
                    for t in 0..3 {
                        if r[s][t] {
                            for w in ws.iter().filter(|w| w.len() <= depth) {
                                assert_eq!(m.factored_trace(&g, s, w), m.factored_trace(&g, t, w));
                            }
                        }
                    }
                }
            }
        }
        // unfactored_report_splits_r0: constant observation, identity update; states 0 and 1
        // are related at every horizon, yet the report `fun s _ => s` tells them apart.
        let m = Moore { observe: vec![0, 0], update: vec![vec![0], vec![1]] };
        assert!((0..6).all(|n| m.related(n)[0][1]));
        let unfactored = |s: usize, w: &[usize]| -> Vec<usize> {
            let mut x = s;
            w.iter().map(|&a| { let out = x; x = m.update[x][a]; out }).collect()
        };
        assert_ne!(unfactored(0, &[0]), unfactored(1, &[0]));
    }

    #[test]
    fn minimal_quotient_is_coarsest_congruence_and_factors_runs() {
        let ws = words(2, 4);
        for m in machines() {
            let (_, rinf) = m.stabilized();
            let (q, class) = m.minimal_quotient();
            for s in 0..3 {
                // comparison_preserves_readout
                assert_eq!(q.observe[class[s]], m.observe[s]);
                for w in &ws {
                    // minimal_runWord / quotient_run
                    assert_eq!(q.run_word(class[s], w), class[m.run_word(s, w)]);
                    // quotient_word_observation
                    assert_eq!(q.observe[q.run_word(class[s], w)], m.observe[m.run_word(s, w)]);
                }
                for t in 0..3 {
                    // quotient_eq_iff_behavioral_eq
                    assert_eq!(class[s] == class[t], rinf[s][t]);
                    // unequal_classes_have_distinguishing_word
                    assert_eq!(class[s] != class[t], m.separating_word(s, t).is_some());
                    // rInfinity_coarsest_congruence, first two clauses
                    if rinf[s][t] {
                        assert_eq!(m.observe[s], m.observe[t]);
                        for a in 0..2 {
                            assert!(rinf[m.update[s][a]][m.update[t][a]]);
                        }
                    }
                }
            }
            // quotient_is_observable: the quotient is its own minimal quotient.
            assert_eq!(q.minimal_quotient().0, q);
            // Third clause / greatest_invariant_relation: every observation-respecting
            // update-closed relation is below R_∞.
            for mask in 0u32..512 {
                let r: Rel = (0..3).map(|x| (0..3).map(|y| mask >> (3 * x + y) & 1 == 1).collect()).collect();
                let respects = (0..3).all(|x| (0..3).all(|y| !r[x][y] || m.observe[x] == m.observe[y]));
                let closed = (0..3).all(|x| {
                    (0..3).all(|y| !r[x][y] || (0..2).all(|a| r[m.update[x][a]][m.update[y][a]]))
                });
                if respects && closed {
                    assert!((0..3).all(|x| (0..3).all(|y| !r[x][y] || rinf[x][y])));
                }
            }
        }
    }
}
