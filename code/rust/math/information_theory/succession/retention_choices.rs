//! DER-36 (WDP-RETENTION-CHOICES-AND-NONTRANSITIVE-TOLERANCE) and TFQ-0669
//! (PGW-WDP-SC22-RETENTION-CHOICES).
//!
//! Lean module mirrored on finite instances: `fm/lean/Math/WitnessedDifference/RetentionChoices.lean`
//! (`every_packet_reassembles`, `independently_combined_projections`,
//! `word_compatible_is_forward_compatible`, `greatest_forward_relation`,
//! `word_compatible_reflexive`, `word_compatible_symmetric`,
//! `comparison_transitive_implies_word_compatible_transitive`,
//! `word_compatible_equivalence_iff_transitive`, `raw_readout_descends_iff`,
//! `fixed_point_free_output_symmetry_refutes_readout`,
//! `word_compatible_below_every_approximation`, `approximation_respects_reports`,
//! `stabilized_approximation_iff_word_compatible`, `run_identity`,
//! `identity_updates_word_compatible_iff`, `declared_tolerance_reflexive_symmetric`,
//! `static_tolerance_nontransitive_countermodel`).
//!
//! Legacy source: adapted from anomalon@cdbd787a
//! `omega_engine/crates_rs/omega_category_theory/src/finite_retention_choices.rs`
//! (`FiniteRetentionData::greatest_forward_relation`, `is_forward_compatible`,
//! `relation_is_equivalence`, `raw_report_quotient_admissible`, and the fixture
//! `tolerance_is_not_an_equivalence_or_a_literal_report_quotient`). Not carried: the
//! `RetentionSignature` code-triple counting, the error type and the receipt wrapper.
//!
//! `WordCompatible` quantifies over all words in Lean. Here it is computed as the stable
//! member of `forwardApproximation` (the Lean theorem
//! `stabilized_approximation_iff_word_compatible`), and the tests cross-check that against
//! direct enumeration of words up to a stated length. A mirror, not a proof.

/// A relation as a boolean matrix.
pub type Rel = Vec<Vec<bool>>;

/// A finite `Packet`: update, readout, and a declared comparison on reports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Packet {
    /// `updates[x][i]` is `update i x`.
    pub updates: Vec<Vec<usize>>,
    /// `reports[x]` is `readout x`.
    pub reports: Vec<usize>,
    /// The comparison on report values.
    pub comparison: Rel,
    pub label_count: usize,
}

impl Packet {
    /// `assemble update readout comparison`, with index and shape refusal.
    pub fn assemble(
        updates: Vec<Vec<usize>>,
        reports: Vec<usize>,
        comparison: Rel,
        label_count: usize,
    ) -> Result<Self, &'static str> {
        let n = reports.len();
        if updates.len() != n
            || updates.iter().any(|row| row.len() != label_count || row.iter().any(|&t| t >= n))
        {
            return Err("update table shape or target out of range");
        }
        let m = comparison.len();
        if comparison.iter().any(|row| row.len() != m) || reports.iter().any(|&r| r >= m) {
            return Err("comparison shape or report out of range");
        }
        Ok(Packet { updates, reports, comparison, label_count })
    }

    fn states(&self) -> usize {
        self.reports.len()
    }

    /// `run update word x`.
    pub fn run(&self, word: &[usize], x: usize) -> usize {
        word.iter().fold(x, |s, &i| self.updates[s][i])
    }

    /// `forwardApproximation p depth`.
    pub fn forward_approximation(&self, depth: usize) -> Rel {
        let n = self.states();
        let mut r: Rel = (0..n)
            .map(|x| (0..n).map(|y| self.comparison[self.reports[x]][self.reports[y]]).collect())
            .collect();
        for _ in 0..depth {
            r = self.refine(&r);
        }
        r
    }

    fn refine(&self, r: &Rel) -> Rel {
        let n = self.states();
        (0..n)
            .map(|x| {
                (0..n)
                    .map(|y| {
                        r[x][y]
                            && (0..self.label_count)
                                .all(|i| r[self.updates[x][i]][self.updates[y][i]])
                    })
                    .collect()
            })
            .collect()
    }

    /// The greatest forward-compatible relation, with the depth at which the chain stabilised.
    pub fn greatest_forward_relation(&self) -> (usize, Rel) {
        let mut depth = 0;
        let mut r = self.forward_approximation(0);
        loop {
            let next = self.refine(&r);
            if next == r {
                return (depth, r);
            }
            r = next;
            depth += 1;
        }
    }

    /// `WordCompatible`, checked directly on every word of length at most `max_len`.
    pub fn word_compatible_bounded(&self, max_len: usize, x: usize, y: usize) -> bool {
        let mut frontier = vec![(x, y)];
        for _ in 0..=max_len {
            if frontier.iter().any(|&(a, b)| !self.comparison[self.reports[a]][self.reports[b]]) {
                return false;
            }
            let mut next: Vec<(usize, usize)> = frontier
                .iter()
                .flat_map(|&(a, b)| (0..self.label_count).map(move |i| (a, b, i)))
                .map(|(a, b, i)| (self.updates[a][i], self.updates[b][i]))
                .collect();
            next.sort_unstable();
            next.dedup();
            frontier = next;
        }
        true
    }

    /// `ForwardCompatible p R`.
    pub fn is_forward_compatible(&self, r: &Rel) -> bool {
        let n = self.states();
        (0..n).all(|x| {
            (0..n).all(|y| {
                !r[x][y]
                    || (self.comparison[self.reports[x]][self.reports[y]]
                        && (0..self.label_count).all(|i| r[self.updates[x][i]][self.updates[y][i]]))
            })
        })
    }

    /// Whether a state quotient is admissible: the greatest forward relation is an equivalence.
    pub fn state_quotient_admissible(&self) -> bool {
        is_equivalence(&self.greatest_forward_relation().1)
    }

    /// `raw_readout_descends_iff`, right-hand side: reports are constant on related pairs.
    pub fn raw_readout_descends(&self) -> bool {
        let r = self.greatest_forward_relation().1;
        let n = self.states();
        is_equivalence(&r) && (0..n).all(|x| (0..n).all(|y| !r[x][y] || self.reports[x] == self.reports[y]))
    }
}

/// Whether a relation is reflexive, symmetric and transitive.
pub fn is_equivalence(r: &Rel) -> bool {
    is_reflexive(r) && is_symmetric(r) && is_transitive(r)
}

/// Reflexivity.
pub fn is_reflexive(r: &Rel) -> bool {
    (0..r.len()).all(|x| r[x][x])
}

/// Symmetry.
pub fn is_symmetric(r: &Rel) -> bool {
    (0..r.len()).all(|x| (0..r.len()).all(|y| r[x][y] == r[y][x]))
}

/// Transitivity.
pub fn is_transitive(r: &Rel) -> bool {
    let n = r.len();
    (0..n).all(|x| (0..n).all(|y| (0..n).all(|z| !(r[x][y] && r[y][z]) || r[x][z])))
}

/// `nontransitiveTolerance` on `ThreeReport` (`a = 0`, `b = 1`, `c = 2`).
pub fn nontransitive_tolerance() -> Rel {
    vec![vec![true, true, false], vec![true, true, true], vec![false, true, true]]
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rel(n: usize, mask: u32) -> Rel {
        (0..n).map(|x| (0..n).map(|y| mask >> (x * n + y) & 1 == 1).collect()).collect()
    }

    #[test]
    fn static_tolerance_nontransitive_countermodel() {
        let t = nontransitive_tolerance();
        // declared_tolerance_reflexive_symmetric
        assert!(is_reflexive(&t) && is_symmetric(&t) && !is_transitive(&t));
        // Packet ThreeReport Unit ThreeReport with identity update and readout id.
        let p = Packet::assemble(vec![vec![0], vec![1], vec![2]], vec![0, 1, 2], t.clone(), 1).unwrap();
        let (depth, w) = p.greatest_forward_relation();
        // identity_updates_word_compatible_iff: word compatibility is the comparison itself.
        assert_eq!((depth, &w), (0, &t));
        assert!(w[0][1] && w[1][2] && !w[0][2]);
        assert!(!p.state_quotient_admissible());
        assert!(!p.raw_readout_descends());
        // run_identity
        assert_eq!(p.run(&[0, 0, 0, 0], 2), 2);
    }

    #[test]
    fn universal_comparison_gives_a_quotient_without_readout_descent() {
        let p = Packet::assemble(vec![vec![0], vec![1]], vec![0, 1], vec![vec![true; 2]; 2], 1).unwrap();
        assert!(p.state_quotient_admissible());
        assert!(!p.raw_readout_descends());
    }

    #[test]
    fn assemble_refuses_bad_shapes_and_projections_are_independent() {
        assert!(Packet::assemble(vec![vec![2]], vec![0], vec![vec![true]], 1).is_err());
        assert!(Packet::assemble(vec![vec![0]], vec![1], vec![vec![true]], 1).is_err());
        assert!(Packet::assemble(vec![vec![0, 0]], vec![0], vec![vec![true]], 1).is_err());
        let (u, r, c) = (vec![vec![1], vec![0]], vec![1, 0], rel(2, 0b0110));
        let p = Packet::assemble(u.clone(), r.clone(), c.clone(), 1).unwrap();
        // independently_combined_projections / every_packet_reassembles
        assert_eq!((&p.updates, &p.reports, &p.comparison), (&u, &r, &c));
        assert_eq!(Packet::assemble(p.updates.clone(), p.reports.clone(), p.comparison.clone(), 1).unwrap(), p);
    }

    #[test]
    fn greatest_forward_relation_on_all_small_packets() {
        // Three states, two labels sampled, two reports, all 16 comparisons on the reports.
        let mut seen_non_equivalence = false;
        for um in (0..729usize).step_by(7) {
            let updates: Vec<Vec<usize>> = (0..3)
                .map(|x| vec![um / 3usize.pow(x as u32) % 3, um / 3usize.pow(3 + x as u32) % 3])
                .collect();
            for rm in [0b001u32, 0b011, 0b101] {
                let reports: Vec<usize> = (0..3).map(|i| (rm >> i & 1) as usize).collect();
                for cm in 0..16 {
                    let cmp = rel(2, cm);
                    let p = Packet::assemble(updates.clone(), reports.clone(), cmp.clone(), 2).unwrap();
                    let (depth, w) = p.greatest_forward_relation();
                    // word_compatible_is_forward_compatible
                    assert!(p.is_forward_compatible(&w));
                    for x in 0..3 {
                        for y in 0..3 {
                            // stabilized_approximation_iff_word_compatible, against direct
                            // enumeration of all words of length <= 9 (>= pairs of states).
                            assert_eq!(w[x][y], p.word_compatible_bounded(9, x, y));
                            // approximation_respects_reports,
                            // word_compatible_below_every_approximation
                            for d in 0..=depth + 1 {
                                let a = p.forward_approximation(d);
                                assert!(!a[x][y] || cmp[reports[x]][reports[y]]);
                                assert!(!w[x][y] || a[x][y]);
                            }
                        }
                    }
                    // greatest_forward_relation: every forward-compatible R is below w.
                    for m in 0..512 {
                        let r = rel(3, m);
                        if p.is_forward_compatible(&r) {
                            assert!((0..3).all(|x| (0..3).all(|y| !r[x][y] || w[x][y])));
                        }
                    }
                    // word_compatible_reflexive / symmetric / transitive transfer
                    if is_reflexive(&cmp) {
                        assert!(is_reflexive(&w));
                    }
                    if is_symmetric(&cmp) {
                        assert!(is_symmetric(&w));
                    }
                    if is_transitive(&cmp) {
                        assert!(is_transitive(&w));
                    }
                    // word_compatible_equivalence_iff_transitive
                    if is_reflexive(&cmp) && is_symmetric(&cmp) {
                        assert_eq!(is_equivalence(&w), is_transitive(&w));
                    }
                    seen_non_equivalence |= !is_equivalence(&w);
                }
            }
        }
        assert!(seen_non_equivalence);
    }

    #[test]
    fn fixed_point_free_output_symmetry_refutes_readout() {
        // On two reports the only fixed-point-free permutation is the swap; no readout value
        // is invariant under it, so no state can exist with an invariant readout.
        let permute = [1usize, 0];
        assert!((0..2).all(|o| permute[o] != o));
        assert!(!(0..2).any(|readout_value| permute[readout_value] == readout_value));
    }
}
