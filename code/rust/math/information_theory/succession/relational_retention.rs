//! DER-35 (WDP-RELATIONAL-RETENTION-BISIMULATION-AND-ACYCLIC-REACHABILITY) and
//! TFQ-0668 (PGW-WDP-SC21-RELATIONAL-RETENTION).
//!
//! Lean module mirrored on finite instances: `fm/lean/Math/WitnessedDifference/RelationalRetention.lean`
//! (`identity_bisimulation`, `converse_bisimulation`, `composite_bisimulation`,
//! `bisimilar_refl/symm/trans`, `greatest_bisimulation`,
//! `quotient_successor_representative_independence`, `quotient_step_from_representative`,
//! `refinement_fixed_point_is_bisimulation`, `refinement_fixed_point_below_bisimilar`,
//! `refinement_preserves_equivalence`, `approximation_equivalence`,
//! `bisimilar_below_approximation`, `stabilized_approximation_iff_bisimilar`,
//! `reachability_strict_iff_acyclic`, `cycle_refutes_any_strict_extension`,
//! `swapping_symmetry_forbids_asymmetric_pair`). `comparison_unique` is a statement about
//! functions out of a quotient type and has no finite kernel here beyond the class map.
//!
//! Legacy source: reconstructed from the Lean statements. The legacy counterpart is
//! anomalon@cdbd787a `omega_engine/crates_rs/omega_wdp/src/relational_retention.rs` (an adapter
//! over `omega_category_theory::finite_relational`); only its module outline was read and no
//! code is ported, because it depends on crates this kernel does not have.
//!
//! On a finite system `Bisimilar` (an existential over relations in Lean) is computed as the
//! stable member of the descending `Approximation` chain; that identification is the content
//! of `stabilized_approximation_iff_bisimilar` and is cross-checked in the tests against
//! direct enumeration of all bisimulations on small systems. A mirror, not a proof.

/// A finite labelled transition system with a report on states.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lts {
    pub states: usize,
    pub labels: usize,
    /// `step[label][x]` lists the successors of `x` under `label`.
    pub step: Vec<Vec<Vec<usize>>>,
    pub report: Vec<usize>,
}

/// A relation on `0..n` as a boolean matrix.
pub type Rel = Vec<Vec<bool>>;

impl Lts {
    /// Builds a system from a list of `(label, from, to)` triples.
    pub fn new(states: usize, labels: usize, triples: &[(usize, usize, usize)], report: Vec<usize>) -> Self {
        let mut step = vec![vec![Vec::new(); states]; labels];
        for &(l, x, y) in triples {
            if !step[l][x].contains(&y) {
                step[l][x].push(y);
            }
        }
        Lts { states, labels, step, report }
    }

    fn matched(&self, r: &Rel, x: usize, y: usize) -> bool {
        (0..self.labels).all(|l| {
            self.step[l][x].iter().all(|&x2| self.step[l][y].iter().any(|&y2| r[x2][y2]))
                && self.step[l][y].iter().all(|&y2| self.step[l][x].iter().any(|&x2| r[x2][y2]))
        })
    }

    /// `IsBisimulation step report R`.
    pub fn is_bisimulation(&self, r: &Rel) -> bool {
        (0..self.states).all(|x| {
            (0..self.states)
                .all(|y| !r[x][y] || (self.report[x] == self.report[y] && self.matched(r, x, y)))
        })
    }

    /// `Refinement step report R`.
    pub fn refinement(&self, r: &Rel) -> Rel {
        (0..self.states)
            .map(|x| {
                (0..self.states)
                    .map(|y| r[x][y] && self.report[x] == self.report[y] && self.matched(r, x, y))
                    .collect()
            })
            .collect()
    }

    /// `Approximation step report depth`.
    pub fn approximation(&self, depth: usize) -> Rel {
        let mut r: Rel = (0..self.states)
            .map(|x| (0..self.states).map(|y| self.report[x] == self.report[y]).collect())
            .collect();
        for _ in 0..depth {
            r = self.refinement(&r);
        }
        r
    }

    /// The first depth at which the approximation chain is stable, with the stable relation.
    pub fn stabilized(&self) -> (usize, Rel) {
        let mut depth = 0;
        let mut r = self.approximation(0);
        loop {
            let next = self.refinement(&r);
            if next == r {
                return (depth, r);
            }
            r = next;
            depth += 1;
        }
    }

    /// `Bisimilar`, computed as the stable approximation.
    pub fn bisimilar(&self) -> Rel {
        self.stabilized().1
    }

    /// Class index of each state under `Bisimilar` (least representative).
    pub fn classes(&self) -> Vec<usize> {
        let b = self.bisimilar();
        (0..self.states).map(|x| (0..self.states).find(|&y| b[x][y]).unwrap()).collect()
    }

    /// `quotientStep` on representatives: `∃ y, step label x y ∧ Bisimilar y z`.
    pub fn quotient_step(&self, label: usize, x: usize, z: usize) -> bool {
        let b = self.bisimilar();
        self.step[label][x].iter().any(|&y| b[y][z])
    }
}

/// Whether a relation is an equivalence.
pub fn is_equivalence(r: &Rel) -> bool {
    let n = r.len();
    (0..n).all(|x| r[x][x])
        && (0..n).all(|x| (0..n).all(|y| !r[x][y] || r[y][x]))
        && (0..n).all(|x| (0..n).all(|y| (0..n).all(|z| !(r[x][y] && r[y][z]) || r[x][z])))
}

/// Pointwise containment of relations.
pub fn rel_le(a: &Rel, b: &Rel) -> bool {
    a.iter().zip(b).all(|(ra, rb)| ra.iter().zip(rb).all(|(&p, &q)| !p || q))
}

/// `Reach edge`: the transitive closure of an edge relation (non-empty chains).
pub fn reach(edge: &Rel) -> Rel {
    let n = edge.len();
    let mut r = edge.clone();
    for k in 0..n {
        for i in 0..n {
            for j in 0..n {
                if r[i][k] && r[k][j] {
                    r[i][j] = true;
                }
            }
        }
    }
    r
}

/// `Acyclic edge`: no state reaches itself.
pub fn acyclic(edge: &Rel) -> bool {
    let r = reach(edge);
    (0..edge.len()).all(|x| !r[x][x])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rel_from_mask(n: usize, mask: u32) -> Rel {
        (0..n).map(|x| (0..n).map(|y| mask >> (x * n + y) & 1 == 1).collect()).collect()
    }

    fn lts3(step_mask: u32, report_mask: u32) -> Lts {
        let triples: Vec<(usize, usize, usize)> = (0..9)
            .filter(|i| step_mask >> i & 1 == 1)
            .map(|i| (0, i / 3, i % 3))
            .collect();
        Lts::new(3, 1, &triples, (0..3).map(|i| (report_mask >> i & 1) as usize).collect())
    }

    #[test]
    fn fork_fixture_separates_branching_from_linear() {
        // 0 -a-> 1, 0 -a-> 2, 1 -b-> 3;   4 -a-> 5, 5 -b-> 6. All reports equal.
        // 0 has an a-successor (2) with no b-move; 4 has none: not bisimilar.
        let l = Lts::new(
            7,
            2,
            &[(0, 0, 1), (0, 0, 2), (1, 1, 3), (0, 4, 5), (1, 5, 6)],
            vec![0; 7],
        );
        let (depth, b) = l.stabilized();
        assert_eq!(depth, 2);
        assert!(!b[0][4]);
        assert!(b[1][5] && b[3][6] && b[2][3]);
        assert_eq!(l.classes(), vec![0, 1, 2, 2, 4, 1, 2]);
        assert!(l.approximation(0)[0][4] && l.approximation(1)[0][4] && !l.approximation(2)[0][4]);
    }

    #[test]
    fn greatest_bisimulation_on_all_three_state_systems() {
        // One label, three states, two reports: 512 step relations x 8 reports.
        for sm in 0..512u32 {
            for rm in 0..8u32 {
                let l = lts3(sm, rm);
                let b = l.bisimilar();
                // greatest_bisimulation, bisimilar_refl/symm/trans, approximation_equivalence
                assert!(l.is_bisimulation(&b));
                assert!(is_equivalence(&b));
                // identity_bisimulation
                assert!(l.is_bisimulation(&rel_from_mask(3, 0b100_010_001)));
                // bisimilar_below_approximation and descent of the chain
                for d in 0..4 {
                    let a = l.approximation(d);
                    assert!(is_equivalence(&a));
                    assert!(rel_le(&b, &a));
                    assert!(rel_le(&l.approximation(d + 1), &a));
                    // stabilized_approximation_iff_bisimilar
                    if l.approximation(d + 1) == a {
                        assert_eq!(a, b);
                    }
                }
                // quotient_successor_representative_independence
                for x in 0..3 {
                    for y in 0..3 {
                        if b[x][y] {
                            for z in 0..3 {
                                assert_eq!(l.quotient_step(0, x, z), l.quotient_step(0, y, z));
                            }
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn every_bisimulation_is_below_bisimilar_and_closure_laws() {
        // A spread of systems, against all 512 relations on three states.
        for sm in (0..512u32).step_by(5) {
            for rm in [0u32, 1, 5] {
                let l = lts3(sm, rm);
                let b = l.bisimilar();
                let mut bisims = Vec::new();
                for m in 0..512u32 {
                    let r = rel_from_mask(3, m);
                    if l.is_bisimulation(&r) {
                        // refinement_fixed_point_below_bisimilar
                        assert!(rel_le(&r, &b));
                        // refinement_fixed_point_is_bisimulation (converse direction)
                        assert_eq!(l.refinement(&r), r);
                        // converse_bisimulation
                        let conv: Rel = (0..3).map(|x| (0..3).map(|y| r[y][x]).collect()).collect();
                        assert!(l.is_bisimulation(&conv));
                        bisims.push(r);
                    } else {
                        assert!(l.refinement(&r) != r);
                    }
                }
                // composite_bisimulation on the first few pairs
                for r in bisims.iter().take(6) {
                    for t in bisims.iter().take(6) {
                        let comp: Rel = (0..3)
                            .map(|x| (0..3).map(|z| (0..3).any(|y| r[x][y] && t[y][z])).collect())
                            .collect();
                        assert!(l.is_bisimulation(&comp));
                    }
                }
            }
        }
    }

    #[test]
    fn refinement_preserves_equivalence_on_three_states() {
        for sm in (0..512u32).step_by(3) {
            let l = lts3(sm, 2);
            for m in 0..512u32 {
                let r = rel_from_mask(3, m);
                if is_equivalence(&r) {
                    assert!(is_equivalence(&l.refinement(&r)));
                }
            }
        }
    }

    #[test]
    fn reachability_strict_iff_acyclic_and_cycle_refutes_strict_extension() {
        for em in 0..512u32 {
            let e = rel_from_mask(3, em);
            let r = reach(&e);
            // Reach is transitive; irreflexive exactly when acyclic.
            assert!((0..3).all(|x| (0..3).all(|y| (0..3).all(|z| !(r[x][y] && r[y][z]) || r[x][z]))));
            assert_eq!((0..3).all(|x| !r[x][x]), acyclic(&e));
            // cycle_refutes_any_strict_extension: a cyclic edge relation has no transitive
            // irreflexive relation containing it.
            if !acyclic(&e) {
                for om in 0..512u32 {
                    let o = rel_from_mask(3, om);
                    let strict = (0..3).all(|x| !o[x][x])
                        && (0..3).all(|x| (0..3).all(|y| (0..3).all(|z| !(o[x][y] && o[y][z]) || o[x][z])));
                    assert!(!(strict && rel_le(&e, &o)));
                }
            }
        }
    }

    #[test]
    fn swapping_symmetry_forbids_asymmetric_pair() {
        // swap exchanges 0 and 1 and fixes 2. No asymmetric swap-invariant order holds 0 < 1.
        let swap = [1usize, 0, 2];
        let mut invariant_asymmetric = 0;
        for om in 0..512u32 {
            let o = rel_from_mask(3, om);
            let asym = (0..3).all(|x| (0..3).all(|y| !(o[x][y] && o[y][x])));
            let inv = (0..3).all(|x| (0..3).all(|y| !o[x][y] || o[swap[x]][swap[y]]));
            if asym && inv {
                invariant_asymmetric += 1;
                assert!(!o[0][1] && !o[1][0]);
            }
        }
        assert!(invariant_asymmetric > 1);
    }
}
