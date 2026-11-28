use std::collections::{BTreeMap, BTreeSet};

type Literal = (u8, bool);
type Clause = Vec<Literal>;

struct Layout {
    // Each occurrence records its variable, sign, clause, and cluster.
    slots: Vec<(u8, bool, usize, usize)>,
    tests: Vec<(usize, usize)>,
}

impl Layout {
    fn new(formula: &[Clause], clusters: usize) -> Self {
        assert!(clusters > 0);
        let width = formula.len().div_ceil(clusters).max(1);
        let mut slots = Vec::new();
        let mut tests = Vec::new();
        let mut previous = BTreeMap::new();
        for (clause, literals) in formula.iter().enumerate() {
            for &(variable, sign) in literals {
                let index = slots.len();
                if let Some(last) = previous.insert(variable, index) {
                    tests.push((last, index));
                }
                slots.push((variable, sign, clause, clause / width));
            }
        }
        Self { slots, tests }
    }

    fn incident_bits(&self) -> usize {
        2 * self
            .tests
            .iter()
            .filter(|&&(a, b)| self.slots[a].3 != self.slots[b].3)
            .count()
    }

    fn counts_by_occurrence(&self, clauses: usize) -> usize {
        let bit = |state: usize, slot| (state >> slot) & 1usize == 1usize;
        (0..1usize << self.slots.len())
            .filter(|&state| {
                self.tests
                    .iter()
                    .all(|&(a, b)| bit(state, a) == bit(state, b))
                    && (0..clauses).all(|c| {
                        self.slots
                            .iter()
                            .enumerate()
                            .any(|(i, &(_, sign, clause, _))| clause == c && bit(state, i) == sign)
                    })
            })
            .count()
    }
}

fn support_total(formula: &[Clause], clusters: usize) -> usize {
    let width = formula.len().div_ceil(clusters).max(1);
    let mut incidence = 0;
    let mut variables = BTreeSet::new();
    for group in formula.chunks(width) {
        let local: BTreeSet<_> = group.iter().flatten().map(|&(v, _)| v).collect();
        incidence += local.len();
        variables.extend(local);
    }
    2 * (incidence - variables.len())
}

fn count_by_variable(formula: &[Clause]) -> usize {
    let variables: BTreeSet<_> = formula.iter().flatten().map(|&(v, _)| v).collect();
    let indices: BTreeMap<_, _> = variables.iter().enumerate().map(|(i, &v)| (v, i)).collect();
    (0..1usize << variables.len())
        .filter(|&state| {
            formula.iter().all(|clause| {
                clause
                    .iter()
                    .any(|&(v, sign)| ((state >> indices[&v]) & 1 == 1) == sign)
            })
        })
        .count()
}

#[test]
fn same_unit_clauses_have_different_network_totals() {
    let x = vec![(0, true)];
    let y = vec![(1, true)];
    let together = vec![x.clone(), x.clone(), y.clone(), y.clone()];
    let apart = vec![x.clone(), y.clone(), x, y];
    for (formula, expected) in [(&together, 0), (&apart, 4)] {
        let layout = Layout::new(formula, 2);
        assert_eq!(layout.incident_bits(), expected);
        assert_eq!(layout.counts_by_occurrence(4), 1);
        assert_eq!(count_by_variable(formula), 1);
    }
}

#[test]
fn ordered_occurrences_match_cluster_support_and_model_counts() {
    let clauses = [
        vec![],
        vec![(0, true)],
        vec![(0, false)],
        vec![(1, true)],
        vec![(1, false)],
        vec![(0, true), (0, true)],
        vec![(0, true), (1, false)],
        vec![(1, true), (0, false)],
    ];
    let mut layouts = 0;
    for length in 0..=4 {
        for mut code in 0..clauses.len().pow(length) {
            let formula: Vec<_> = (0..length)
                .map(|_| {
                    let clause = clauses[code % clauses.len()].clone();
                    code /= clauses.len();
                    clause
                })
                .collect();
            let count = count_by_variable(&formula);
            for groups in 1..=5 {
                let layout = Layout::new(&formula, groups);
                assert_eq!(layout.incident_bits(), support_total(&formula, groups));
                assert_eq!(layout.counts_by_occurrence(formula.len()), count);
                layouts += 1;
            }
        }
    }
    assert_eq!(layouts, 23_405);
}
