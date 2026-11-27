//! DER-39 — `lean4/WitnessedDifference/BehavioralQuotient.lean`.
//! Mirrors `run`, `BehavioralEq`, `BoundedBehavioralEq`, and the theorems
//! `behavioral_eq_observation`, `behavioral_eq_action`,
//! `greatest_invariant_relation`, `bounded_zero_iff_observation`,
//! `bounded_succ_iff`, `behavioral_eq_implies_bounded`,
//! `stabilized_bounded_relation_iff_behavioral`, `quotient_run`,
//! `quotient_word_observation`, `quotient_eq_iff_behavioral_eq`,
//! `unequal_classes_have_distinguishing_word`, `comparison_preserves_readout`,
//! `comparison_intertwines_action`, `comparison_commutes`,
//! `comparison_surjective`, `comparison_unique`, `quotient_is_observable`.
//!
//! Provenance: the refinement loop is ported from
//! TFQM@e45ed2e:code/rust/src/category_theory/finite_moore.rs
//! (`FiniteMoore::refine`, `behavioral_quotient`, `is_report_congruence`),
//! adapted: contexts index the outer table, readouts are `u64`, the signature
//! is the Lean recurrence `(observe x, class of each successor)`, and a
//! literal all-words comparison is added as an independent check. The
//! comparison map and distinguishing-word search are new.
//!
//! The Lean module assumes no finiteness and bounds no stabilisation time;
//! the stabilisation depth returned here is a fact about a finite carrier.

use super::finite::{all_maps, canonical, check_table, Res};
use std::collections::{BTreeMap, VecDeque};

/// A total deterministic action with a readout: `act[c][x]`, `observe[x]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Moore {
    act: Vec<Vec<usize>>,
    observe: Vec<u64>,
}

impl Moore {
    pub fn new(act: Vec<Vec<usize>>, observe: Vec<u64>) -> Res<Self> {
        let n = observe.len();
        if n == 0 {
            return Err("empty carrier refused");
        }
        for row in &act {
            if row.len() != n {
                return Err("action table shape refused");
            }
            check_table(row, n)?;
        }
        Ok(Self { act, observe })
    }
    pub fn states(&self) -> usize {
        self.observe.len()
    }
    pub fn contexts(&self) -> usize {
        self.act.len()
    }
    pub fn observe(&self, x: usize) -> Res<u64> {
        self.observe.get(x).copied().ok_or("state outside carrier refused")
    }
    pub fn step(&self, c: usize, x: usize) -> Res<usize> {
        let row = self.act.get(c).ok_or("context outside carrier refused")?;
        row.get(x).copied().ok_or("state outside carrier refused")
    }
    /// Lean `run`: the head of the word acts first.
    pub fn run(&self, word: &[usize], x: usize) -> Res<usize> {
        let mut state = x;
        if state >= self.states() {
            return Err("state outside carrier refused");
        }
        for &c in word {
            state = self.step(c, state)?;
        }
        Ok(state)
    }
    pub fn word_readout(&self, word: &[usize], x: usize) -> Res<u64> {
        self.observe(self.run(word, x)?)
    }

    fn refine(&self, labels: &[usize]) -> Vec<usize> {
        let signatures: Vec<(u64, Vec<usize>)> = (0..self.states())
            .map(|x| (self.observe[x], self.act.iter().map(|row| labels[row[x]]).collect()))
            .collect();
        canonical(&signatures)
    }

    /// Classes of `BoundedBehavioralEq depth`, by the recurrence of
    /// `bounded_zero_iff_observation` and `bounded_succ_iff`.
    pub fn bounded_partition(&self, depth: usize) -> Vec<usize> {
        let mut labels = canonical(&self.observe);
        for _ in 0..depth {
            labels = self.refine(&labels);
        }
        labels
    }

    /// Literal `BoundedBehavioralEq`: every word of length at most `depth`.
    pub fn bounded_eq_by_words(&self, depth: usize, x: usize, y: usize) -> Res<bool> {
        for length in 0..=depth {
            for word in all_maps(length, self.contexts())? {
                if self.word_readout(&word, x)? != self.word_readout(&word, y)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Classes of `BehavioralEq` and the first depth at which one further
    /// refinement changes nothing (`stabilized_bounded_relation_iff_behavioral`).
    pub fn behavioral_partition(&self) -> (Vec<usize>, usize) {
        let mut labels = canonical(&self.observe);
        let mut depth = 0;
        loop {
            let next = self.refine(&labels);
            if next == labels {
                return (labels, depth);
            }
            labels = next;
            depth += 1;
        }
    }

    /// A shortest word whose readouts differ from `x` and `y`, if any.
    pub fn distinguishing_word(&self, x: usize, y: usize) -> Res<Option<Vec<usize>>> {
        if x >= self.states() || y >= self.states() {
            return Err("state outside carrier refused");
        }
        let mut seen: BTreeMap<(usize, usize), Vec<usize>> = BTreeMap::new();
        let mut queue = VecDeque::new();
        seen.insert((x, y), Vec::new());
        queue.push_back((x, y));
        while let Some((a, b)) = queue.pop_front() {
            let word = seen[&(a, b)].clone();
            if self.observe[a] != self.observe[b] {
                return Ok(Some(word));
            }
            for c in 0..self.contexts() {
                let next = (self.act[c][a], self.act[c][b]);
                if !seen.contains_key(&next) {
                    let mut longer = word.clone();
                    longer.push(c);
                    seen.insert(next, longer);
                    queue.push_back(next);
                }
            }
        }
        Ok(None)
    }

    /// Hypotheses `hobserve` and `haction` of `greatest_invariant_relation`
    /// for the equivalence given by a label vector.
    pub fn is_readout_congruence(&self, partition: &[usize]) -> Res<bool> {
        if partition.len() != self.states() {
            return Err("partition length mismatch refused");
        }
        Ok((0..self.states()).all(|x| {
            (0..x).all(|y| {
                partition[x] != partition[y]
                    || (self.observe[x] == self.observe[y]
                        && self.act.iter().all(|row| partition[row[x]] == partition[row[y]]))
            })
        }))
    }

    /// `congruenceAction` and `congruenceObserve` on the blocks of a
    /// readout-respecting transition congruence. Returns the quotient system
    /// and the class map; refused when the partition is not such a congruence.
    pub fn quotient_by(&self, partition: &[usize]) -> Res<(Moore, Vec<usize>)> {
        if !self.is_readout_congruence(partition)? {
            return Err("not a readout-respecting transition congruence: refused");
        }
        let class = canonical(partition);
        let blocks = class.iter().copied().max().map_or(0, |m| m + 1);
        let mut observe = vec![0u64; blocks];
        let mut act = vec![vec![0usize; blocks]; self.contexts()];
        for x in 0..self.states() {
            observe[class[x]] = self.observe[x];
            for c in 0..self.contexts() {
                act[c][class[x]] = class[self.act[c][x]];
            }
        }
        Ok((Moore::new(act, observe)?, class))
    }

    /// `BehavioralState` with `quotientAction`, `quotientObserve`.
    pub fn behavioral_quotient(&self) -> Res<(Moore, Vec<usize>)> {
        self.quotient_by(&self.behavioral_partition().0)
    }

    /// Lean `comparisonMap`: block of the given congruence -> behavioural
    /// class. It is forced by `comparison_commutes`, so it is unique.
    pub fn comparison_map(&self, partition: &[usize]) -> Res<Vec<usize>> {
        let (_, block) = self.quotient_by(partition)?;
        let (_, class) = self.behavioral_quotient()?;
        let blocks = block.iter().copied().max().map_or(0, |m| m + 1);
        let mut map: Vec<Option<usize>> = vec![None; blocks];
        for x in 0..self.states() {
            match map[block[x]] {
                Some(old) if old != class[x] => {
                    return Err("congruence not inside behavioural equivalence")
                }
                _ => map[block[x]] = Some(class[x]),
            }
        }
        map.into_iter().map(|v| v.ok_or("empty block")).collect()
    }
}
