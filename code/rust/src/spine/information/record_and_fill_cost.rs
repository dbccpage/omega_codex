//! DER-144, DER-148. Change cost with a record of leftovers (exact minimum = potential)
//! and with filled marks (seed-23 cost plus the number of fills).
//!
//! Lean modules mirrored:
//! * `WitnessedDifference.FeedbackRecordCost` (DER-144): `RSt`, `potential`, `mass`,
//!   `Step16` (add term, add assertion, remove, admit leftover, identify), `Reach16`,
//!   `rise16_potential`, `fall16_potential`, `reach16_potential_parity`,
//!   `fewest_changes16_lower`, `reach16_by_additions`, `fewest_changes16`, `result16_iff`,
//!   `shortest_run_has_no_fall`, `leftOne_potential`, `ara16_potential`, `leftOne_admit`,
//!   `admission_not_cheaper`, `ara16_even_runs`, `size_not_cost_off_empty_record`,
//!   `nonwf_record_not_reached`, `step16_mass_le`.
//! * `WitnessedDifference.FilledMarkCost` (DER-148): `FSt`, `FStep` (the four changes and
//!   `fill`), `idF`, `fc`, `FSame`, `pot`, `FCost`, `FStep.pot_le`, `fcost_eq_of_wf`,
//!   `identify_two_filled_even`, `fill_needs_unfilled`, `Told`, `toldOne_told`,
//!   `awayOne_fixture`, `identify_tells`, `oneFilled_not_reach` (the filled half),
//!   `i2_unfills`.
//!   Not mirrored: the triple-record part (`Tri`, `carry`, `TSt`, `TStep`) and the
//!   reachability criteria `filled_reach_iff`, `seed23_criterion_fails_iff`.
//!
//! Legacy source: new, no legacy Rust source. Both Lean modules rebuild H3V7N5QF at
//! e38945d146faaa2c60dcae96cb6b6c6c5123bf38.
//!
//! Minima (task, comparison class, cost measure). The cost measure is the number of
//! changes from the empty state.
//! * DER-144, task: reach the well-formed recorded state `g` itself; comparison class:
//!   every run of the five changes; minimum `potential g = size + 2 * |record|`.
//! * DER-148, task: reach some filled state with the same fills and Same3 assertions;
//!   comparison class: every run of the four changes and `fill`; minimum
//!   `Cost3 + number of filled terms`.
//!
//! Breadth-first search to a bounded depth compared with the closed forms: a mechanised
//! mirror on the states within the bound, not a proof.

use super::change_cost::{glue, least_shift, St};
use std::collections::{BTreeMap, VecDeque};

/// Lean `RSt`: a state with a record of leftover pairs (kept sorted, a multiset).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct RSt {
    pub st: St,
    pub record: Vec<(u8, u8)>,
}

impl RSt {
    pub fn new(st: St, mut record: Vec<(u8, u8)>) -> RSt {
        record.sort_unstable();
        RSt { st, record }
    }
    /// Lean `WF`.
    pub fn wf(&self) -> bool {
        self.st.wf() && self.record.iter().all(|p| p.0 < self.st.n && p.1 < self.st.n)
    }
    /// Lean `potential = size + 2 * L.length`.
    pub fn potential(&self) -> usize {
        self.st.size() + 2 * self.record.len()
    }
    /// Lean `mass = A.length + L.length`.
    pub fn mass(&self) -> usize {
        self.st.atoms.len() + self.record.len()
    }
    /// Lean `Step16`, split as (`Rise16` successors, `Fall16` successors).
    pub fn steps(&self) -> (Vec<RSt>, Vec<RSt>) {
        let n = self.st.n;
        let mut rise = vec![RSt::new(St::new(n + 1, self.st.atoms.clone()), self.record.clone())];
        for q in 0..2u8 {
            for x in 0..n {
                for y in 0..n {
                    let mut a = self.st.atoms.clone();
                    a.push((q, x, y));
                    rise.push(RSt::new(St::new(n, a), self.record.clone()));
                }
            }
        }
        for (i, atom) in self.st.atoms.iter().enumerate() {
            let mut a = self.st.atoms.clone();
            a.remove(i);
            let mut l = self.record.clone();
            l.push((atom.1, atom.2));
            rise.push(RSt::new(St::new(n, a), l));
        }
        let mut fall = Vec::new();
        for (i, &(x, y)) in self.record.iter().enumerate() {
            for q in 0..2u8 {
                let mut a = self.st.atoms.clone();
                a.push((q, x, y));
                let mut l = self.record.clone();
                l.remove(i);
                fall.push(RSt::new(St::new(n, a), l));
            }
        }
        for u in 0..n {
            for v in 0..n {
                if u != v {
                    let l = self.record.iter().map(|p| (glue(n, u, v, p.0), glue(n, u, v, p.1))).collect();
                    fall.push(RSt::new(self.st.identify(u, v), l));
                }
            }
        }
        (rise, fall)
    }
}

/// Fewest changes from the empty recorded state to every state within `depth` changes.
pub fn record_distances(depth: usize) -> BTreeMap<RSt, usize> {
    bfs(RSt::new(St::empty(), vec![]), depth, |s| {
        let (mut r, f) = s.steps();
        r.extend(f);
        r
    })
}

fn bfs<T: Ord + Clone>(start: T, depth: usize, next: impl Fn(&T) -> Vec<T>) -> BTreeMap<T, usize> {
    let mut dist = BTreeMap::new();
    let mut queue = VecDeque::new();
    dist.insert(start.clone(), 0usize);
    queue.push_back(start);
    while let Some(g) = queue.pop_front() {
        let d = dist[&g];
        if d == depth {
            continue;
        }
        for h in next(&g) {
            if !dist.contains_key(&h) {
                dist.insert(h.clone(), d + 1);
                queue.push_back(h);
            }
        }
    }
    dist
}

/// Lean `FSt`: a state with a set of filled terms (bit `x` set when term `x` is filled).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct FSt {
    pub st: St,
    pub fills: u16,
}

impl FSt {
    /// Lean `FSt.fc`: the number of filled present terms.
    pub fn fc(&self) -> usize {
        (0..self.st.n).filter(|x| (self.fills >> x) & 1 == 1).count()
    }
    /// Lean `idF n u v F`: after an identification a term is filled when some term
    /// glued onto it was.
    pub fn id_fills(&self, u: u8, v: u8) -> u16 {
        let n = self.st.n;
        (0..n).filter(|w| (self.fills >> w) & 1 == 1).fold(0u16, |m, w| m | (1 << glue(n, u, v, w)))
    }
    /// Lean `FStep`: every filled state one change away.
    pub fn steps(&self) -> Vec<FSt> {
        let n = self.st.n;
        let mut out: Vec<FSt> = Vec::new();
        out.push(FSt { st: St::new(n + 1, self.st.atoms.clone()), fills: self.fills });
        for q in 0..2u8 {
            for x in 0..n {
                for y in 0..n {
                    let mut a = self.st.atoms.clone();
                    a.push((q, x, y));
                    out.push(FSt { st: St::new(n, a), fills: self.fills });
                }
            }
        }
        for i in 0..self.st.atoms.len() {
            let mut a = self.st.atoms.clone();
            a.remove(i);
            out.push(FSt { st: St::new(n, a), fills: self.fills });
        }
        for u in 0..n {
            for v in 0..n {
                if u != v {
                    out.push(FSt { st: self.st.identify(u, v), fills: self.id_fills(u, v) });
                }
            }
        }
        for x in 0..n {
            if (self.fills >> x) & 1 == 0 {
                out.push(FSt { st: self.st.clone(), fills: self.fills | (1 << x) });
            }
        }
        out
    }
    /// Lean `Told P`: a filled term carries a nonzero loop excess.
    pub fn told(&self) -> bool {
        (0..self.st.n).any(|x| (self.fills >> x) & 1 == 1 && self.st.excess(x, x) != 0)
    }
    /// The closed form of Lean `fcost_eq_of_wf`: seed-23 cost plus the fill count.
    pub fn fcost(&self, range: i64) -> usize {
        self.st.n as usize + least_shift(&self.st.excess_table(), range).0 + self.fc()
    }
}

/// Fewest changes from the bare empty state to every filled state within `depth` changes.
pub fn filled_distances(depth: usize) -> BTreeMap<FSt, usize> {
    bfs(FSt { st: St::empty(), fills: 0 }, depth, |s| s.steps())
}

#[cfg(test)]
mod tests {
    use super::super::change_cost::state_of_shift;
    use super::*;

    const R: u8 = 0;

    #[test]
    fn fewest_changes16() {
        // fewest_changes16, result16_iff, rise16_potential, fall16_potential,
        // step16_mass_le: within 6 changes every reached recorded state is well formed and
        // its distance is its potential; rises add 1 to the potential, falls subtract 1.
        let dist = record_distances(6);
        assert!(dist.len() > 500);
        for (g, &d) in &dist {
            assert!(g.wf());
            assert_eq!(d, g.potential(), "{g:?}");
            if d < 6 {
                let (rise, fall) = g.steps();
                assert!(rise.iter().all(|t| t.potential() == g.potential() + 1 && g.mass() <= t.mass()));
                assert!(fall.iter().all(|t| t.potential() + 1 == g.potential() && g.mass() <= t.mass()));
            }
        }
        // nonwf_record_not_reached
        assert!(!dist.contains_key(&RSt::new(St::empty(), vec![(0, 0)])));
    }

    #[test]
    fn admission_not_cheaper() {
        // leftOne_potential (3), ara16_potential (2), leftOne_admit, admission_not_cheaper,
        // size_not_cost_off_empty_record, ara16_even_runs (parity of the potential).
        let dist = record_distances(4);
        let ara = RSt::new(St::new(1, vec![(R, 0, 0)]), vec![]);
        let left_one = RSt::new(St::new(1, vec![]), vec![(0, 0)]);
        assert_eq!((left_one.potential(), ara.potential()), (3, 2));
        assert_eq!((dist[&ara], dist[&left_one]), (2, 3));
        assert!(left_one.steps().1.contains(&ara));
        assert_eq!(left_one.st.size(), 1);
        assert_ne!(dist[&left_one], left_one.st.size());
        // a run through leftOne reaches ara in 4 changes: same parity as the minimum 2
        assert_eq!((dist[&left_one] + 1) % 2, dist[&ara] % 2);
    }

    #[test]
    fn filled_cost_by_search() {
        // DER-148 fcost_eq_of_wf with FStep.pot_le: within 5 changes, every filled state
        // with n <= 2 needs at least Cost3 + fc changes, and the shifted plain state with
        // the same fills attains it.
        let dist = filled_distances(5);
        for (p, &d) in &dist {
            if p.st.n > 2 {
                continue;
            }
            let ex = p.st.excess_table();
            let (least, g) = least_shift(&ex, 5);
            let c = p.st.n as usize + least + p.fc();
            assert_eq!(c, p.fcost(5));
            assert!(c <= d, "{p:?}");
            let attained = FSt { st: state_of_shift(&ex, &g), fills: p.fills };
            assert_eq!(dist.get(&attained), Some(&c));
        }
    }

    #[test]
    fn filled_fixtures() {
        // identify_two_filled_even: FCost pairFilled 4, FCost pairIdentified 2, one change
        // apart (the cost falls by 2, so the parity argument of the unfilled system fails).
        // fill_needs_unfilled: filling a filled term changes nothing.
        let pair_filled = FSt { st: St::new(2, vec![]), fills: 0b11 };
        let pair_identified = FSt { st: pair_filled.st.identify(0, 1), fills: pair_filled.id_fills(0, 1) };
        assert!(pair_filled.steps().contains(&pair_identified));
        assert_eq!((pair_filled.fcost(3), pair_identified.fcost(3)), (4, 2));
        let dist = filled_distances(4);
        assert_eq!((dist[&pair_filled], dist[&pair_identified]), (4, 2));
        assert!(!pair_filled.steps().iter().any(|q| q.st == pair_filled.st && q.fc() > 2));
        // filled marks persist: no state within 4 changes of a filled term is bare
        // (oneFilled_not_reach, filled half), by search from oneFilled.
        let one_filled = FSt { st: St::new(1, vec![]), fills: 1 };
        let from = bfs(one_filled.clone(), 4, |s| s.steps());
        assert!(from.keys().all(|q| q.fc() >= 1));
        // i2_unfills (the idF half): gluing the unfilled new term onto the filled one keeps it filled.
        let two = FSt { st: St::new(2, vec![]), fills: 1 };
        assert_eq!(two.id_fills(0, 1) & 1, 1);
    }

    #[test]
    fn told_fixtures() {
        // toldOne_told, awayOne_fixture, identify_tells.
        let told_one = FSt { st: St::new(1, vec![(R, 0, 0)]), fills: 1 };
        assert!(told_one.told());
        let away = FSt { st: St::new(2, vec![(R, 1, 1)]), fills: 0b01 };
        assert!(!away.told());
        assert!(FSt { fills: away.fills | 0b10, ..away.clone() }.told());
        let two_way = FSt { st: St::new(2, vec![(R, 0, 1)]), fills: 0b11 };
        let glued = FSt { st: two_way.st.identify(0, 1), fills: two_way.id_fills(0, 1) };
        assert!(two_way.steps().contains(&glued));
        assert!(!two_way.told() && glued.told());
    }
}
