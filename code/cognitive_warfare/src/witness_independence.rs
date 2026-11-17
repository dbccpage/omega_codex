//! Test civilization, slice 1: independence of witnesses (DER-10603).
//!
//! Rust twin of `lean4/CognitiveWarfare/TestCiv/WitnessIndependence.lean`.
//! Actors are numbered `0..size`. An actor may have observed the claim
//! directly, may have heard it from other actors, and may wear an
//! institution's uniform. The origins of a belief are the observers upstream
//! of it along `heard`; the number of independent witnesses is the number of
//! origins, not the number of voices.
//!
//! Two counters are given: `reach_fuel` mirrors the Lean definition step for
//! step (explicit step budget), and `origins` is a cycle-safe graph search
//! with no budget. Integers and booleans only.

use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Civ {
    pub observes: Vec<bool>,
    pub heard: Vec<Vec<usize>>,
    pub authority: Vec<bool>,
}

impl Civ {
    pub fn size(&self) -> usize {
        self.observes.len()
    }

    /// Lean `reach`: within `fuel` steps along `heard`, actor `b`'s belief goes
    /// back to observer `r`.
    pub fn reach_fuel(&self, fuel: usize, b: usize, r: usize) -> bool {
        if fuel == 0 {
            return false;
        }
        (b == r && self.observes[b]) || self.heard[b].iter().any(|&a| self.reach_fuel(fuel - 1, a, r))
    }

    /// Lean `origins`, listed in increasing order.
    pub fn origins_fuel(&self, fuel: usize, b: usize) -> BTreeSet<usize> {
        (0..self.size()).filter(|&r| self.reach_fuel(fuel, b, r)).collect()
    }

    /// Origins by graph search: every observer reachable from `b` along
    /// `heard`, `b` included. Terminates on cycles.
    pub fn origins(&self, b: usize) -> BTreeSet<usize> {
        let mut seen = vec![false; self.size()];
        let mut stack = vec![b];
        let mut out = BTreeSet::new();
        while let Some(a) = stack.pop() {
            if std::mem::replace(&mut seen[a], true) {
                continue;
            }
            if self.observes[a] {
                out.insert(a);
            }
            stack.extend(self.heard[a].iter().copied().filter(|&p| !seen[p]));
        }
        out
    }

    pub fn witness_count(&self, b: usize) -> usize {
        self.origins(b).len()
    }

    /// Distinct witnesses behind a set of voices (for example two alarms an
    /// immune gate wants to treat as independent signals).
    pub fn joint_witnesses(&self, voices: &[usize]) -> BTreeSet<usize> {
        voices.iter().flat_map(|&v| self.origins(v)).collect()
    }

    /// Lean `civWitnessCount` at budget `fuel`.
    pub fn civ_witness_count_fuel(&self, fuel: usize) -> usize {
        (0..self.size())
            .filter(|&r| (0..self.size()).any(|b| self.reach_fuel(fuel, b, r)))
            .count()
    }

    pub fn civ_witness_count(&self) -> usize {
        self.joint_witnesses(&(0..self.size()).collect::<Vec<_>>()).len()
    }
}

/// Actor 0 observed; actors `1..=n` repeat actor 0.
pub fn star(n: usize) -> Civ {
    Civ {
        observes: (0..=n).map(|b| b == 0).collect(),
        heard: (0..=n).map(|b| if b == 0 { vec![] } else { vec![0] }).collect(),
        authority: vec![false; n + 1],
    }
}

/// Actors `0..k` observed (anonymous sources); actor `k` (the outlet, in
/// uniform) heard from all of them; actors `k+1..=k+n` repeat the outlet.
/// `heard[k]` is `[k-1, ..., 0]`, the order of Lean `upto k`.
pub fn fan(k: usize, n: usize) -> Civ {
    let size = k + 1 + n;
    Civ {
        observes: (0..size).map(|b| b < k).collect(),
        heard: (0..size)
            .map(|b| {
                if b < k {
                    vec![]
                } else if b == k {
                    (0..k).rev().collect()
                } else {
                    vec![k]
                }
            })
            .collect(),
        authority: (0..size).map(|b| b == k).collect(),
    }
}

/// `n+1` actors, each citing the next, nobody observing.
pub fn ring(n: usize) -> Civ {
    Civ {
        observes: vec![false; n + 1],
        heard: (0..=n).map(|b| vec![(b + 1) % (n + 1)]).collect(),
        authority: vec![false; n + 1],
    }
}

pub fn three_observers() -> Civ {
    Civ { observes: vec![true; 3], heard: vec![vec![]; 3], authority: vec![false; 3] }
}

/// Origins by transitive closure (Warshall), an oracle independent of both
/// counters above.
pub fn origins_by_closure(c: &Civ, b: usize) -> BTreeSet<usize> {
    let n = c.size();
    let mut up = vec![vec![false; n]; n];
    for (i, row) in up.iter_mut().enumerate() {
        row[i] = true;
        for &p in &c.heard[i] {
            row[p] = true;
        }
    }
    for k in 0..n {
        for i in 0..n {
            if up[i][k] {
                for j in 0..n {
                    if up[k][j] {
                        up[i][j] = true;
                    }
                }
            }
        }
    }
    (0..n).filter(|&r| up[b][r] && c.observes[r]).collect()
}
