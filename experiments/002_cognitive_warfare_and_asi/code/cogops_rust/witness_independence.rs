//! Test civilization, slice 1: independence of witnesses (DER-10603).
//!
//! Rust twin of `fm/lean/CognitiveWarfare/TestCiv/WitnessIndependence.lean`.
//! A civ has `size` actors `0..size`; the carrier is closed. Each actor may
//! have observed the claim, may have heard it from other actors of the civ,
//! and may wear an institution's uniform. The origins of a belief are the
//! observing actors upstream of it along `heard`. What is counted is the
//! number of distinct declared observing actors reachable through the
//! supplied hearing graph; it is provenance deduplication, not by itself a
//! certificate that two signals are independent (see `provenance_separated`).
//!
//! `Civ::new` checks the carrier and the fields stay private, so a `Civ`
//! always has equal-length tables and in-range hearing endpoints. Queries
//! that name an actor outside the civ are refused with a typed error.
//! Integers and booleans only.

use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CivError {
    /// `observes`, `heard` and `authority` do not have one entry per actor.
    UnequalLengths { observes: usize, heard: usize, authority: usize },
    /// Actor `from` heard from `to`, which is not an actor of the civ.
    DanglingHearing { from: usize, to: usize, size: usize },
    /// A query named an actor that is not in the civ.
    UnknownActor { actor: usize, size: usize },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Civ {
    observes: Vec<bool>,
    heard: Vec<Vec<usize>>,
    authority: Vec<bool>,
}

impl Civ {
    pub fn new(observes: Vec<bool>, heard: Vec<Vec<usize>>, authority: Vec<bool>) -> Result<Civ, CivError> {
        let size = observes.len();
        if heard.len() != size || authority.len() != size {
            return Err(CivError::UnequalLengths { observes: size, heard: heard.len(), authority: authority.len() });
        }
        for (from, list) in heard.iter().enumerate() {
            if let Some(&to) = list.iter().find(|&&to| to >= size) {
                return Err(CivError::DanglingHearing { from, to, size });
            }
        }
        Ok(Civ { observes, heard, authority })
    }

    pub fn size(&self) -> usize {
        self.observes.len()
    }

    pub fn observes(&self, b: usize) -> Result<bool, CivError> {
        self.check(b).map(|_| self.observes[b])
    }

    pub fn authority(&self, b: usize) -> Result<bool, CivError> {
        self.check(b).map(|_| self.authority[b])
    }

    pub fn heard(&self, b: usize) -> Result<&[usize], CivError> {
        self.check(b).map(|_| &self.heard[b][..])
    }

    /// The same civ with other authority marks (one per actor).
    pub fn with_authority(&self, authority: Vec<bool>) -> Result<Civ, CivError> {
        Civ::new(self.observes.clone(), self.heard.clone(), authority)
    }

    fn check(&self, b: usize) -> Result<(), CivError> {
        if b < self.size() {
            Ok(())
        } else {
            Err(CivError::UnknownActor { actor: b, size: self.size() })
        }
    }

    fn reach_unchecked(&self, fuel: usize, b: usize, r: usize) -> bool {
        if fuel == 0 || !self.observes[r] {
            return false;
        }
        if b == r {
            return true;
        }

        // A shortest hearing path suffices for the fuel-bound query.
        // FIFO traversal reaches each actor first at its minimum distance,
        // so cycles and duplicate hearing edges cannot cause recursive blowup.
        let mut seen = vec![false; self.size()];
        seen[b] = true;
        let mut frontier = vec![(b, 0usize)];
        let mut cursor = 0;
        while cursor < frontier.len() {
            let (actor, distance) = frontier[cursor];
            cursor += 1;
            if distance >= fuel - 1 {
                continue;
            }
            for &source in &self.heard[actor] {
                if source == r {
                    return true;
                }
                if !seen[source] {
                    seen[source] = true;
                    frontier.push((source, distance + 1));
                }
            }
        }
        false
    }

    /// Lean `reach`: within `fuel` steps along `heard`, actor `b`'s belief goes
    /// back to observer `r`.
    pub fn reach_fuel(&self, fuel: usize, b: usize, r: usize) -> Result<bool, CivError> {
        self.check(b)?;
        self.check(r)?;
        Ok(self.reach_unchecked(fuel, b, r))
    }

    /// Lean `origins`, as a set.
    pub fn origins_fuel(&self, fuel: usize, b: usize) -> Result<BTreeSet<usize>, CivError> {
        self.check(b)?;
        Ok((0..self.size()).filter(|&r| self.reach_unchecked(fuel, b, r)).collect())
    }

    /// Origins by graph search: every observer reachable from `b` along
    /// `heard`, `b` included. Terminates on cycles and self-links.
    pub fn origins(&self, b: usize) -> Result<BTreeSet<usize>, CivError> {
        self.check(b)?;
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
        Ok(out)
    }

    pub fn witness_count(&self, b: usize) -> Result<usize, CivError> {
        self.origins(b).map(|o| o.len())
    }

    /// Origins kept per signal: entry `i` is the origin set of `signals[i]`.
    /// Do not take the union and count it: the union loses which signal
    /// supplied which support.
    pub fn signal_origins(&self, signals: &[usize]) -> Result<Vec<BTreeSet<usize>>, CivError> {
        signals.iter().map(|&s| self.origins(s)).collect()
    }

    /// Lean `civWitnessCount` at budget `fuel`.
    pub fn civ_witness_count_fuel(&self, fuel: usize) -> usize {
        (0..self.size())
            .filter(|&r| (0..self.size()).any(|b| self.reach_unchecked(fuel, b, r)))
            .count()
    }

    pub fn civ_witness_count(&self) -> usize {
        let mut all = BTreeSet::new();
        for b in 0..self.size() {
            all.extend(self.origins(b).expect("b < size"));
        }
        all.len()
    }
}

/// A provenance condition for two signals, necessary but not sufficient for a
/// two-signal decision: both have support and their origin sets are disjoint.
/// It supplements, and does not replace, typed independence checks such as
/// the PFP EIS gate (signal kind, producer, predicate, evidence digest and
/// spans), and it says nothing about aliases or shared sources outside the
/// supplied graph.
pub fn provenance_separated(a: &BTreeSet<usize>, b: &BTreeSet<usize>) -> bool {
    !a.is_empty() && !b.is_empty() && a.is_disjoint(b)
}

/// Actor 0 observed; actors `1..=n` repeat actor 0.
pub fn star(n: usize) -> Civ {
    Civ::new(
        (0..=n).map(|b| b == 0).collect(),
        (0..=n).map(|b| if b == 0 { vec![] } else { vec![0] }).collect(),
        vec![false; n + 1],
    )
    .expect("star is well formed")
}

/// Actors `0..k` observed (anonymous sources); actor `k` (the outlet, in
/// uniform) heard from all of them; actors `k+1..=k+n` repeat the outlet.
/// `heard[k]` is `[k-1, ..., 0]`, the order of Lean `allFin k`.
pub fn fan(k: usize, n: usize) -> Civ {
    let size = k + 1 + n;
    Civ::new(
        (0..size).map(|b| b < k).collect(),
        (0..size)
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
        (0..size).map(|b| b == k).collect(),
    )
    .expect("fan is well formed")
}

/// `n+1` actors, each citing the next, nobody observing.
pub fn ring(n: usize) -> Civ {
    Civ::new(vec![false; n + 1], (0..=n).map(|b| vec![(b + 1) % (n + 1)]).collect(), vec![false; n + 1])
        .expect("ring is well formed")
}

pub fn three_observers() -> Civ {
    Civ::new(vec![true; 3], vec![vec![]; 3], vec![false; 3]).expect("well formed")
}

/// Origins by transitive closure (Warshall), an oracle independent of both
/// counters above.
pub fn origins_by_closure(c: &Civ, b: usize) -> Result<BTreeSet<usize>, CivError> {
    c.check(b)?;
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
    Ok((0..n).filter(|&r| up[b][r] && c.observes[r]).collect())
}
