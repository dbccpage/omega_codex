//! DER-89 — `lean4/WitnessedDifference/LocalToGlobalConfluence.lean`.
//! Mirrors `ReflTransStep`, `Joinable`, `IsLocallyConfluent`, `IsConfluent`,
//! `IsNormalForm`, `IsTerminating`, `Eqv`, `ExternalCanonicalMinimizer`,
//! `kleeneEdge`, and the theorems `local_to_global_confluence`,
//! `normal_form_terminal`, `normal_form_unique`,
//! `normal_form_unique_of_terminating`, `eqv_of_reflTransStep`,
//! `eqv_of_joinable`, `joinable_of_eqv`, `eqv_iff_joinable`,
//! `canonical_minimizer_elimination`, `external_minimizer_subsumption`,
//! `kleene_locally_confluent`, `kleene_not_confluent`,
//! `kleene_not_terminating`, `termination_hypothesis_needed`.
//!
//! Provenance: the reachability, fork-joinability and Kahn termination checks
//! are ported from TFQM@e45ed2e:code/rust/src/category_theory/rewriting.rs
//! (`ForwardGraph::reachable`, `check_pair`, `confluence_errors`,
//! `decreasing_ranks`), adapted from string-named cells to a Bool edge table
//! on `0..n`. Confluence, normal forms, the equivalence closure and the
//! Kleene fixture are new (the Lean module cites 19L57G1@217130a
//! `research/endogenous_continuum/lean/InternalQuotienting.lean`).
//!
//! On a finite carrier `IsTerminating` (every state accessible under the
//! converse step) holds exactly when the step graph has no cycle; that is
//! what `is_terminating` decides. Termination, local confluence and
//! confluence are decided properties of the instance, not derived. The
//! normal form is a representative, not a minimum under any cost.

use super::finite::{canonical, merge, Res};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepRelation {
    edge: Vec<Vec<bool>>,
}

impl StepRelation {
    pub fn new(n: usize, edges: &[(usize, usize)]) -> Res<Self> {
        let mut edge = vec![vec![false; n]; n];
        for &(x, y) in edges {
            if x >= n || y >= n {
                return Err("edge outside carrier refused");
            }
            edge[x][y] = true;
        }
        Ok(Self { edge })
    }
    pub fn states(&self) -> usize {
        self.edge.len()
    }
    pub fn step(&self, x: usize, y: usize) -> bool {
        x < self.states() && y < self.states() && self.edge[x][y]
    }
    /// Lean `ReflTransStep x _` as a membership vector.
    pub fn reach(&self, x: usize) -> Res<Vec<bool>> {
        if x >= self.states() {
            return Err("state outside carrier refused");
        }
        let mut reached = vec![false; self.states()];
        let mut stack = vec![x];
        while let Some(node) = stack.pop() {
            if reached[node] {
                continue;
            }
            reached[node] = true;
            stack.extend((0..self.states()).filter(|&y| self.edge[node][y]));
        }
        Ok(reached)
    }
    /// Lean `Joinable`: the least common descendant, if any.
    pub fn join(&self, a: usize, b: usize) -> Res<Option<usize>> {
        let (left, right) = (self.reach(a)?, self.reach(b)?);
        Ok((0..self.states()).find(|&z| left[z] && right[z]))
    }
    /// A one-step fork `(x, y1, y2)` that is not joinable, if any.
    pub fn local_confluence_failure(&self) -> Res<Option<(usize, usize, usize)>> {
        for x in 0..self.states() {
            for y1 in 0..self.states() {
                for y2 in 0..y1 {
                    if self.edge[x][y1] && self.edge[x][y2] && self.join(y1, y2)?.is_none() {
                        return Ok(Some((x, y2, y1)));
                    }
                }
            }
        }
        Ok(None)
    }
    pub fn is_locally_confluent(&self) -> Res<bool> {
        Ok(self.local_confluence_failure()?.is_none())
    }
    /// A multi-step fork `(x, y1, y2)` that is not joinable, if any.
    pub fn confluence_failure(&self) -> Res<Option<(usize, usize, usize)>> {
        for x in 0..self.states() {
            let from = self.reach(x)?;
            for y1 in 0..self.states() {
                for y2 in 0..y1 {
                    if from[y1] && from[y2] && self.join(y1, y2)?.is_none() {
                        return Ok(Some((x, y2, y1)));
                    }
                }
            }
        }
        Ok(None)
    }
    pub fn is_confluent(&self) -> Res<bool> {
        Ok(self.confluence_failure()?.is_none())
    }
    /// Lean `IsNormalForm`.
    pub fn is_normal_form(&self, x: usize) -> bool {
        x < self.states() && self.edge[x].iter().all(|&e| !e)
    }
    /// Kahn's algorithm: true exactly when the step graph is acyclic.
    pub fn is_terminating(&self) -> bool {
        let n = self.states();
        let mut indegree: Vec<usize> =
            (0..n).map(|y| (0..n).filter(|&x| self.edge[x][y]).count()).collect();
        let mut ready: Vec<usize> = (0..n).filter(|&v| indegree[v] == 0).collect();
        let mut removed = 0;
        while let Some(node) = ready.pop() {
            removed += 1;
            for y in 0..n {
                if self.edge[node][y] {
                    indegree[y] -= 1;
                    if indegree[y] == 0 {
                        ready.push(y);
                    }
                }
            }
        }
        removed == n
    }
    /// All normal forms reachable from `x`.
    pub fn normal_forms_of(&self, x: usize) -> Res<Vec<usize>> {
        let from = self.reach(x)?;
        Ok((0..self.states()).filter(|&z| from[z] && self.is_normal_form(z)).collect())
    }
    /// The reachable normal form of `x`; refused unless there is exactly one.
    pub fn normal_form(&self, x: usize) -> Res<usize> {
        match self.normal_forms_of(x)?.as_slice() {
            [n] => Ok(*n),
            [] => Err("no reachable normal form: refused"),
            _ => Err("reachable normal form not unique: refused"),
        }
    }
    /// Classes of Lean `Eqv` (the equivalence closure of the step).
    pub fn eqv_classes(&self) -> Vec<usize> {
        let mut labels: Vec<usize> = (0..self.states()).collect();
        for x in 0..self.states() {
            for y in 0..self.states() {
                if self.edge[x][y] {
                    merge(&mut labels, x, y);
                }
            }
        }
        canonical(&labels)
    }
    /// Fields of Lean `ExternalCanonicalMinimizer` for a declared selector.
    pub fn is_external_minimizer(&self, select: &[usize]) -> Res<bool> {
        if select.len() != self.states() {
            return Err("selector shape refused");
        }
        let classes = self.eqv_classes();
        let invariant = (0..self.states())
            .all(|a| (0..a).all(|b| classes[a] != classes[b] || select[a] == select[b]));
        let fixed = (0..self.states()).all(|n| !self.is_normal_form(n) || select[n] == n);
        Ok(invariant && fixed)
    }
}

/// Lean `kleeneEdge` on `Fin 4`: 0 <-> 1, 0 -> 2, 1 -> 3.
pub fn kleene() -> StepRelation {
    StepRelation::new(4, &[(0, 1), (1, 0), (0, 2), (1, 3)]).expect("fixture is well formed")
}
