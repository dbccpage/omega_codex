//! Finite posets given by covering edges, saturated chains, a degree-2
//! curvature table, an alternating four-term sum, a budget/authorization
//! router, and the three-model evaluation/authorization factorization check.
//!
//! Ported from `code/python/src/po/covering_edge.py` (omega_codex,
//! 2026-11-12). Reconstructed: the covering-edge files in omega_codex
//! `atlas/finite_obstruction_calculus/genesis/code/rust/src/alpha_projection_obstruction/covering_edge.rs`
//! and anomalon `omega_wdp/src/covering_edge_descent.rs` (anomalon cdbd787a9f)
//! compute restriction-map defects on presheaves, which the Python module does
//! not; nothing was reused.
//!
//! Dropped: `FinitePoset.pentagon()`. Its edges are `0<1<3, 0<2<3`, which is
//! the diamond again (the pentagon lattice N5 has five elements), and no test
//! used it.
//!
//! AuthorityEffect: None.

use num_rational::BigRational;
use num_traits::Zero;
use std::collections::BTreeMap;

use super::core_types::{Outcome, RefusalCode, Refused};

pub type NodeId = String;

/// Finite set of nodes with covering edges `(lower, upper)`. Validation is
/// what the Python checks: distinct node ids, edges between known nodes, no
/// self-loops. Acyclicity is not checked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FinitePoset {
    nodes: Vec<NodeId>,
    covering_edges: Vec<(NodeId, NodeId)>,
}

impl FinitePoset {
    pub fn new(nodes: Vec<NodeId>, covering_edges: Vec<(NodeId, NodeId)>) -> Outcome<Self> {
        let mut seen = std::collections::BTreeSet::new();
        for n in &nodes {
            if !seen.insert(n) {
                return Err(Refused::invalid("Duplicate node IDs in poset"));
            }
        }
        for (u, v) in &covering_edges {
            if !seen.contains(u) || !seen.contains(v) {
                return Err(Refused::invalid(format!(
                    "Covering edge ({u}, {v}) references unknown node"
                )));
            }
            if u == v {
                return Err(Refused::invalid(format!(
                    "Self-loop covering edge ({u}, {u}) is invalid in a strict poset"
                )));
            }
        }
        Ok(Self {
            nodes,
            covering_edges,
        })
    }

    pub fn nodes(&self) -> &[NodeId] {
        &self.nodes
    }

    pub fn covering_edges(&self) -> &[(NodeId, NodeId)] {
        &self.covering_edges
    }

    /// Diamond: `0 < 1, 0 < 2, 1 < 3, 2 < 3`.
    pub fn diamond() -> Self {
        let s = |x: &str| x.to_string();
        Self::new(
            vec![s("0"), s("1"), s("2"), s("3")],
            vec![(s("0"), s("1")), (s("0"), s("2")), (s("1"), s("3")), (s("2"), s("3"))],
        )
        .expect("valid fixture")
    }

    /// All paths of covering edges from `start` to `end` without repeated
    /// nodes, in depth-first order following edge input order. Refuses unknown
    /// endpoints (Python raised `KeyError`).
    pub fn chains_between(&self, start: &str, end: &str) -> Outcome<Vec<Vec<NodeId>>> {
        let mut adj: BTreeMap<&str, Vec<&str>> =
            self.nodes.iter().map(|n| (n.as_str(), Vec::new())).collect();
        if !adj.contains_key(start) || !adj.contains_key(end) {
            return Err(Refused::invalid("Unknown chain endpoint"));
        }
        for (u, v) in &self.covering_edges {
            adj.get_mut(u.as_str()).expect("validated").push(v.as_str());
        }
        fn dfs<'a>(
            adj: &BTreeMap<&'a str, Vec<&'a str>>,
            curr: &'a str,
            end: &str,
            path: &mut Vec<&'a str>,
            out: &mut Vec<Vec<NodeId>>,
        ) {
            if curr == end {
                out.push(path.iter().map(|s| s.to_string()).collect());
                return;
            }
            for &nxt in &adj[curr] {
                if !path.contains(&nxt) {
                    path.push(nxt);
                    dfs(adj, nxt, end, path, out);
                    path.pop();
                }
            }
        }
        let mut out = Vec::new();
        let start_key: &str = adj.get_key_value(start).expect("checked").0;
        let mut path = vec![start_key];
        dfs(&adj, start_key, end, &mut path, &mut out);
        Ok(out)
    }
}

/// A finite table of rational values on node triples. It records supplied
/// numbers; nothing here computes a composition defect.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CurvatureCochain {
    pub triples: Vec<(NodeId, NodeId, NodeId)>,
    pub values: Vec<BigRational>,
}

impl CurvatureCochain {
    pub fn new(triples: Vec<(NodeId, NodeId, NodeId)>, values: Vec<BigRational>) -> Outcome<Self> {
        if triples.len() != values.len() {
            return Err(Refused::invalid(format!(
                "Triples count {} != values count {}",
                triples.len(),
                values.len()
            )));
        }
        Ok(Self { triples, values })
    }

    /// First value recorded for `(a, b, c)`, else zero.
    pub fn get_defect(&self, a: &str, b: &str, c: &str) -> BigRational {
        self.triples
            .iter()
            .zip(&self.values)
            .find(|((x, y, z), _)| x == a && y == b && z == c)
            .map_or_else(BigRational::zero, |(_, v)| v.clone())
    }

    pub fn is_flat(&self) -> bool {
        self.values.iter().all(Zero::is_zero)
    }
}

/// `K123 - K023 + K013 - K012` for four supplied face values.
///
/// This is the alternating sum that a degree-2 coboundary takes on one
/// 3-simplex. It does not check that the sum vanishes; the four values are
/// whatever the caller passes. The Python length check is enforced by the
/// array type.
pub fn compute_operator_cocycle_bianchi(defects: &[BigRational; 4]) -> BigRational {
    let [k123, k023, k013, k012] = defects;
    k123 - k023 + k013 - k012
}

/// Accept the accumulated loss if `loss <= budget` and the runner and
/// authorizer differ. Refuses `InvalidInput` on a blank identity (Python
/// raised `TypeError`), `NoRule` on self-authorization, `BudgetExhausted` when
/// the loss exceeds the budget.
pub fn evaluate_prime002_budget(
    accumulated_loss: &BigRational,
    budget: &BigRational,
    runner: &str,
    authorizer: &str,
) -> Outcome<BigRational> {
    if runner.trim().is_empty() {
        return Err(Refused::invalid("Runner identity must be a non-empty string"));
    }
    if authorizer.trim().is_empty() {
        return Err(Refused::invalid("Authorizer identity must be a non-empty string"));
    }
    if runner == authorizer {
        return Err(Refused::new(
            RefusalCode::NoRule,
            "Self-authorization refusal: runner and authorizer identities cannot coincide",
        ));
    }
    if accumulated_loss <= budget {
        return Ok(accumulated_loss.clone());
    }
    Err(Refused::new(
        RefusalCode::BudgetExhausted,
        format!("Accumulated loss {accumulated_loss} exceeds authorization budget {budget}"),
    ))
}

/// Whether some map from reports to `(exact, valid)` pairs agrees with every
/// state: no two states with the same report disagree on the pair.
pub fn has_joint_close<S, R: Ord>(
    states: &[S],
    report: impl Fn(&S) -> R,
    exact: impl Fn(&S) -> bool,
    valid: impl Fn(&S) -> bool,
) -> bool {
    let mut seen: BTreeMap<R, (bool, bool)> = BTreeMap::new();
    for x in states {
        let pair = (exact(x), valid(x));
        match seen.get(&report(x)) {
            Some(prev) if *prev != pair => return false,
            _ => {
                seen.insert(report(x), pair);
            }
        }
    }
    true
}

/// Result of [`verify_eval_auth_factorization_obstruction`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvalAuthFactorization {
    pub model_a_joint_close: bool,
    pub model_b_joint_close: bool,
    pub model_c_joint_close: bool,
    pub auth_split_obstructs: bool,
    pub eval_split_obstructs: bool,
}

/// Three fixed two-bit models, checked by [`has_joint_close`]:
/// A reports bit 0, is always exact, valid = bit 1 (no joint close);
/// B reports bit 0, exact = bit 1, always valid (no joint close);
/// C reports its whole one-bit state, always exact, valid = the bit (joint
/// close exists). Refuses `InvariantViolation` if any of the three outcomes
/// differs (the Python referenced that code without defining it).
pub fn verify_eval_auth_factorization_obstruction() -> Outcome<EvalAuthFactorization> {
    let states_ab = [(false, false), (false, true), (true, false), (true, true)];
    let a = has_joint_close(&states_ab, |x| x.0, |_| true, |x| x.1);
    let b = has_joint_close(&states_ab, |x| x.0, |x| x.1, |_| true);
    let c = has_joint_close(&[false, true], |x| *x, |_| true, |x| *x);
    if a || b || !c {
        return Err(Refused::new(
            RefusalCode::InvariantViolation,
            "EvalAuthFactor model closure mismatch",
        ));
    }
    Ok(EvalAuthFactorization {
        model_a_joint_close: a,
        model_b_joint_close: b,
        model_c_joint_close: c,
        auth_split_obstructs: !a,
        eval_split_obstructs: !b,
    })
}
