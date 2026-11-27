//! Chapter 6: reachability as a strict partial order, and strongly connected
//! components by Tarjan's algorithm.
//!
//! Port of `ch06_succession_order.py` (reconstructed from the Python). Python returned
//! a literal `is_transitive = True` "by construction"; this port checks transitivity
//! of the computed closure explicitly.
//! AuthorityEffect: None.

use std::collections::{BTreeMap, BTreeSet};

use super::{report, ChapterReport};
use crate::wdp::core_types::{invalid, mismatch, Outcome, Value};

fn adjacency(vertices: &[i64], edges: &[(i64, i64)]) -> Outcome<BTreeMap<i64, Vec<i64>>> {
    let mut adj: BTreeMap<i64, Vec<i64>> = vertices.iter().map(|v| (*v, Vec::new())).collect();
    for &(u, w) in edges {
        if !adj.contains_key(&w) {
            return Err(invalid(format!("Edge ({u}, {w}) names an unknown vertex")));
        }
        adj.get_mut(&u)
            .ok_or_else(|| invalid(format!("Edge ({u}, {w}) names an unknown vertex")))?
            .push(w);
    }
    Ok(adj)
}

/// (transitive, irreflexive) for the reachability relation (paths of length >= 1),
/// computed by Warshall's closure.
pub fn is_reachability_strict_partial_order(
    vertices: &[i64],
    edges: &[(i64, i64)],
) -> Outcome<(bool, bool)> {
    let adj = adjacency(vertices, edges)?;
    let mut reach: BTreeMap<i64, BTreeSet<i64>> =
        adj.iter().map(|(v, ws)| (*v, ws.iter().copied().collect())).collect();
    for k in vertices {
        for i in vertices {
            if reach[i].contains(k) {
                let rk = reach[k].clone();
                reach.get_mut(i).expect("vertex present").extend(rk);
            }
        }
    }
    let transitive = vertices
        .iter()
        .all(|i| reach[i].iter().all(|j| reach[j].is_subset(&reach[i])));
    let irreflexive = vertices.iter().all(|v| !reach[v].contains(v));
    Ok((transitive, irreflexive))
}

struct Tarjan<'a> {
    adj: &'a BTreeMap<i64, Vec<i64>>,
    index: usize,
    indices: BTreeMap<i64, usize>,
    low: BTreeMap<i64, usize>,
    stack: Vec<i64>,
    on_stack: BTreeSet<i64>,
    sccs: Vec<Vec<i64>>,
}

impl Tarjan<'_> {
    fn connect(&mut self, v: i64) {
        self.indices.insert(v, self.index);
        self.low.insert(v, self.index);
        self.index += 1;
        self.stack.push(v);
        self.on_stack.insert(v);
        let adj = self.adj;
        for &w in &adj[&v] {
            if !self.indices.contains_key(&w) {
                self.connect(w);
                let lw = self.low[&w];
                let lv = self.low.get_mut(&v).expect("visited");
                *lv = (*lv).min(lw);
            } else if self.on_stack.contains(&w) {
                let iw = self.indices[&w];
                let lv = self.low.get_mut(&v).expect("visited");
                *lv = (*lv).min(iw);
            }
        }
        if self.low[&v] == self.indices[&v] {
            let mut comp = Vec::new();
            loop {
                let w = self.stack.pop().expect("v is on the stack");
                self.on_stack.remove(&w);
                comp.push(w);
                if w == v {
                    break;
                }
            }
            comp.sort();
            self.sccs.push(comp);
        }
    }
}

/// Strongly connected components, each sorted, listed in sorted order.
pub fn tarjan_scc_condensation(vertices: &[i64], edges: &[(i64, i64)]) -> Outcome<Vec<Vec<i64>>> {
    let adj = adjacency(vertices, edges)?;
    let mut t = Tarjan {
        adj: &adj,
        index: 0,
        indices: BTreeMap::new(),
        low: BTreeMap::new(),
        stack: Vec::new(),
        on_stack: BTreeSet::new(),
        sccs: Vec::new(),
    };
    for &v in vertices {
        if !t.indices.contains_key(&v) {
            t.connect(v);
        }
    }
    let mut sccs = t.sccs;
    sccs.sort();
    Ok(sccs)
}

/// The chain 0 -> 1 -> 2 is a strict order; the 2-cycle is not irreflexive and
/// condenses to one component.
pub fn evaluate_ch06() -> Outcome<ChapterReport> {
    let (tr1, irr1) = is_reachability_strict_partial_order(&[0, 1, 2], &[(0, 1), (1, 2)])?;
    if !(tr1 && irr1) {
        return Err(mismatch("DAG reachability failed to form a strict partial order"));
    }
    let (_, irr2) = is_reachability_strict_partial_order(&[0, 1], &[(0, 1), (1, 0)])?;
    if irr2 {
        return Err(mismatch("Cyclic graph falsely claimed irreflexive reachability"));
    }
    let sccs = tarjan_scc_condensation(&[0, 1], &[(0, 1), (1, 0)])?;
    if sccs != vec![vec![0, 1]] {
        return Err(mismatch(format!(
            "Tarjan condensation mismatch: expected [[0, 1]], got {sccs:?}"
        )));
    }
    Ok(report([
        ("chapter", Value::from(6i64)),
        ("dag_is_strict_partial_order", Value::from(true)),
        ("cycle_fails_irreflexivity", Value::from(true)),
        ("tarjan_scc_condensation_correct", Value::from(true)),
    ]))
}
