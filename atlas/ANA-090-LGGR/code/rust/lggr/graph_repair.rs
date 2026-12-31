//! Exact graph L1 repair retained from the Python cochain monitor.
//! DAG/Atlas: LGGR-C14 (certificate), LGGR-C17 (cycle obstruction).
//! A bounded search returns a result only after independent primal/dual replay.
//! This does not prove termination or a general Lean optimization theorem.
use crate::{linear, q, Q};
use num_traits::{Signed, Zero};
use std::collections::{BTreeSet, VecDeque};

#[derive(Clone, Debug)]
pub struct Edge {
    pub from: usize,
    pub to: usize,
    pub value: Q,
    pub weight: Q,
}

#[derive(Debug)]
pub struct Repair {
    pub potential: Vec<Q>,
    pub dual: Vec<Q>,
    pub cost: Q,
    pub pivots: usize,
}

#[derive(Clone)]
struct Arc {
    to: usize,
    reverse: usize,
    capacity: Q,
    edge: Option<usize>,
}

fn arc(g: &mut [Vec<Arc>], u: usize, v: usize, forward: Q, backward: Q, edge: Option<usize>) {
    let (a, b) = (g[u].len(), g[v].len());
    g[u].push(Arc {
        to: v,
        reverse: b,
        capacity: forward,
        edge,
    });
    g[v].push(Arc {
        to: u,
        reverse: a,
        capacity: backward,
        edge: None,
    });
}

// Circulate the fixed signs of nonzero residuals through zero-residual edges.
// Failure to saturate supplies yields the strict-descent reachable cut.
fn dual_or_cut(n: usize, edges: &[Edge], residual: &[Q]) -> Result<Vec<Q>, BTreeSet<usize>> {
    let mut z = vec![q(0); edges.len()];
    let mut supply = vec![q(0); n];
    for (i, e) in edges.iter().enumerate() {
        z[i] = if residual[i].is_zero() {
            q(0)
        } else {
            residual[i].signum() * &e.weight
        };
        supply[e.from] -= &z[i];
        supply[e.to] += &z[i];
    }
    let total: Q = supply.iter().filter(|s| s.is_positive()).cloned().sum();
    if total.is_zero() {
        return Ok(z);
    }
    // Integer super-node indices cannot collide with supplied vertex names.
    let (source, sink) = (n, n + 1);
    let mut graph = vec![Vec::new(); n + 2];
    for (v, s) in supply.iter().enumerate() {
        if s.is_positive() {
            arc(&mut graph, source, v, s.clone(), q(0), None);
        }
        if s.is_negative() {
            arc(&mut graph, v, sink, -s, q(0), None);
        }
    }
    for (i, e) in edges.iter().enumerate() {
        if residual[i].is_zero() && e.from != e.to {
            arc(
                &mut graph,
                e.from,
                e.to,
                e.weight.clone(),
                e.weight.clone(),
                Some(i),
            );
        }
    }
    let mut flow = q(0);
    while flow < total {
        let mut seen = vec![false; n + 2];
        let mut parent = vec![None; n + 2];
        seen[source] = true;
        let mut queue = VecDeque::from([source]);
        while let Some(u) = queue.pop_front() {
            for (i, a) in graph[u].iter().enumerate() {
                if a.capacity.is_positive() && !seen[a.to] {
                    seen[a.to] = true;
                    parent[a.to] = Some((u, i));
                    queue.push_back(a.to);
                }
            }
        }
        if !seen[sink] {
            return Err((0..n).filter(|v| seen[*v]).collect());
        }
        let mut amount = &total - &flow;
        let mut v = sink;
        while v != source {
            let (u, i) = parent[v].unwrap();
            amount = amount.min(graph[u][i].capacity.clone());
            v = u;
        }
        v = sink;
        while v != source {
            let (u, i) = parent[v].unwrap();
            let reverse = graph[u][i].reverse;
            graph[u][i].capacity -= &amount;
            graph[v][reverse].capacity += &amount;
            v = u;
        }
        flow += amount;
    }
    for arcs in &graph[..n] {
        for a in arcs {
            if let Some(i) = a.edge {
                z[i] = &edges[i].weight - &a.capacity;
            }
        }
    }
    Ok(z)
}

/// Finite rational graph optimization. Parallel edges, loops and disconnected
/// components are allowed. `pivot_limit` bounds the descent iterations; exhaustion
/// is an error, never an asserted optimum. Empty graphs have zero repair cost.
pub fn solve(n: usize, edges: &[Edge], pivot_limit: usize) -> Result<Repair, String> {
    if edges
        .iter()
        .any(|e| e.from >= n || e.to >= n || !e.weight.is_positive())
    {
        return Err("invalid endpoint or nonpositive edge weight".into());
    }
    let mut x = vec![q(0); n];
    let mut residual: Vec<_> = edges.iter().map(|e| e.value.clone()).collect();
    let cost = |rs: &[Q]| -> Q { rs.iter().zip(edges).map(|(a, e)| a.abs() * &e.weight).sum() };
    let mut current = cost(&residual);
    for pivots in 0..=pivot_limit {
        match dual_or_cut(n, edges, &residual) {
            Ok(z) => {
                if !edges.is_empty() {
                    let endpoints: Vec<_> = edges.iter().map(|edge| (edge.from, edge.to)).collect();
                    let incidence = linear_algebra::linear_algebra::incidence_matrix::multigraph_incidence_matrix(n, &endpoints)
                        .map_err(|error| error.to_string())?;
                    let d = linear_algebra::exact_field::matrix::to_rows(&incidence.map(|value| q(*value)))
                        .map_err(|error| error.to_string())?;
                    let hv: Vec<_> = edges.iter().map(|e| e.value.clone()).collect();
                    let w: Vec<_> = edges.iter().map(|e| e.weight.clone()).collect();
                    let cert = linear::verify_l1(&d, &hv, &w, &x, &z)?;
                    if cert.status != linear::L1Status::OptimalityVerified || cert.upper != current
                    {
                        return Err("independent primal/dual verification failed".into());
                    }
                }
                return Ok(Repair {
                    potential: x,
                    dual: z,
                    cost: current,
                    pivots,
                });
            }
            Err(cut) => {
                if pivots == pivot_limit {
                    return Err("pivot limit reached without a certificate".into());
                }
                let dirs: Vec<_> = edges
                    .iter()
                    .map(|e| q(cut.contains(&e.to) as i64 - cut.contains(&e.from) as i64))
                    .collect();
                let candidates: BTreeSet<_> = residual
                    .iter()
                    .zip(&dirs)
                    .map(|(a, d)| a * d)
                    .filter(|v| v.is_positive())
                    .collect();
                let mut best: Option<(Q, Q, Vec<Q>)> = None;
                for theta in candidates {
                    let rs: Vec<_> = residual
                        .iter()
                        .zip(&dirs)
                        .map(|(a, d)| a - &theta * d)
                        .collect();
                    let value = cost(&rs);
                    if value < current && best.as_ref().map_or(true, |b| value < b.0) {
                        best = Some((value, theta, rs));
                    }
                }
                let Some((value, theta, rs)) = best else {
                    return Err("no certified descent step".into());
                };
                for v in cut {
                    x[v] += &theta;
                }
                current = value;
                residual = rs;
            }
        }
    }
    unreachable!()
}
