//! A deterministic search for vertex values and a dual that certifies them.
//! Exact integers only. It proposes; [`super::game::check_dual`] decides.
//!
//! Recovered from `atlas/ANA-090-LGGR/code/rust/lggr/graph_repair.rs`. Changes:
//! integers over one denominator replace rationals, the weighted median replaces
//! trying every breakpoint (it picks the same one), claims are read a few bits at
//! a time, and running out of steps returns the values reached, not an error.
//!
//! Why it stops: with weights over `dw` and claims over `dc`, the defect against
//! the claims being read, times `dw * dc`, is a nonnegative integer, and every
//! step lowers it. There are finitely many rounds. This bound is far
//! too large to use, so callers give a step limit. Reaching the limit says nothing
//! about the problem: `Graph.certificate_exists` (Lean) proves that every problem
//! has a certificate. That theorem does not supply this algorithm, and the
//! argument above is not mechanized.

use super::exact::Rat;
use super::problem::Problem;
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{Signed, Zero};
use std::collections::VecDeque;

/// The default and the most a caller may ask for. The largest count seen in
/// adversarial runs is recorded in `README.md`; no bound is proved.
pub const MAX_SEARCH_STEPS: usize = 100_000;
/// Reading all bits at once is correct too, but a hill climb found problems with
/// seven-digit claims that then took over 100,000 steps.
const DIGIT: u64 = 4;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Search {
    pub section: Vec<Rat>,
    /// Present when the search finished. Absent means only that it ran out of steps.
    pub dual: Option<Vec<Rat>>,
    pub steps: usize,
}

struct Arc {
    to: usize,
    reverse: usize,
    capacity: BigInt,
}

fn arc(graph: &mut [Vec<Arc>], u: usize, v: usize, forward: BigInt, backward: BigInt) -> (usize, usize) {
    let (a, b) = (graph[u].len(), graph[v].len());
    graph[u].push(Arc { to: v, reverse: b, capacity: forward });
    graph[v].push(Arc { to: u, reverse: a, capacity: backward });
    (u, a)
}

/// An edge with a nonzero residual must carry its full signed weight. Try to
/// balance those amounts through the edges with zero residual (Edmonds-Karp).
/// `Err` is the set of vertices still reachable: moving it lowers the defect.
fn balance(p: &Problem, residual: &[BigInt]) -> Result<Vec<BigInt>, Vec<bool>> {
    let n = p.vertices().len();
    let weights = &p.weights_scaled.0;
    let mut dual: Vec<BigInt> = weights.iter().zip(residual).map(|(w, r)| w * r.signum()).collect();
    let mut excess = vec![BigInt::zero(); n];
    for (&(u, v), y) in p.ends().iter().zip(&dual) {
        excess[u] -= y;
        excess[v] += y;
    }
    let (source, sink) = (n, n + 1);
    let mut graph: Vec<Vec<Arc>> = (0..n + 2).map(|_| Vec::new()).collect();
    let mut missing = BigInt::zero();
    for (v, s) in excess.iter().enumerate() {
        if s.is_positive() {
            arc(&mut graph, source, v, s.clone(), BigInt::zero());
            missing += s;
        } else if s.is_negative() {
            arc(&mut graph, v, sink, -s, BigInt::zero());
        }
    }
    let free: Vec<_> = (0..residual.len())
        .filter(|&i| residual[i].is_zero())
        .map(|i| (i, arc(&mut graph, p.ends()[i].0, p.ends()[i].1, weights[i].clone(), weights[i].clone())))
        .collect();
    while !missing.is_zero() {
        let mut parent: Vec<Option<(usize, usize)>> = vec![None; n + 2];
        let mut seen = vec![false; n + 2];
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
            seen.truncate(n);
            return Err(seen);
        }
        let mut route = Vec::new();
        let mut v = sink;
        while let Some((u, i)) = parent[v] {
            route.push((u, i));
            v = u;
        }
        let amount =
            route.iter().map(|&(u, i)| &graph[u][i].capacity).min().expect("the sink is not the source").clone();
        for (u, i) in route {
            graph[u][i].capacity -= &amount;
            let (to, reverse) = (graph[u][i].to, graph[u][i].reverse);
            graph[to][reverse].capacity += &amount;
        }
        missing -= amount;
    }
    for (i, (u, a)) in free {
        dual[i] = &weights[i] - &graph[u][a].capacity;
    }
    Ok(dual)
}

/// How far to raise the vertices in `raised`: the least weighted median of the
/// residuals along that direction, which minimises the defect on the line.
fn distance(p: &Problem, residual: &[BigInt], raised: &[bool]) -> BigInt {
    let mut slope = BigInt::zero();
    let mut ahead = Vec::new();
    for ((&(u, v), r), w) in p.ends().iter().zip(residual).zip(&p.weights_scaled.0) {
        if raised[u] == raised[v] {
            continue;
        }
        let gap = if raised[v] { r.clone() } else { -r };
        if gap.is_positive() {
            slope -= w;
            ahead.push((gap, w));
        } else {
            slope += w;
        }
    }
    ahead.sort();
    for (gap, w) in ahead {
        slope += w * 2;
        if !slope.is_negative() {
            return gap;
        }
    }
    unreachable!("an unbalanced set has more weight ahead than behind")
}

/// Search from all-zero vertex values, taking at most `max_steps` steps. The
/// claims are read `DIGIT` more bits at a time, each round starting from the
/// values of the last. Only the last round, on the exact claims, gives a dual.
pub fn search(p: &Problem, max_steps: usize) -> Search {
    let (claims, dc) = &p.claims_scaled;
    let dw = &p.weights_scaled.1;
    let over = |values: &[BigInt], d: &BigInt| -> Vec<Rat> {
        values.iter().map(|n| Rat(BigRational::new(n.clone(), d.clone()))).collect()
    };
    let mut section = vec![BigInt::zero(); p.vertices().len()];
    let mut steps = 0;
    let mut hidden = claims.iter().map(BigInt::bits).max().unwrap_or(0).next_multiple_of(DIGIT);
    loop {
        let rounded = claims.iter().map(|c| BigInt::from_biguint(c.sign(), (c.magnitude() >> hidden) << hidden));
        let mut residual: Vec<_> = rounded.zip(p.ends()).map(|(c, &(u, v))| c - (&section[v] - &section[u])).collect();
        let dual = loop {
            let raised = match balance(p, &residual) {
                Ok(dual) => break dual,
                Err(_) if steps == max_steps => return Search { section: over(&section, dc), dual: None, steps },
                Err(raised) => raised,
            };
            steps += 1;
            let by = distance(p, &residual, &raised);
            for (x, _) in section.iter_mut().zip(&raised).filter(|(_, up)| **up) {
                *x += &by;
            }
            for (r, &(u, v)) in residual.iter_mut().zip(p.ends()) {
                match (raised[u], raised[v]) {
                    (false, true) => *r -= &by,
                    (true, false) => *r += &by,
                    _ => {}
                }
            }
        };
        if hidden == 0 {
            return Search { section: over(&section, dc), dual: Some(over(&dual, dw)), steps };
        }
        hidden -= DIGIT;
    }
}
