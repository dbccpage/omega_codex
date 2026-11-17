//! Exact integer checker for one Boundary-Quotient question.
//!
//! Given a finite directed graph and an integer weight on each edge, return either
//! a potential whose edgewise differences reproduce the weights, or a cycle whose
//! signed weight sum is nonzero. Each connected component gets its own additive
//! constant. The constant chosen here is zero at the component's first vertex.
//!
//! Weights are `i64`. Overflow is a refusal, not a wrapped potential.
//! AuthorityEffect: None.

use std::collections::VecDeque;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edge {
    pub src: usize,
    pub tgt: usize,
    pub weight: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Graph {
    pub vertex_count: usize,
    pub edges: Vec<Edge>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
    pub edge: usize,
    pub reversed: bool,
}

impl Step {
    fn reverse(self) -> Self {
        Self {
            reversed: !self.reversed,
            ..self
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Witness {
    Potential(Vec<i64>),
    Cycle { steps: Vec<Step>, circulation: i64 },
}

pub fn check(graph: &Graph) -> Result<Witness, String> {
    let n = graph.vertex_count;
    let mut potential = vec![0_i64; n];
    let mut seen = vec![false; n];
    let mut adj = vec![Vec::new(); n];
    for (index, edge) in graph.edges.iter().enumerate() {
        if edge.src >= n || edge.tgt >= n {
            return Err("edge endpoint is outside the vertex set".into());
        }
        let backward = edge
            .weight
            .checked_neg()
            .ok_or("i64 overflow while reversing an edge")?;
        let forward = Step {
            edge: index,
            reversed: false,
        };
        adj[edge.src].push((edge.tgt, edge.weight, forward));
        adj[edge.tgt].push((edge.src, backward, forward.reverse()));
    }
    for root in 0..n {
        if seen[root] {
            continue;
        }
        seen[root] = true;
        potential[root] = 0;
        let mut parent = vec![None; n];
        let mut queue = VecDeque::new();
        queue.push_back(root);
        while let Some(u) = queue.pop_front() {
            for &(v, weight, step) in &adj[u] {
                let expected = potential[u]
                    .checked_add(weight)
                    .ok_or("i64 overflow while assigning a potential")?;
                if !seen[v] {
                    seen[v] = true;
                    potential[v] = expected;
                    parent[v] = Some((u, step));
                    queue.push_back(v);
                } else if potential[v] != expected {
                    let mut steps = close_cycle(u, v, &parent)?;
                    steps.push(step.reverse());
                    let circulation = circulation_of(graph, &steps)?;
                    if circulation == 0 {
                        return Err("potential conflict closed with circulation zero".into());
                    }
                    return Ok(Witness::Cycle { steps, circulation });
                }
            }
        }
    }
    verify_potential(graph, &potential)?;
    Ok(Witness::Potential(potential))
}

pub fn verify_potential(graph: &Graph, potential: &[i64]) -> Result<(), String> {
    if potential.len() != graph.vertex_count {
        return Err("potential length does not match the vertex set".into());
    }
    for edge in &graph.edges {
        let src = *potential
            .get(edge.src)
            .ok_or("edge source is outside the vertex set")?;
        let tgt = *potential
            .get(edge.tgt)
            .ok_or("edge target is outside the vertex set")?;
        let diff = tgt
            .checked_sub(src)
            .ok_or("i64 overflow while checking a potential")?;
        if diff != edge.weight {
            return Err(format!(
                "edge {} -> {} has weight {} but potential difference {diff}",
                edge.src, edge.tgt, edge.weight
            ));
        }
    }
    Ok(())
}

pub fn circulation_of(graph: &Graph, steps: &[Step]) -> Result<i64, String> {
    let mut first = None;
    let mut last = None;
    let mut sum = 0_i64;
    for step in steps {
        let edge = graph.edges.get(step.edge).ok_or("unknown cycle edge")?;
        if edge.src >= graph.vertex_count || edge.tgt >= graph.vertex_count {
            return Err("cycle edge endpoint is outside the vertex set".into());
        }
        let (src, tgt, weight) = if step.reversed {
            (
                edge.tgt,
                edge.src,
                edge.weight
                    .checked_neg()
                    .ok_or("i64 overflow while reversing an edge")?,
            )
        } else {
            (edge.src, edge.tgt, edge.weight)
        };
        first.get_or_insert(src);
        if last.is_some_and(|vertex| vertex != src) {
            return Err("cycle edges must chain head to tail".into());
        }
        last = Some(tgt);
        sum = sum
            .checked_add(weight)
            .ok_or("i64 overflow while summing a cycle")?;
    }
    if first.is_none() || first != last {
        return Err("a cycle must be nonempty and closed".into());
    }
    Ok(sum)
}

fn close_cycle(u: usize, v: usize, parent: &[Option<(usize, Step)>]) -> Result<Vec<Step>, String> {
    let path_u = path_to_root(u, parent);
    let path_v = path_to_root(v, parent);
    let mut i = path_u.len();
    let mut j = path_v.len();
    while i > 0 && j > 0 && path_u[i - 1] == path_v[j - 1] {
        i -= 1;
        j -= 1;
    }
    if i == path_u.len() || j == path_v.len() {
        return Err("conflict vertices do not share a BFS root".into());
    }
    let upstream = path_u[..i]
        .iter()
        .map(|vertex| parent[*vertex].unwrap().1.reverse());
    let downstream = path_v[..j]
        .iter()
        .rev()
        .map(|vertex| parent[*vertex].unwrap().1);
    Ok(upstream.chain(downstream).collect())
}

fn path_to_root(start: usize, parent: &[Option<(usize, Step)>]) -> Vec<usize> {
    let mut path = vec![start];
    let mut current = start;
    while let Some((next, _)) = parent[current] {
        path.push(next);
        current = next;
    }
    path
}
