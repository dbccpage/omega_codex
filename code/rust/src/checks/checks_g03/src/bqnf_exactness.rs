//! Finite exactness checker for integer 1-cochains on a directed multigraph
//! (DER-10050). Ported from simplex-normal-forms code/rust/src/lib.rs at
//! eae17dd09e441288aaea7ace9d5f1c1859abb0ee (sha256
//! eb040fbeb40ebbb1f8caaf7ae1965dadaacc1cd9f3a80acf1d612d3594fe0f16).
//!
//! `check` returns either a vertex potential whose differences equal every
//! arrow weight, or a closed walk whose signed weight sum (the circulation) is
//! nonzero. All arithmetic is checked: overflow is a refusal, not a wrapped
//! value. Faces are not read. The Lean side of the obstruction is
//! `nonzero_circulation_rules_out_potential` in SnfRetirement.BqnfSlice.

use std::collections::VecDeque;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
    pub arrow: usize,
    pub reversed: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arrow {
    pub src: usize,
    pub tgt: usize,
    pub weight: i64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Graph {
    pub vertex_count: usize,
    pub arrows: Vec<Arrow>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Witness {
    Potential(Vec<i64>),
    Cycle { steps: Vec<Step>, circulation: i64 },
}

pub fn graph(n: usize, arrows: &[(usize, usize, i64)]) -> Graph {
    Graph {
        vertex_count: n,
        arrows: arrows.iter().map(|&(src, tgt, weight)| Arrow { src, tgt, weight }).collect(),
    }
}

pub fn check(graph: &Graph) -> Result<Witness, String> {
    let n = graph.vertex_count;
    let mut potential = vec![0_i64; n];
    let mut seen = vec![false; n];
    let mut adj: Vec<Vec<(usize, i64, Step)>> = vec![Vec::new(); n];
    for (index, arrow) in graph.arrows.iter().enumerate() {
        if arrow.src >= n || arrow.tgt >= n {
            return Err("arrow endpoint is outside the vertex set".into());
        }
        let backward = arrow.weight.checked_neg().ok_or("i64 overflow while reversing an arrow")?;
        let forward = Step { arrow: index, reversed: false };
        adj[arrow.src].push((arrow.tgt, arrow.weight, forward));
        adj[arrow.tgt].push((arrow.src, backward, Step { arrow: index, reversed: true }));
    }
    for root in 0..n {
        if seen[root] {
            continue;
        }
        seen[root] = true;
        potential[root] = 0;
        let mut parent: Vec<Option<(usize, Step)>> = vec![None; n];
        let mut queue = VecDeque::new();
        queue.push_back(root);
        while let Some(u) = queue.pop_front() {
            for &(v, weight, step) in &adj[u] {
                let expected = potential[u].checked_add(weight).ok_or("i64 overflow while assigning a potential")?;
                if !seen[v] {
                    seen[v] = true;
                    potential[v] = expected;
                    parent[v] = Some((u, step));
                    queue.push_back(v);
                } else if potential[v] != expected {
                    let mut steps = close_cycle(u, v, &parent)?;
                    steps.push(Step { arrow: step.arrow, reversed: !step.reversed });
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
    for arrow in &graph.arrows {
        let src = *potential.get(arrow.src).ok_or("arrow source is outside the vertex set")?;
        let tgt = *potential.get(arrow.tgt).ok_or("arrow target is outside the vertex set")?;
        let diff = tgt.checked_sub(src).ok_or("i64 overflow while checking a potential")?;
        if diff != arrow.weight {
            return Err("potential difference does not match the arrow weight".into());
        }
    }
    Ok(())
}

pub fn circulation_of(graph: &Graph, steps: &[Step]) -> Result<i64, String> {
    let mut first: Option<usize> = None;
    let mut last: Option<usize> = None;
    let mut sum = 0_i64;
    for step in steps {
        let arrow = graph.arrows.get(step.arrow).ok_or("unknown cycle arrow")?;
        if arrow.src >= graph.vertex_count || arrow.tgt >= graph.vertex_count {
            return Err("cycle arrow endpoint is outside the vertex set".into());
        }
        let (src, tgt, weight) = if step.reversed {
            let weight = arrow.weight.checked_neg().ok_or("i64 overflow while reversing an arrow")?;
            (arrow.tgt, arrow.src, weight)
        } else {
            (arrow.src, arrow.tgt, arrow.weight)
        };
        if first.is_none() {
            first = Some(src);
        }
        if let Some(previous) = last {
            if previous != src {
                return Err("cycle arrows must chain head to tail".into());
            }
        }
        last = Some(tgt);
        sum = sum.checked_add(weight).ok_or("i64 overflow while summing a cycle")?;
    }
    if first.is_none() || first != last {
        return Err("a cycle must be nonempty and closed".into());
    }
    Ok(sum)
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
        return Err("conflict vertices do not share a root".into());
    }
    let mut steps = Vec::new();
    for vertex in &path_u[..i] {
        let step = parent[*vertex].ok_or("missing parent step")?.1;
        steps.push(Step { arrow: step.arrow, reversed: !step.reversed });
    }
    let mut down = Vec::new();
    for vertex in &path_v[..j] {
        down.push(parent[*vertex].ok_or("missing parent step")?.1);
    }
    down.reverse();
    steps.extend(down);
    Ok(steps)
}
