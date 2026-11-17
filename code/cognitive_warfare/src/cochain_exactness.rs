//! Exact rational simplicial coboundaries and edge-potential certificates.
use num_rational::BigRational;
use std::collections::{HashSet, VecDeque};

/// Evaluate the alternating face sum. An absent face value makes the result
/// unavailable. The caller supplies the simplex's orientation.
pub fn coboundary(
    simplex: &[usize],
    mut value: impl FnMut(&[usize]) -> Option<BigRational>,
) -> Option<BigRational> {
    try_coboundary(simplex, |face| value(face).ok_or(())).ok()
}

fn try_coboundary<E>(
    simplex: &[usize],
    mut value: impl FnMut(&[usize]) -> Result<BigRational, E>,
) -> Result<BigRational, E> {
    let mut total = BigRational::default();
    let mut face = Vec::with_capacity(simplex.len().saturating_sub(1));
    for i in 0..simplex.len() {
        face.clear();
        face.extend_from_slice(&simplex[..i]);
        face.extend_from_slice(&simplex[i + 1..]);
        let term = value(&face)?;
        if i % 2 == 0 {
            total += term;
        } else {
            total -= term;
        }
    }
    Ok(total)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeliveryDefect {
    pub live: BigRational,
    pub delivered: BigRational,
}

impl DeliveryDefect {
    pub fn change(&self) -> BigRational {
        &self.delivered - &self.live
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DeliveryError {
    FutureTimestamp {
        delivered_time: usize,
        live_time: usize,
    },
    MissingTimestamp,
    MissingValue {
        time: usize,
    },
}

/// Compare the live and delivered face sums on the same oriented simplex.
/// Both timestamp and value functions receive faces in inherited vertex order.
pub fn delivery_defect(
    simplex: &[usize],
    live_time: usize,
    delivered_time: impl Fn(&[usize]) -> Option<usize>,
    value: impl Fn(usize, &[usize]) -> Option<BigRational>,
) -> Result<DeliveryDefect, DeliveryError> {
    let at = |time, face: &[usize]| value(time, face).ok_or(DeliveryError::MissingValue { time });
    let live = try_coboundary(simplex, |face| at(live_time, face))?;
    let delivered = try_coboundary(simplex, |face| {
        let time = delivered_time(face).ok_or(DeliveryError::MissingTimestamp)?;
        if time > live_time {
            return Err(DeliveryError::FutureTimestamp {
                delivered_time: time,
                live_time,
            });
        }
        at(time, face)
    })?;
    Ok(DeliveryDefect { live, delivered })
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RewiredCell {
    /// Previous sum for a retained oriented simplex. Added simplices have no previous sum.
    pub previous: Option<BigRational>,
    pub current: BigRational,
}

impl RewiredCell {
    pub fn change(&self) -> Option<BigRational> {
        self.previous
            .as_ref()
            .map(|previous| &self.current - previous)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RewiringError {
    MissingPreviousFace { cell: usize },
    MissingCurrentFace { cell: usize },
}

/// Audit closing simplices after rewiring, in their supplied order.
/// A simplex is retained when its ordered vertex list also occurs in `before`.
/// The previous cochain is queried only on the faces of retained simplices.
pub fn rewiring_defects(
    before: &[&[usize]],
    after: &[&[usize]],
    mut previous: impl FnMut(&[usize]) -> Option<BigRational>,
    mut current: impl FnMut(&[usize]) -> Option<BigRational>,
) -> Result<Vec<RewiredCell>, RewiringError> {
    let retained: HashSet<_> = before.iter().copied().collect();
    after
        .iter()
        .enumerate()
        .map(|(cell, simplex)| {
            let previous = if retained.contains(simplex) {
                Some(
                    coboundary(simplex, &mut previous)
                        .ok_or(RewiringError::MissingPreviousFace { cell })?,
                )
            } else {
                None
            };
            let current = coboundary(simplex, &mut current)
                .ok_or(RewiringError::MissingCurrentFace { cell })?;
            Ok(RewiredCell { previous, current })
        })
        .collect()
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Edge {
    pub from: usize,
    pub to: usize,
    pub value: BigRational,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Traversal {
    pub edge: usize,
    pub reversed: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EdgeExactness {
    Potential(Vec<BigRational>),
    NonzeroCycle { start: usize, walk: Vec<Traversal> },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct InvalidEdge;

fn validate(vertex_count: usize, edges: &[Edge]) -> Result<(), InvalidEdge> {
    if edges
        .iter()
        .any(|e| e.from >= vertex_count || e.to >= vertex_count)
    {
        return Err(InvalidEdge);
    }
    Ok(())
}

impl Traversal {
    fn endpoints(self, edge: &Edge) -> (usize, usize) {
        if self.reversed {
            (edge.to, edge.from)
        } else {
            (edge.from, edge.to)
        }
    }

    fn reverse(self) -> Self {
        Self {
            reversed: !self.reversed,
            ..self
        }
    }

    fn add_value(self, total: &mut BigRational, edge: &Edge) {
        if self.reversed {
            *total -= &edge.value;
        } else {
            *total += &edge.value;
        }
    }
}

/// Construct a potential on each component or give an oriented closed walk
/// whose signed value is nonzero. Each input edge is traversable in both
/// directions, with its sign negated on reversal.
pub fn solve(vertex_count: usize, edges: &[Edge]) -> Result<EdgeExactness, InvalidEdge> {
    validate(vertex_count, edges)?;
    let mut outgoing = vec![Vec::new(); vertex_count];
    for (index, edge) in edges.iter().enumerate() {
        outgoing[edge.from].push(Traversal {
            edge: index,
            reversed: false,
        });
        outgoing[edge.to].push(Traversal {
            edge: index,
            reversed: true,
        });
    }
    let mut potential = vec![None; vertex_count];
    let mut parent = vec![None; vertex_count];
    let mut queue = VecDeque::new();
    for root in 0..vertex_count {
        if potential[root].is_some() {
            continue;
        }
        potential[root] = Some(BigRational::default());
        queue.push_back(root);
        while let Some(vertex) = queue.pop_front() {
            let source = potential[vertex].as_ref().unwrap().clone();
            for &step in &outgoing[vertex] {
                let edge = &edges[step.edge];
                let (_, target) = step.endpoints(edge);
                let mut expected = source.clone();
                step.add_value(&mut expected, edge);
                if let Some(known) = &potential[target] {
                    if *known != expected {
                        let mut walk = path_to_root(vertex, &parent);
                        walk.reverse();
                        walk.push(step);
                        walk.extend(
                            path_to_root(target, &parent)
                                .into_iter()
                                .map(Traversal::reverse),
                        );
                        return Ok(EdgeExactness::NonzeroCycle { start: root, walk });
                    }
                } else {
                    potential[target] = Some(expected);
                    parent[target] = Some((vertex, step));
                    queue.push_back(target);
                }
            }
        }
    }
    Ok(EdgeExactness::Potential(
        potential.into_iter().map(Option::unwrap).collect(),
    ))
}

fn path_to_root(mut vertex: usize, parents: &[Option<(usize, Traversal)>]) -> Vec<Traversal> {
    let mut path = Vec::new();
    while let Some((parent, step)) = parents[vertex] {
        path.push(step);
        vertex = parent;
    }
    path
}

/// Replay the supplied certificate against the input edges.
pub fn verify(
    vertex_count: usize,
    edges: &[Edge],
    certificate: &EdgeExactness,
) -> Result<bool, InvalidEdge> {
    validate(vertex_count, edges)?;
    match certificate {
        EdgeExactness::Potential(values) => Ok(values.len() == vertex_count
            && edges
                .iter()
                .all(|edge| &values[edge.to] - &values[edge.from] == edge.value)),
        EdgeExactness::NonzeroCycle { start, walk } => {
            if *start >= vertex_count {
                return Ok(false);
            }
            let mut vertex = *start;
            let mut sum = BigRational::default();
            for &step in walk {
                let Some(edge) = edges.get(step.edge) else {
                    return Ok(false);
                };
                let (from, to) = step.endpoints(edge);
                if from != vertex {
                    return Ok(false);
                }
                vertex = to;
                step.add_value(&mut sum, edge);
            }
            Ok(vertex == *start && sum != BigRational::default())
        }
    }
}
