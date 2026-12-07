//! Construct running-intersection bags by variable elimination.

use super::{validate_scope, BagDecomposition, GluingContext, ProbabilisticGluingError};
use std::collections::{BTreeSet, HashMap};

#[derive(Debug, Eq, PartialEq)]
pub enum EliminationError {
    InvalidScope(ProbabilisticGluingError),
    UnknownOrderMeasurement {
        position: usize,
        measurement: usize,
    },
    DuplicateOrderMeasurement {
        position: usize,
        measurement: usize,
    },
    MissingOrderMeasurement {
        context: usize,
        measurement: usize,
    },
    BagSizeLimit {
        measurement: usize,
        size: usize,
        limit: usize,
    },
    NoFillFreeOrder {
        remaining: Vec<usize>,
    },
    NoOrderWithinBagSize {
        limit: usize,
    },
}

fn add_clique(adjacency: &mut [BTreeSet<usize>], vertices: &[usize]) {
    for (i, &a) in vertices.iter().enumerate() {
        for &b in &vertices[i + 1..] {
            adjacency[a].insert(b);
            adjacency[b].insert(a);
        }
    }
}

#[derive(Debug)]
pub struct EliminationBags {
    scopes: Vec<Vec<usize>>,
    parents: Vec<Option<usize>>,
    assigned_bags: Vec<usize>,
}

impl EliminationBags {
    pub fn as_decomposition(&self) -> BagDecomposition<'_> {
        BagDecomposition {
            scopes: self.scopes.iter().map(Vec::as_slice).collect(),
            parents: &self.parents,
            assigned_bags: self.assigned_bags.clone(),
        }
    }

    pub fn max_bag_size(&self) -> usize {
        self.scopes.iter().map(Vec::len).max().unwrap_or(0)
    }
}

/// Build a decomposition from a supplied order of distinct valid measurements.
///
/// The order must include every measurement in an observed scope. Additional
/// measurements in the order are allowed. The size limit counts variables,
/// including the eliminated variable, in any bag.
pub fn elimination_bags(
    measurements: usize,
    contexts: &[GluingContext],
    order: &[usize],
    max_bag_size: usize,
) -> Result<EliminationBags, EliminationError> {
    let mut rank = HashMap::with_capacity(order.len());
    for (position, &measurement) in order.iter().enumerate() {
        if measurement >= measurements {
            return Err(EliminationError::UnknownOrderMeasurement {
                position,
                measurement,
            });
        }
        if rank.insert(measurement, position).is_some() {
            return Err(EliminationError::DuplicateOrderMeasurement {
                position,
                measurement,
            });
        }
    }

    let mut adjacency = vec![BTreeSet::new(); order.len()];
    let mut assigned_bags = Vec::with_capacity(contexts.len());
    for (context, local) in contexts.iter().enumerate() {
        validate_scope(measurements, &local.measurements, context)
            .map_err(EliminationError::InvalidScope)?;
        let vertices = local
            .measurements
            .iter()
            .map(|&measurement| {
                rank.get(&measurement)
                    .copied()
                    .ok_or(EliminationError::MissingOrderMeasurement {
                        context,
                        measurement,
                    })
            })
            .collect::<Result<Vec<_>, _>>()?;
        if let Some(&host) = vertices.iter().min() {
            if vertices.len() > max_bag_size {
                return Err(EliminationError::BagSizeLimit {
                    measurement: order[host],
                    size: vertices.len(),
                    limit: max_bag_size,
                });
            }
            assigned_bags.push(order.len() - 1 - host);
        } else {
            assigned_bags.push(0);
        }
        add_clique(&mut adjacency, &vertices);
    }

    let mut scopes = Vec::with_capacity(order.len());
    let mut parents = Vec::with_capacity(order.len());
    for (vertex, &measurement) in order.iter().enumerate() {
        let later = std::mem::take(&mut adjacency[vertex]);
        let size = later.len() + 1;
        if size > max_bag_size {
            return Err(EliminationError::BagSizeLimit {
                measurement,
                size,
                limit: max_bag_size,
            });
        }
        // Reverse elimination puts the least later neighbor before this bag.
        parents.push(later.first().map(|&parent| order.len() - 1 - parent));
        let later: Vec<_> = later.into_iter().collect();
        scopes.push(
            std::iter::once(measurement)
                .chain(later.iter().map(|&v| order[v]))
                .collect(),
        );
        for (i, &a) in later.iter().enumerate() {
            adjacency[a].remove(&vertex);
            for &b in &later[i + 1..] {
                adjacency[a].insert(b);
                adjacency[b].insert(a);
            }
        }
    }
    scopes.reverse();
    parents.reverse();
    if scopes.is_empty() && !contexts.is_empty() {
        scopes.push(Vec::new());
        parents.push(None);
    }
    Ok(EliminationBags {
        scopes,
        parents,
        assigned_bags,
    })
}

fn observed_measurements(
    measurements: usize,
    contexts: &[GluingContext],
) -> Result<Vec<usize>, EliminationError> {
    let mut vertices = BTreeSet::new();
    for (context, local) in contexts.iter().enumerate() {
        validate_scope(measurements, &local.measurements, context)
            .map_err(EliminationError::InvalidScope)?;
        vertices.extend(local.measurements.iter().copied());
    }
    Ok(vertices.into_iter().collect())
}

/// Find a perfect elimination order of the observed graph, when one exists.
/// Each chosen vertex has a clique of remaining neighbors. A failed search
/// returns the induced graph's remaining measurement identifiers.
pub fn fill_free_bags(
    measurements: usize,
    contexts: &[GluingContext],
    max_bag_size: usize,
) -> Result<EliminationBags, EliminationError> {
    let vertices = observed_measurements(measurements, contexts)?;
    let rank: HashMap<_, _> = vertices.iter().enumerate().map(|(i, &m)| (m, i)).collect();
    let mut adjacency = vec![BTreeSet::new(); vertices.len()];
    for local in contexts {
        let scope: Vec<_> = local.measurements.iter().map(|m| rank[m]).collect();
        add_clique(&mut adjacency, &scope);
    }
    let mut remaining: BTreeSet<_> = (0..vertices.len()).collect();
    let mut order = Vec::with_capacity(vertices.len());
    while !remaining.is_empty() {
        let next = remaining.iter().copied().find(|&v| {
            let neighbors = &adjacency[v];
            neighbors.iter().enumerate().all(|(i, &a)| {
                neighbors
                    .iter()
                    .skip(i + 1)
                    .all(|b| adjacency[a].contains(b))
            })
        });
        let Some(next) = next else {
            return Err(EliminationError::NoFillFreeOrder {
                remaining: remaining.into_iter().map(|i| vertices[i]).collect(),
            });
        };
        remaining.remove(&next);
        for a in std::mem::take(&mut adjacency[next]) {
            adjacency[a].remove(&next);
        }
        order.push(vertices[next]);
    }
    elimination_bags(measurements, contexts, &order, max_bag_size)
}

/// Find bags within the cap by searching all orders of the observed measurements.
/// Intended for small graphs: the worst case examines a factorial number of orders.
/// The returned order can be replayed with `elimination_bags`.
pub fn search_elimination_bags(
    measurements: usize,
    contexts: &[GluingContext],
    max_bag_size: usize,
) -> Result<(Vec<usize>, EliminationBags), EliminationError> {
    let mut order = observed_measurements(measurements, contexts)?;
    loop {
        match elimination_bags(measurements, contexts, &order, max_bag_size) {
            Ok(bags) => return Ok((order, bags)),
            Err(EliminationError::BagSizeLimit { .. }) => {}
            Err(error) => return Err(error),
        }
        if !next_order(&mut order) {
            return Err(EliminationError::NoOrderWithinBagSize {
                limit: max_bag_size,
            });
        }
    }
}

fn next_order(order: &mut [usize]) -> bool {
    let Some(pivot) = order.windows(2).rposition(|pair| pair[0] < pair[1]) else {
        return false;
    };
    // The descending suffix starts above the pivot. Its rightmost larger
    // value gives the smallest increase, then reversal minimizes the tail.
    let suffix = &order[pivot + 1..];
    let successor = pivot + suffix.partition_point(|&value| value > order[pivot]);
    order.swap(pivot, successor);
    order[pivot + 1..].reverse();
    true
}
