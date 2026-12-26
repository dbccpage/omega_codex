//! Exact binary incidence boundaries on finite undirected graphs.

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BoundaryError {
    EndpointOutsideCarrier { edge: usize, vertex: usize },
    UnknownSelectedEdge { edge: usize },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BoundaryCertificate {
    /// Edge indices realizing the nearest boundary.
    pub selected_edges: Vec<usize>,
    /// One residual vertex, the least-indexed vertex, in each odd component.
    pub odd_roots: Vec<usize>,
}

fn check_endpoints(vertex_count: usize, edges: &[(usize, usize)]) -> Result<(), BoundaryError> {
    for (edge, &(left, right)) in edges.iter().enumerate() {
        for vertex in [left, right] {
            if vertex >= vertex_count {
                return Err(BoundaryError::EndpointOutsideCarrier { edge, vertex });
            }
        }
    }
    Ok(())
}

/// Evaluate an edge chain over the field with two elements.
/// Repeated selections cancel in pairs, as do the two endpoints of a loop.
pub fn boundary(
    vertex_count: usize,
    edges: &[(usize, usize)],
    selected: &[usize],
) -> Result<Vec<bool>, BoundaryError> {
    check_endpoints(vertex_count, edges)?;
    let mut result = vec![false; vertex_count];
    for &edge in selected {
        let &(left, right) = edges
            .get(edge)
            .ok_or(BoundaryError::UnknownSelectedEdge { edge })?;
        result[left] ^= true;
        result[right] ^= true;
    }
    Ok(result)
}

/// Find a nearest binary boundary by Hamming distance. The distance equals
/// the number of residual vertices. Target entries define the vertex carrier.
pub fn nearest_boundary(
    edges: &[(usize, usize)],
    target: &[bool],
) -> Result<BoundaryCertificate, BoundaryError> {
    let vertex_count = target.len();
    check_endpoints(vertex_count, edges)?;
    let mut neighbors = vec![Vec::new(); vertex_count];
    for (edge, &(left, right)) in edges.iter().enumerate() {
        neighbors[left].push((right, edge));
        neighbors[right].push((left, edge));
    }

    let mut discovered = vec![false; vertex_count];
    let mut parent = vec![None; vertex_count];
    let mut order = Vec::with_capacity(vertex_count);
    for root in 0..vertex_count {
        if discovered[root] {
            continue;
        }
        let mut next = order.len();
        discovered[root] = true;
        order.push(root);
        while next < order.len() {
            let v = order[next];
            next += 1;
            for &(neighbor, edge) in &neighbors[v] {
                if !discovered[neighbor] {
                    discovered[neighbor] = true;
                    parent[neighbor] = Some((v, edge));
                    order.push(neighbor);
                }
            }
        }
    }

    let mut parity = target.to_vec();
    let mut selected_edges = Vec::new();
    let mut odd_roots = Vec::new();
    // A child's incoming edge is needed exactly when its subtree is odd.
    for v in order.into_iter().rev() {
        if parity[v] {
            if let Some((ancestor, edge)) = parent[v] {
                parity[ancestor] ^= true;
                selected_edges.push(edge);
            } else {
                odd_roots.push(v);
            }
        }
    }
    odd_roots.reverse();
    Ok(BoundaryCertificate {
        selected_edges,
        odd_roots,
    })
}
