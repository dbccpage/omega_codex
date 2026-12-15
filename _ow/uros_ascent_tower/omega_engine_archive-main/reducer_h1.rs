use serde::{Deserialize, Serialize};
use std::collections::{HashSet, VecDeque};

use crate::obstruction_engine::algebra::linear::norm::StableNormBasis;
use crate::obstruction_engine::types::gf2::CochainVector;

#[derive(Clone, Debug, Serialize, Deserialize)]
pub(crate) struct CoboundarySpace {
    pub dimension: usize,
    pub basis: Vec<CochainVector>,
}

impl CoboundarySpace {
    /// Constructs im(d⁰) over GF(2) from vertex coboundaries.
    ///
    /// Orientation is ignored because −1 ≡ +1 (mod 2):
    /// the coboundary of a vertex is the sum of all incident edges over Z₂.
    fn from_graph(n_vertices: usize, edges: &[(usize, usize)]) -> Self {
        let raw_basis: Vec<CochainVector> = (0..n_vertices)
            .map(|vertex| {
                let incident = edges
                    .iter()
                    .enumerate()
                    .filter_map(|(edge_idx, &(u, v))| {
                        ((u == vertex) || (v == vertex)).then_some(edge_idx)
                    })
                    .collect();
                CochainVector::from_edges(edges.len(), incident)
            })
            .collect();

        let basis = independent_basis(raw_basis);
        let dimension = basis.len();
        Self { dimension, basis }
    }

    fn is_coboundary(&self, cochain: &CochainVector) -> bool {
        reduce_by_basis(cochain, &self.basis).weight() == 0
    }
}

/// Z₂ topology diagnostic result.
///
/// Pure parity annotation — NOT to be used for Φ₁, Ξ, or solver acceptance.
/// Valid uses: loop detection, parity obstruction, categorical markers.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Z2TopologyDiagnostic {
    pub beta1: usize,
    pub class_bits: Vec<u8>,
    pub is_trivial: bool,
}

/// Basis for H¹(G; Z₂) = ker(d¹) / im(d⁰) over GF(2).
///
/// This is the **discrete parity** first cohomology, NOT the canonical
/// real-valued L¹ Hodge residual h₁ used in Φ₁ and Ξ.
///
/// # Allowed uses
/// - Loop detection
/// - Parity obstruction classification
/// - Categorical markers
/// - Topology diagnostics
///
/// # Forbidden uses
/// - Φ₁ computation
/// - Canonical h₁ residual
/// - Ξ density coupling
/// - Solver acceptance gates
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct H1Z2Basis {
    /// Dimension β₁ = dim H¹(G; Z₂) = |E| − |V| + components.
    pub dimension: usize,
    /// Representative cocycles for each generator.
    pub generators: Vec<CochainVector>,
    /// The coboundary space im(d⁰) (for coset operations).
    pub(crate) coboundary_space: CoboundarySpace,
}

impl H1Z2Basis {
    /// Compute H¹(G; Z₂) basis from a graph.
    pub fn from_graph(n_vertices: usize, edges: &[(usize, usize)]) -> Self {
        let n_edges = edges.len();
        let coboundary_space = CoboundarySpace::from_graph(n_vertices, edges);

        let beta_1 = n_edges.saturating_sub(coboundary_space.dimension);
        let generators = find_fundamental_cycles(n_vertices, edges)
            .into_iter()
            .take(beta_1)
            .collect();

        Self {
            dimension: beta_1,
            generators,
            coboundary_space,
        }
    }

    /// Returns true if the cochain is a Z₂-coboundary (trivial class in H¹).
    pub fn is_z2_coboundary(&self, cochain: &CochainVector) -> bool {
        self.coboundary_space.is_coboundary(cochain)
    }

    /// Compute the Z₂ cohomology class coordinates.
    ///
    /// Returns `Err` if dimension > 63 (bit-mask overflow).
    pub fn z2_cohomology_class(&self, cochain: &CochainVector) -> Result<Vec<u8>, &'static str> {
        if self.dimension == 0 {
            return Ok(vec![]);
        }

        if self.dimension > 63 {
            return Err("H¹(G; Z₂) dimension exceeds 63 — bit-mask overflow");
        }

        let max_mask = 1u64 << self.dimension;

        Ok((0..max_mask)
            .find_map(|mask| {
                let test = self
                    .generators
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask & (1 << i) != 0)
                    .fold(cochain.clone(), |acc, (_, generator)| acc.add(generator));

                if self.coboundary_space.is_coboundary(&test) {
                    Some(
                        (0..self.dimension)
                            .map(|i| ((mask >> i) & 1) as u8)
                            .collect(),
                    )
                } else {
                    None
                }
            })
            .unwrap_or_else(|| vec![0u8; self.dimension]))
    }

    /// Produce a Z₂ topology diagnostic for a given cochain.
    pub fn diagnose(&self, cochain: &CochainVector) -> Z2TopologyDiagnostic {
        let class_bits = self.z2_cohomology_class(cochain).unwrap_or_default();
        let is_trivial = self.is_z2_coboundary(cochain);
        Z2TopologyDiagnostic {
            beta1: self.dimension,
            class_bits,
            is_trivial,
        }
    }

    pub fn coset_elements(&self, representative: &CochainVector) -> Vec<CochainVector> {
        let basis = &self.coboundary_space.basis;
        if basis.len() > 20 {
            return vec![representative.clone()];
        }

        let max_mask = 1u64 << basis.len().min(63);

        (0..max_mask)
            .map(|mask| {
                basis
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask & (1 << i) != 0)
                    .fold(representative.clone(), |acc, (_, basis_vec)| {
                        acc.add(basis_vec)
                    })
            })
            .collect()
    }

    // --- Backward-compatibility shims (deprecated) ---

    #[deprecated(note = "Use is_z2_coboundary instead")]
    pub fn is_trivial_class(&self, cochain: &CochainVector) -> bool {
        self.is_z2_coboundary(cochain)
    }

    #[deprecated(note = "Use z2_cohomology_class instead")]
    pub fn cohomology_class(&self, cochain: &CochainVector) -> Vec<u8> {
        self.z2_cohomology_class(cochain).unwrap_or_default()
    }
}

impl StableNormBasis for H1Z2Basis {
    fn coboundary_dimension(&self) -> usize {
        self.coboundary_space.dimension
    }

    fn coboundary_basis(&self) -> &[CochainVector] {
        &self.coboundary_space.basis
    }

    fn coset_elements(&self, representative: &CochainVector) -> Vec<CochainVector> {
        H1Z2Basis::coset_elements(self, representative)
    }
}

fn independent_basis(vectors: Vec<CochainVector>) -> Vec<CochainVector> {
    let mut basis = Vec::new();
    for vector in vectors {
        let reduced = reduce_by_basis(&vector, &basis);
        if reduced.weight() > 0 {
            basis.push(reduced);
        }
    }
    basis
}

fn reduce_by_basis(vector: &CochainVector, basis: &[CochainVector]) -> CochainVector {
    let mut current = vector.clone();
    let mut ordered = basis.to_vec();
    ordered.sort_by_key(|row| row.support.cols.first().copied().unwrap_or(usize::MAX));
    for basis_vec in ordered {
        if let Some(pivot) = basis_vec.support.cols.first().copied() {
            if current.support.cols.binary_search(&pivot).is_ok() {
                current = current.add(&basis_vec);
            }
        }
    }
    current
}

fn find_fundamental_cycles(n_vertices: usize, edges: &[(usize, usize)]) -> Vec<CochainVector> {
    let mut adjacency = vec![Vec::new(); n_vertices];
    for (edge_idx, &(u, v)) in edges.iter().enumerate() {
        adjacency[u].push((v, edge_idx));
        if u != v {
            adjacency[v].push((u, edge_idx));
        }
    }

    let mut visited = vec![false; n_vertices];
    let mut parent = vec![usize::MAX; n_vertices];
    let mut parent_edge = vec![usize::MAX; n_vertices];
    let mut tree_edges = HashSet::new();
    let mut cycles = Vec::new();

    for start in 0..n_vertices {
        if visited[start] {
            continue;
        }

        visited[start] = true;
        let mut queue = VecDeque::from([start]);

        while let Some(u) = queue.pop_front() {
            for &(v, edge_idx) in &adjacency[u] {
                if !visited[v] {
                    visited[v] = true;
                    parent[v] = u;
                    parent_edge[v] = edge_idx;
                    tree_edges.insert(edge_idx);
                    queue.push_back(v);
                } else if parent[u] != v && !tree_edges.contains(&edge_idx) {
                    cycles.push(CochainVector::from_edges(
                        edges.len(),
                        extract_cycle(u, v, edge_idx, &parent, &parent_edge),
                    ));
                    tree_edges.insert(edge_idx);
                }
            }
        }
    }

    independent_basis(cycles)
}

fn extract_cycle(
    mut u: usize,
    mut v: usize,
    closing_edge: usize,
    parent: &[usize],
    parent_edge: &[usize],
) -> Vec<usize> {
    let mut ancestors = HashSet::new();
    let mut current = u;
    ancestors.insert(current);
    while parent[current] != usize::MAX {
        current = parent[current];
        ancestors.insert(current);
    }

    let mut path_v = Vec::new();
    while !ancestors.contains(&v) {
        path_v.push(parent_edge[v]);
        v = parent[v];
    }
    let lca = v;

    let mut cycle = vec![closing_edge];
    while u != lca {
        cycle.push(parent_edge[u]);
        u = parent[u];
    }
    cycle.extend(path_v);
    cycle.sort_unstable();
    cycle.dedup();
    cycle
}
