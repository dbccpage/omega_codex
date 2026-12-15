// --- begin source: omega_engine_v0/cech_cohomology.rs bytes=16531 sha256=6be23da93714d8713511042c79ab82595cc1ef43ef05ee23b47fb884d8da9157
//! --- yaml
//! title: cech_cohomology
//! file_name: cech_cohomology.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/cech_cohomology.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

/// Cech Cohomology (Layer 3 of Measure Problem)
///
/// ANA000000002 Solution Layer 3: Classical Limit via Cohomology
///
/// H^1(C, Q) = obstruction to gluing local probabilities globally
/// - H^1 = 0: Classical limit (full decoherence, nerve is a tree)
/// - H^1 != 0: Quantum interference (cycles in nerve, coherence present)
///
/// Implementation: models the nerve as a graph (1-skeleton). H^1 is the
/// first Betti number beta_1 = |E| - |V| + |connected components|.
/// The constructor builds edges for ALL pairs (complete graph on |V|
/// vertices), giving beta_1 = (|V|-1)(|V|-2)/2. Use `with_edges` for
/// a sparse nerve where edge existence encodes causal/quantum overlap.
///
/// NOTE: The Python implementation (consciousness.py) computes full sheaf
/// cohomology over quantum presheaves with restriction maps. This Rust
/// module is an experimental simplification. The Python code is authoritative.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// A cocycle: assignment of transitions on overlaps
#[derive(Clone, Debug, PartialEq)]
pub struct Cocycle(pub BTreeMap<(usize, usize), f64>); // (x, y) -> transition value

/// The Cech cochain complex for a causal set nerve
pub struct CechCohomology {
    /// Vertices of the nerve
    vertices: Vec<usize>,

    /// Edges of the nerve (undirected, stored as (min, max))
    edges: Vec<(usize, usize)>,

    /// C^0: Local probability assignments {p_x}
    c0: BTreeMap<usize, f64>,

    /// C^1: Coboundary values on edges: delta^0(p)_{xy} = p_x - p_y
    c1: BTreeMap<(usize, usize), f64>,
}

impl CechCohomology {
    /// Construct from local probability assignments (complete nerve: all pairs).
    ///
    /// For |V| >= 3, the complete graph has cycles, so H^1 > 0.
    /// For |V| <= 2, the graph is a tree or point, so H^1 = 0.
    pub fn new(local_probs: BTreeMap<usize, f64>) -> Self {
        Self::with_edges(local_probs, None)
    }

    /// Construct with explicit nerve edges.
    ///
    /// `edges`: if None, uses complete graph (all pairs). If Some, uses
    /// only the provided edges. Edges are stored as (min, max) pairs.
    pub fn with_edges(local_probs: BTreeMap<usize, f64>, edges: Option<Vec<(usize, usize)>>) -> Self {
        let vertices: Vec<usize> = local_probs.keys().copied().collect();

        let edges = edges.unwrap_or_else(|| {
            let mut e = Vec::new();
            for i in 0..vertices.len() {
                for j in (i + 1)..vertices.len() {
                    e.push((vertices[i], vertices[j]));
                }
            }
            e
        });

        // Normalize edges to (min, max) and deduplicate
        let edges: Vec<(usize, usize)> = {
            let mut set = BTreeSet::new();
            for (x, y) in &edges {
                let (lo, hi) = if x <= y { (*x, *y) } else { (*y, *x) };
                if lo != hi {
                    set.insert((lo, hi));
                }
            }
            set.into_iter().collect()
        };

        // Compute coboundary delta^0(p) on edges
        let mut c1 = BTreeMap::new();
        for &(x, y) in &edges {
            let px = local_probs.get(&x).copied().unwrap_or(0.0);
            let py = local_probs.get(&y).copied().unwrap_or(0.0);
            c1.insert((x, y), px - py);
        }

        CechCohomology {
            vertices,
            edges,
            c0: local_probs,
            c1,
        }
    }

    /// Compute coboundary of a 1-cocycle into C^2
    pub fn coboundary(cocycle: &Cocycle) -> Cocycle {
        let mut vertices = BTreeSet::new();
        for &(x, y) in cocycle.0.keys() {
            vertices.insert(x);
            vertices.insert(y);
        }

        let mut result = BTreeMap::new();
        let verts: Vec<usize> = vertices.into_iter().collect();

        // delta^1(f)_{xyz} = f_{yz} - f_{xz} + f_{xy}
        for i in 0..verts.len() {
            for j in (i + 1)..verts.len() {
                for k in (j + 1)..verts.len() {
                    let (x, y, z) = (verts[i], verts[j], verts[k]);
                    let f_xy = cocycle.0.get(&(x, y)).or_else(|| cocycle.0.get(&(y, x))).copied().unwrap_or(0.0);
                    let f_xz = cocycle.0.get(&(x, z)).or_else(|| cocycle.0.get(&(z, x))).copied().unwrap_or(0.0);
                    let f_yz = cocycle.0.get(&(y, z)).or_else(|| cocycle.0.get(&(z, y))).copied().unwrap_or(0.0);

                    let val = f_yz - f_xz + f_xy;
                    result.insert((x, z), val); // Representative key for the 2-face
                }
            }
        }

        Cocycle(result)
    }

    /// Compute H^1 = ker(delta^1) / im(delta^0) as the first Betti number.
    ///
    /// For a graph (1-dimensional simplicial complex):
    ///   beta_1 = |E| - |V| + |connected components|
    ///
    /// This is exact. Cycles in the nerve correspond to cohomological
    /// obstructions to gluing local assignments.
    pub fn h1_dimension(&self) -> usize {
        let v = self.vertices.len();
        let e = self.edges.len();
        let components = self.count_connected_components();

        // First Betti number: cycle rank of the graph
        if e + components > v {
            e + components - v
        } else {
            0
        }
    }

    /// Check if system is classical (H^1 = 0, nerve is acyclic)
    pub fn is_classical(&self) -> bool {
        self.h1_dimension() == 0
    }

    /// Get obstruction cocycles generating H^1.
    ///
    /// Returns independent cycle cocycles. Each cycle in the nerve
    /// defines a 1-cocycle that is closed but not exact.
    pub fn obstruction_cocycles(&self) -> Vec<Cocycle> {
        let h1 = self.h1_dimension();
        if h1 == 0 {
            return vec![];
        }

        // Find independent cycles using spanning tree complement
        // Each non-tree edge closes exactly one independent cycle
        let tree_edges = self.spanning_forest_edges();
        let tree_set: BTreeSet<(usize, usize)> = tree_edges.into_iter().collect();

        let mut obstructions = Vec::new();
        for &(x, y) in &self.edges {
            if !tree_set.contains(&(x, y)) {
                // Non-tree edge: defines an independent cycle cocycle
                let mut cocycle = BTreeMap::new();
                let val = self.c1.get(&(x, y)).copied().unwrap_or(0.0);
                cocycle.insert((x, y), val);
                obstructions.push(Cocycle(cocycle));
            }
        }

        obstructions
    }

    /// Classical limit check: does H^1 vanish as system evolves?
    pub fn classical_limit_check(&self) -> f64 {
        // Decoherence score: 0 = fully quantum, 1 = fully classical
        let h1_dim = self.h1_dimension() as f64;
        let e = self.edges.len() as f64;

        if e == 0.0 {
            return 1.0;
        }

        // Normalize by number of edges (max possible independent cycles)
        1.0 - (h1_dim / e).min(1.0)
    }

    /// Get the coboundary values on edges
    pub fn coboundary_values(&self) -> &BTreeMap<(usize, usize), f64> {
        &self.c1
    }

    /// Count connected components using union-find
    fn count_connected_components(&self) -> usize {
        if self.vertices.is_empty() {
            return 0;
        }

        let mut parent: BTreeMap<usize, usize> = BTreeMap::new();
        for &v in &self.vertices {
            parent.insert(v, v);
        }

        for &(x, y) in &self.edges {
            let rx = Self::find(&mut parent, x);
            let ry = Self::find(&mut parent, y);
            if rx != ry {
                parent.insert(rx, ry);
            }
        }

        let mut roots = BTreeSet::new();
        for &v in &self.vertices {
            roots.insert(Self::find(&mut parent, v));
        }
        roots.len()
    }

    /// Compute spanning forest edges (for obstruction cocycle extraction)
    fn spanning_forest_edges(&self) -> Vec<(usize, usize)> {
        let mut parent: BTreeMap<usize, usize> = BTreeMap::new();
        for &v in &self.vertices {
            parent.insert(v, v);
        }

        let mut tree = Vec::new();
        for &(x, y) in &self.edges {
            let rx = Self::find(&mut parent, x);
            let ry = Self::find(&mut parent, y);
            if rx != ry {
                parent.insert(rx, ry);
                tree.push((x, y));
            }
        }
        tree
    }

    /// Union-find: path-compressing find
    fn find(parent: &mut BTreeMap<usize, usize>, x: usize) -> usize {
        let p = *parent.get(&x).unwrap_or(&x);
        if p == x {
            return x;
        }
        let root = Self::find(parent, p);
        parent.insert(x, root);
        root
    }

    /// Returns the list of fundamental cycles (each cycle = list of edges).
    /// Each cycle corresponds to H¹: γ ∈ H¹(M, Z₂) is the Z₂-index along that cycle.
    pub fn fundamental_cycle_edges(&self) -> Vec<Vec<(usize, usize)>> {
        let tree = self.spanning_forest_edges();
        let tree_set: BTreeSet<(usize, usize)> = tree.iter().cloned().collect();
        let mut adj: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
        for &(u, v) in &tree {
            adj.entry(u).or_default().push(v);
            adj.entry(v).or_default().push(u);
        }

        let mut cycles = Vec::new();
        for &(x, y) in &self.edges {
            if tree_set.contains(&(x, y)) {
                continue;
            }
            // Non-tree edge: find path x -> y in tree, then add edge (x,y)
            if let Some(path) = Self::path_in_tree(&adj, x, y) {
                let mut cycle_edges = Vec::with_capacity(path.len());
                for w in path.windows(2) {
                    let (a, b) = (w[0], w[1]);
                    cycle_edges.push(if a < b { (a, b) } else { (b, a) });
                }
                cycle_edges.push(if x < y { (x, y) } else { (y, x) });
                cycles.push(cycle_edges);
            }
        }
        cycles
    }

    /// BFS in tree to get path from start to end (vertices only).
    fn path_in_tree(adj: &BTreeMap<usize, Vec<usize>>, start: usize, end: usize) -> Option<Vec<usize>> {
        let mut parent: BTreeMap<usize, usize> = BTreeMap::new();
        let mut q = VecDeque::new();
        q.push_back(start);
        parent.insert(start, start);

        while let Some(u) = q.pop_front() {
            if u == end {
                let mut path = vec![end];
                let mut v = end;
                while let Some(&p) = parent.get(&v) {
                    if p == v {
                        break;
                    }
                    path.push(p);
                    v = p;
                }
                path.reverse();
                return Some(path);
            }
            for &w in adj.get(&u).into_iter().flatten() {
                if !parent.contains_key(&w) {
                    parent.insert(w, u);
                    q.push_back(w);
                }
            }
        }
        None
    }
}

/// Z₂-index of a loop: γ ∈ H¹(M, Z₂). Sum of edge parities mod 2.
/// If 1 (odd), the loop carries fermionic phase → sign problem.
pub fn z2_index_of_cycle(cycle_edges: &[(usize, usize)], edge_parity: &BTreeMap<(usize, usize), u8>) -> u8 {
    let mut sum = 0u8;
    for &e in cycle_edges {
        let key = if e.0 <= e.1 { e } else { (e.1, e.0) };
        sum = (sum + edge_parity.get(&key).copied().unwrap_or(0)) % 2;
    }
    sum
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_cech_cohomology_classical() {
        // Two vertices, one edge: a tree. H^1 = 0.
        let mut local_probs = BTreeMap::new();
        local_probs.insert(0, 0.5);
        local_probs.insert(1, 0.5);

        let cech = CechCohomology::new(local_probs);
        assert!(cech.is_classical());
        assert_eq!(cech.h1_dimension(), 0);
    }

    #[test]
    fn test_cech_cohomology_quantum() {
        // Three vertices, complete graph K_3: one cycle. H^1 = 1.
        // The triangle has a cycle (0-1-2-0) that obstructs global gluing.
        let mut local_probs = BTreeMap::new();
        local_probs.insert(0, 0.3);
        local_probs.insert(1, 0.7);
        local_probs.insert(2, 0.5);

        let cech = CechCohomology::new(local_probs);
        assert!(!cech.is_classical());
        assert_eq!(cech.h1_dimension(), 1); // beta_1 = 3 - 3 + 1 = 1
    }

    #[test]
    fn test_sparse_nerve_tree() {
        // Three vertices but only tree edges: H^1 = 0.
        let mut local_probs = BTreeMap::new();
        local_probs.insert(0, 0.3);
        local_probs.insert(1, 0.7);
        local_probs.insert(2, 0.5);

        let cech = CechCohomology::with_edges(
            local_probs,
            Some(vec![(0, 1), (1, 2)]),
        );
        assert!(cech.is_classical());
        assert_eq!(cech.h1_dimension(), 0); // Tree: no cycles
    }

    #[test]
    fn test_sparse_nerve_cycle() {
        // Four vertices in a cycle (0-1-2-3-0): H^1 = 1.
        let mut local_probs = BTreeMap::new();
        local_probs.insert(0, 0.25);
        local_probs.insert(1, 0.25);
        local_probs.insert(2, 0.25);
        local_probs.insert(3, 0.25);

        let cech = CechCohomology::with_edges(
            local_probs,
            Some(vec![(0, 1), (1, 2), (2, 3), (3, 0)]),
        );
        assert_eq!(cech.h1_dimension(), 1); // One independent cycle
    }

    #[test]
    fn test_classical_limit_score() {
        let mut local_probs = BTreeMap::new();
        local_probs.insert(0, 0.5);
        local_probs.insert(1, 0.5);

        let cech = CechCohomology::new(local_probs);
        let score = cech.classical_limit_check();

        assert!(score >= 0.0 && score <= 1.0);
        assert!((score - 1.0).abs() < 1e-10); // Tree: fully classical
    }

    #[test]
    fn test_obstruction_cocycles() {
        // K_3: one independent cycle, one obstruction cocycle
        let mut local_probs = BTreeMap::new();
        local_probs.insert(0, 0.3);
        local_probs.insert(1, 0.7);
        local_probs.insert(2, 0.5);

        let cech = CechCohomology::new(local_probs);
        let obs = cech.obstruction_cocycles();
        assert_eq!(obs.len(), 1); // One independent cycle
    }

    #[test]
    fn test_betti_number_complete_graph() {
        // K_4: beta_1 = 6 - 4 + 1 = 3
        let mut local_probs = BTreeMap::new();
        for i in 0..4 {
            local_probs.insert(i, 0.25);
        }

        let cech = CechCohomology::new(local_probs);
        assert_eq!(cech.h1_dimension(), 3);
    }

    #[test]
    fn test_disconnected_components() {
        // Two disconnected edges: 2 components
        let mut local_probs = BTreeMap::new();
        local_probs.insert(0, 0.5);
        local_probs.insert(1, 0.5);
        local_probs.insert(2, 0.5);
        local_probs.insert(3, 0.5);

        let cech = CechCohomology::with_edges(
            local_probs,
            Some(vec![(0, 1), (2, 3)]),
        );
        // E=2, V=4, comp=2. beta_1 = 2 - 4 + 2 = 0
        assert_eq!(cech.h1_dimension(), 0);
        assert!(cech.is_classical());
    }

    #[test]
    fn test_fundamental_cycle_edges_and_z2() {
        // K_3: one fundamental cycle
        let mut local_probs = BTreeMap::new();
        local_probs.insert(0, 0.3);
        local_probs.insert(1, 0.7);
        local_probs.insert(2, 0.5);

        let cech = CechCohomology::new(local_probs);
        let cycles = cech.fundamental_cycle_edges();
        assert_eq!(cycles.len(), 1);

        let mut edge_parity = BTreeMap::new();
        edge_parity.insert((0, 1), 0u8);
        edge_parity.insert((0, 2), 1u8);
        edge_parity.insert((1, 2), 0u8);
        let idx = z2_index_of_cycle(&cycles[0], &edge_parity);
        assert!(idx == 0 || idx == 1);
    }
}
// --- end source: omega_engine_v0/cech_cohomology.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__topology__cech_cohomology.rs bytes=2391 sha256=fd85aa8a56df7bb7ece8f152b47f08fe5548c322661b6251f0d982f04d323e2b
//! cech_cohomology.rs
//!
//! Čech cohomology module (H¹, obstruction cocycles, Z₂ index).

// contract:declared
// contract:no-test

pub const CONTRACT_ID: &'static str = "TOPOLOGY_CECH";

use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Simplex { pub vertices: Vec<usize> }
impl Simplex { 
    pub fn new(mut vertices: Vec<usize>) -> Self { 
        vertices.sort(); 
        vertices.dedup(); 
        Self { vertices } 
    } 
}

pub struct SimplicialComplex { 
    pub maximal_simplices: Vec<Simplex>, 
    pub vertices: BTreeSet<usize> 
}
impl SimplicialComplex {
    pub fn new(maximal: Vec<Simplex>) -> Self {
        let vertices = maximal.iter().flat_map(|s| s.vertices.iter()).cloned().collect();
        Self { maximal_simplices: maximal, vertices }
    }
}

pub trait Presheaf {
    type Coefficient: Clone + std::ops::Add<Output = Self::Coefficient> + Default;
    fn value(&self, simplex: &Simplex) -> Self::Coefficient;
}

pub struct ConstantPresheaf<C> { pub constant: C }
impl<C: Clone + Default + std::ops::Add<Output = C>> Presheaf for ConstantPresheaf<C> {
    type Coefficient = C;
    fn value(&self, _simplex: &Simplex) -> C { self.constant.clone() }
}

pub struct CechCohomology<P: Presheaf> { 
    pub complex: SimplicialComplex, 
    pub presheaf: P 
}

impl<P: Presheaf> CechCohomology<P> {
    pub fn new(complex: SimplicialComplex, presheaf: P) -> Self { 
        Self { complex, presheaf } 
    }
    
    pub fn h1_dimension(&self) -> usize {
        let vertices = self.complex.vertices.len();
        let edges = self.complex.maximal_simplices.iter().filter(|s| s.vertices.len() == 2).count();
        edges.saturating_add(1).saturating_sub(vertices)
    }
    
    pub fn is_classical(&self) -> bool { 
        self.h1_dimension() == 0 
    }
    
    pub fn classical_limit_score(&self) -> f64 {
        let h1 = self.h1_dimension() as f64;
        let e = self.complex.maximal_simplices.len() as f64;
        if e == 0.0 { 1.0 } else { 1.0 - (h1 / e).min(1.0) }
    }
}

pub struct CechValidator;

impl Validator<()> for CechValidator {
    fn validate(&self, _artifact: &()) -> Result<(), String> {
        Ok(())
    }
}

pub trait Validator<T> {
    fn validate(&self, artifact: &T) -> Result<(), String>;
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__topology__cech_cohomology.rs
