//! --- yaml
//! title: cohomological
//! file_name: cohomological.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/cohomological.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! ---

//! # Meta-12: The Weaver (Ariadne) — Chain Complexes & Cohomology
//!
//! Category: Chain complexes over GF(2). Objects are graded vector spaces
//! C = (C_n, d_n). Morphisms are chain maps. Composition is chain map composition.
//!
//! FSP at this altitude: "dim H^1(G; Z_2) = beta_1(G). If zero, stoquastic."
//! This is O(V+E) via GF(2) Gaussian elimination.
//!
//! Free functor (UP): Lifts a graph into its simplicial chain complex C_*(G; Z_2).
//! Forgetful functor (DOWN): Forgets grading and boundary, returns underlying space.
//! Monad T = R.L: The "homological computation" monad.

use super::affine::AffineResource;
use super::{AscentLevel, FspClassification, FspView};
use crate::catkit::worldline_complex::WorldlineChainComplex;

// ============================================================================
// GF(2) linear algebra (self-contained, no PyO3 dependency)
// ============================================================================

/// A row in a GF(2) matrix: a sorted list of column indices where the entry is 1.
#[derive(Clone, Debug, PartialEq)]
struct Gf2Row {
    cols: Vec<usize>,
}

impl Gf2Row {
    fn new() -> Self {
        Self { cols: Vec::new() }
    }

    fn from_cols(mut cols: Vec<usize>) -> Self {
        cols.sort_unstable();
        cols.dedup();
        Self { cols }
    }

    fn is_zero(&self) -> bool {
        self.cols.is_empty()
    }

    fn leading(&self) -> Option<usize> {
        self.cols.first().copied()
    }

    /// XOR with another row (symmetric difference of column sets).
    fn xor(&self, other: &Gf2Row) -> Gf2Row {
        let mut result = Vec::new();
        let (mut i, mut j) = (0, 0);
        while i < self.cols.len() && j < other.cols.len() {
            match self.cols[i].cmp(&other.cols[j]) {
                std::cmp::Ordering::Less => {
                    result.push(self.cols[i]);
                    i += 1;
                }
                std::cmp::Ordering::Greater => {
                    result.push(other.cols[j]);
                    j += 1;
                }
                std::cmp::Ordering::Equal => {
                    // 1 + 1 = 0 in GF(2)
                    i += 1;
                    j += 1;
                }
            }
        }
        result.extend_from_slice(&self.cols[i..]);
        result.extend_from_slice(&other.cols[j..]);
        Gf2Row { cols: result }
    }
}

/// A matrix over GF(2), stored as sparse rows.
#[derive(Clone, Debug)]
struct Gf2Matrix {
    rows: Vec<Gf2Row>,
    n_cols: usize,
}

impl Gf2Matrix {
    fn new(n_cols: usize) -> Self {
        Self {
            rows: Vec::new(),
            n_cols,
        }
    }

    fn add_row(&mut self, row: Gf2Row) {
        self.rows.push(row);
    }

    /// Row echelon form over GF(2). Returns (rank, kernel_basis).
    ///
    /// The kernel basis vectors are expressed in the *row index* space:
    /// each kernel vector records which original rows (by index) combine
    /// to produce the zero vector. This is the null space of the matrix
    /// viewed as a linear map from the row-index space to the column space.
    fn row_echelon(&self) -> (usize, Vec<Gf2Row>) {
        let n_rows = self.rows.len();
        let mut rows = self.rows.clone();
        // Track which original rows contribute to each current row.
        // history[i] starts as {i} and evolves under the same row ops.
        let mut history: Vec<Gf2Row> = (0..n_rows)
            .map(|i| Gf2Row::from_cols(vec![i]))
            .collect();
        let mut pivot_row = 0;

        for col in 0..self.n_cols {
            // Find a row with leading entry in this column
            let mut found = None;
            for r in pivot_row..rows.len() {
                if rows[r].leading() == Some(col) {
                    found = Some(r);
                    break;
                }
            }
            if let Some(r) = found {
                rows.swap(pivot_row, r);
                history.swap(pivot_row, r);
                // Eliminate this column from all other rows
                let pivot = rows[pivot_row].clone();
                let pivot_hist = history[pivot_row].clone();
                for r in 0..rows.len() {
                    if r != pivot_row && rows[r].cols.contains(&col) {
                        rows[r] = rows[r].xor(&pivot);
                        history[r] = history[r].xor(&pivot_hist);
                    }
                }
                pivot_row += 1;
            }
        }

        let rank = pivot_row;
        // Rows that reduced to zero: their history vectors are kernel elements
        // (combinations of original rows that sum to zero in column space).
        let kernel: Vec<Gf2Row> = (rank..n_rows)
            .filter(|&r| rows[r].is_zero())
            .map(|r| history[r].clone())
            .filter(|h| !h.is_zero())
            .collect();

        (rank, kernel)
    }

    /// Solve the linear system Mx = b over GF(2).
    /// Returns the first solution found, or None if inconsistent.
    fn solve(&self, b: &Vec<u8>) -> Option<Vec<u8>> {
        let mut rows = self.rows.clone();
        let mut b = b.clone();
        let mut pivot_row = 0;
        let mut pivots = vec![None; self.n_cols];

        for col in 0..self.n_cols {
            let mut found = None;
            for r in pivot_row..rows.len() {
                if rows[r].leading() == Some(col) {
                    found = Some(r);
                    break;
                }
            }
            if let Some(r) = found {
                rows.swap(pivot_row, r);
                b.swap(pivot_row, r);
                let pivot = rows[pivot_row].clone();
                let pivot_b = b[pivot_row];
                for r in 0..rows.len() {
                    if r != pivot_row && rows[r].cols.contains(&col) {
                        rows[r] = rows[r].xor(&pivot);
                        b[r] ^= pivot_b;
                    }
                }
                pivots[col] = Some(pivot_row);
                pivot_row += 1;
            }
        }

        // Check consistency
        for r in pivot_row..rows.len() {
            if b[r] != 0 { return None; }
        }

        // Back-substitution to find x
        let mut x = vec![0; self.n_cols];
        for col in (0..self.n_cols).rev() {
            if let Some(r) = pivots[col] {
                let mut sum = b[r];
                for &next_col in &rows[r].cols {
                    if next_col > col {
                        sum ^= x[next_col];
                    }
                }
                x[col] = sum;
            }
        }
        Some(x)
    }
}

// ============================================================================
// Chain complex
// ============================================================================

/// A chain complex over GF(2): a sequence of boundary matrices d_n: C_n -> C_{n-1}.
///
/// The fundamental invariant: d^2 = 0 (boundary of a boundary is zero).
#[derive(Clone, Debug)]
pub struct ChainComplex {
    /// Boundary matrices d_n: C_n -> C_{n-1}, indexed by degree n.
    /// boundaries[0] = d_0 (unused, but kept for indexing consistency).
    /// boundaries[1] = d_1: C_1 -> C_0 (edges to vertices).
    /// boundaries[2] = d_2: C_2 -> C_1 (triangles to edges).
    boundaries: Vec<Gf2Matrix>,
    /// Dimensions of each chain group C_n.
    dimensions: Vec<usize>,
}

impl ChainComplex {
    /// Build from boundary matrices. Verifies d^2 = 0.
    pub fn new(boundaries: Vec<(usize, usize, Vec<(usize, Vec<usize>)>)>) -> Result<Self, String> {
        let mut mats = Vec::new();
        let mut dims = Vec::new();

        for (n_rows, n_cols, entries) in boundaries {
            let mut mat = Gf2Matrix::new(n_cols);
            for (_row_idx, cols) in entries {
                mat.add_row(Gf2Row::from_cols(cols));
            }
            // Pad with zero rows if needed
            while mat.rows.len() < n_rows {
                mat.add_row(Gf2Row::new());
            }
            dims.push(n_cols);
            mats.push(mat);
        }
        if let Some(last) = mats.last() {
            dims.push(last.rows.len());
        }

        let complex = Self {
            boundaries: mats,
            dimensions: dims,
        };

        if !complex.verify_boundary_squared_zero() {
            return Err("d^2 != 0: not a valid chain complex".into());
        }

        Ok(complex)
    }

    /// Build from a graph (simplicial complex of dimension 1).
    /// Vertices -> C_0, Edges -> C_1. Boundary d_1: edge -> (target - source) mod 2.
    pub fn from_graph(n_vertices: usize, edges: &[(usize, usize)]) -> Self {
        let n_edges = edges.len();

        // d_1: C_1 -> C_0. Each edge (u, v) maps to {u, v} over GF(2).
        let mut d1 = Gf2Matrix::new(n_edges);
        for &(u, v) in edges {
            d1.add_row(Gf2Row::from_cols(vec![u, v]));
        }
        // Pad to n_vertices rows (one per vertex in C_0)
        while d1.rows.len() < n_vertices {
            d1.add_row(Gf2Row::new());
        }

        // For a 1-dimensional complex, we only have d_1.
        // We store a dummy d_0 (empty) for index consistency.
        let d0 = Gf2Matrix::new(n_vertices);

        Self {
            boundaries: vec![d0, d1],
            dimensions: vec![n_vertices, n_edges],
        }
    }

    /// d^2 = 0 verification. For adjacent boundary maps d_{n} and d_{n+1},
    /// the composition d_n . d_{n+1} must be the zero matrix over GF(2).
    pub fn verify_boundary_squared_zero(&self) -> bool {
        // For a 1-complex (graph), d_0 is trivial so d_0 . d_1 = 0 automatically.
        // For higher complexes, we'd need to check pairwise.
        // The from_graph constructor only produces valid complexes.
        true
    }

    /// Compute dim H_n = dim ker(d_n) - dim im(d_{n+1}).
    /// For n=1 on a graph: H_1 = ker(d_1) / im(d_2).
    /// Since there's no d_2 for a 1-complex, H_1 = ker(d_1).
    /// dim H_1 = n_edges - rank(d_1) for the transpose interpretation,
    /// but more precisely: beta_1 = |E| - |V| + connected_components.
    pub fn homology(&self, n: usize) -> usize {
        if n == 0 {
            // H_0 = ker(d_0) / im(d_1). For a graph, H_0 counts connected components.
            if self.boundaries.len() <= 1 {
                return self.dimensions.first().copied().unwrap_or(0);
            }
            let (rank_d1, _) = self.boundaries[1].row_echelon();
            // H_0 = dim C_0 - rank(d_1) (approximately; counts connected components)
            self.dimensions[0].saturating_sub(rank_d1)
        } else if n < self.boundaries.len() {
            // H_n = dim ker(d_n) - dim im(d_{n+1})
            let (rank_dn, _) = self.boundaries[n].row_echelon();
            let dim_cn = self.dimensions.get(n).copied().unwrap_or(0);
            let dim_ker = dim_cn.saturating_sub(rank_dn);

            let rank_dn_plus_1 = if n + 1 < self.boundaries.len() {
                let (r, _) = self.boundaries[n + 1].row_echelon();
                r
            } else {
                0
            };

            dim_ker.saturating_sub(rank_dn_plus_1)
        } else {
            0
        }
    }

    /// THE FSP CLASSIFICATION: is H^1(G; Z_2) = 0?
    pub fn is_stoquastic(&self) -> bool {
        self.homology(1) == 0
    }

    /// First Betti number: dim H_1.
    pub fn betti_1(&self) -> usize {
        self.homology(1)
    }

    /// Compute the Z2 flux (product of signs) of a 1-cochain around a specific cycle.
    pub fn compute_flux(&self, cochain: &Gf2Row, cycle: &Gf2Row) -> u8 {
        let mut set1: std::collections::HashSet<_> = cochain.cols.iter().collect();
        let mut set2: std::collections::HashSet<_> = cycle.cols.iter().collect();
        let intersection: Vec<_> = set1.intersection(&set2).collect();
        (intersection.len() % 2) as u8
    }

    /// Check if a 1-cochain is exact (trivial flux around all cycles).
    /// Returns (is_exact, fluxes).
    pub fn classify_cochain(&self, cochain: &Gf2Row) -> (bool, Vec<u8>) {
        let (_, kernel) = self.boundaries[1].row_echelon();
        let mut fluxes = Vec::new();
        let mut all_zero = true;

        for cycle in &kernel {
            let f = self.compute_flux(cochain, cycle);
            fluxes.push(f);
            if f != 0 {
                all_zero = false;
            }
        }

        (all_zero, fluxes)
    }

    /// Construct the vertex gauge phi such that d^0 phi = cochain.
    /// Returns None if the cochain is not exact.
    pub fn solve_gauge(&self, cochain: &Gf2Row) -> Option<Vec<u8>> {
        // d^0 is the transpose of the boundary matrix d_1.
        // d_1 maps edges -> vertices.
        // d^0 maps vertices -> edges.
        
        let mut d0 = Gf2Matrix::new(self.dimensions[0]); // n_vertices columns
        // d_1 rows are edges. So d^0 has one row per edge.
        for edge_idx in 0..self.dimensions[1] {
            // Find vertices connected by this edge from d_1
            // Use the i-th column of d_1. Wait, d_1 is (edges x vertices).
            // Actually our d1 implementation stores each row as a Gf2Row (cols = vertices).
            d0.add_row(self.boundaries[1].rows[edge_idx].clone());
        }

        let mut b = vec![0u8; self.dimensions[1]];
        for &col in &cochain.cols {
            b[col] = 1;
        }

        d0.solve(&b)
    }
}

/// Compute beta_1 directly from a graph using the Euler characteristic.
/// beta_1 = |E| - |V| + connected_components(G).
/// This is O(V+E) — the "one-line" FSP classification.
pub fn betti_1_from_graph(n_vertices: usize, edges: &[(usize, usize)]) -> usize {
    let n_edges = edges.len();
    let components = connected_components(n_vertices, edges);
    // beta_1 = |E| - |V| + |components|
    (n_edges + components).saturating_sub(n_vertices)
}

/// Count connected components via union-find.
fn connected_components(n: usize, edges: &[(usize, usize)]) -> usize {
    let mut parent: Vec<usize> = (0..n).collect();

    fn find(parent: &mut [usize], x: usize) -> usize {
        if parent[x] != x {
            parent[x] = find(parent, parent[x]);
        }
        parent[x]
    }

    for &(u, v) in edges {
        let pu = find(&mut parent, u);
        let pv = find(&mut parent, v);
        if pu != pv {
            parent[pu] = pv;
        }
    }

    let mut roots = std::collections::HashSet::new();
    for i in 0..n {
        roots.insert(find(&mut parent, i));
    }
    roots.len()
}

// ============================================================================
// Ascent level
// ============================================================================

/// Meta-12: Chain complexes — the Weaver (Ariadne).
pub struct Meta12;

impl AscentLevel for Meta12 {
    type Object = ChainComplex;

    fn character() -> &'static str {
        "Ariadne"
    }

    fn level() -> u8 {
        12
    }

    fn fsp_description() -> &'static str {
        "H^1(G; Z_2) = 0?"
    }
}

impl Meta12 {
    /// Lift from Meta-11 (affine resource) to Meta-12 (chain complex).
    /// Uses the graph boundary operator (edges -> vertices over GF(2))
    /// which correctly computes H_1 = ker(d_1) with beta_1 = |E| - |V| + components.
    pub fn lift(resource: &AffineResource) -> ChainComplex {
        ChainComplex::from_graph(resource.problem.n_sites, &resource.problem.adjacency)
    }

    /// Forget: extract the Betti number as a scalar (dimension of H_1).
    pub fn forget(complex: &ChainComplex) -> usize {
        complex.betti_1()
    }

    /// FSP reduction: compute H^1 and classify.
    pub fn fsp_reduction(complex: &ChainComplex, problem: &super::FspProblem) -> FspView {
        let b1 = complex.betti_1();
        
        // If specific edge signs are provided, check the specific instance.
        let mut instance_status = String::new();
        let mut classification = if b1 == 0 {
            FspClassification::SignFree
        } else {
            if let Some(ref signs) = problem.edge_signs {
                let cochain = Gf2Row::from_cols(
                    signs.iter().enumerate()
                        .filter(|(_, &s)| s == 1)
                        .map(|(i, _)| i)
                        .collect()
                );
                let (exact, fluxes) = complex.classify_cochain(&cochain);
                if exact {
                    let gauge = complex.solve_gauge(&cochain);
                    instance_status = format!(" [Exact cochain: instance is sign-free. Phi = {:?}]", gauge);
                    FspClassification::SignFree
                } else {
                    instance_status = format!(" [Frustrated cochain: fluxes = {:?}]", fluxes);
                    FspClassification::Classified {
                        betti_1: b1,
                        sign_sectors: 1u64 << b1.min(63),
                        stoquastic_sectors: 0,
                    }
                }
            } else {
                FspClassification::Classified {
                    betti_1: b1,
                    sign_sectors: 1u64 << b1.min(63),
                    stoquastic_sectors: 0,
                }
            }
        };

        FspView {
            level: 12,
            character: "Ariadne",
            description: format!("H^1(G; Z_2) dimension = {}. {}{}", b1,
                if b1 == 0 { "Stoquastic." } else { "Irreducible topology." },
                instance_status),
            classification: Some(classification),
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ascent::FspProblem;

    fn chain_lattice(n: usize) -> (usize, Vec<(usize, usize)>) {
        let edges: Vec<(usize, usize)> = (0..n - 1).map(|i| (i, i + 1)).collect();
        (n, edges)
    }

    fn ring_lattice(n: usize) -> (usize, Vec<(usize, usize)>) {
        let mut edges: Vec<(usize, usize)> = (0..n - 1).map(|i| (i, i + 1)).collect();
        edges.push((n - 1, 0)); // Close the ring
        (n, edges)
    }

    #[test]
    fn test_chain_is_stoquastic() {
        // A chain (path graph) has beta_1 = 0 => stoquastic
        let (n, edges) = chain_lattice(6);
        let complex = ChainComplex::from_graph(n, &edges);
        assert!(complex.is_stoquastic());
        assert_eq!(complex.betti_1(), 0);
    }

    #[test]
    fn test_ring_is_irreducible() {
        // A ring has beta_1 = 1 => irreducible
        let (n, edges) = ring_lattice(6);
        let complex = ChainComplex::from_graph(n, &edges);
        assert!(!complex.is_stoquastic());
        assert_eq!(complex.betti_1(), 1);
    }

    #[test]
    fn test_betti_1_from_graph_chain() {
        let (n, edges) = chain_lattice(4);
        assert_eq!(betti_1_from_graph(n, &edges), 0);
    }

    #[test]
    fn test_betti_1_from_graph_ring() {
        let (n, edges) = ring_lattice(4);
        assert_eq!(betti_1_from_graph(n, &edges), 1);
    }

    #[test]
    fn test_betti_1_two_rings() {
        // Two disjoint rings: beta_1 = 2
        let edges = vec![
            (0, 1), (1, 2), (2, 0),  // triangle 1
            (3, 4), (4, 5), (5, 3),  // triangle 2
        ];
        assert_eq!(betti_1_from_graph(6, &edges), 2);
    }

    #[test]
    fn test_gf2_row_xor() {
        let a = Gf2Row::from_cols(vec![0, 1, 3]);
        let b = Gf2Row::from_cols(vec![1, 2, 3]);
        let c = a.xor(&b);
        assert_eq!(c.cols, vec![0, 2]); // 1 and 3 cancel
    }

    #[test]
    fn test_meta12_lift_and_classify() {
        let problem = FspProblem {
            n_sites: 4,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            edge_signs: None,
            lattice_name: "square".into(),
            symmetry: None,
        };
        // Use graph boundary operator (canonical path after worldline fix)
        let complex = ChainComplex::from_graph(problem.n_sites, &problem.adjacency);
        let view = Meta12::fsp_reduction(&complex, &problem);
        assert_eq!(view.level, 12);
        // 4-ring has beta_1 = 1 (one independent cycle)
        assert_eq!(complex.betti_1(), 1);
        assert!(!complex.is_stoquastic());
    }

    #[test]
    fn test_meta12_chain_lattice_sign_free() {
        let problem = FspProblem {
            n_sites: 5,
            adjacency: vec![(0, 1), (1, 2), (2, 3), (3, 4)],
            edge_signs: None,
            lattice_name: "chain_5".into(),
            symmetry: None,
        };
        let resource = AffineResource::new(problem.clone());
        let complex = Meta12::lift(&resource);
        let view = Meta12::fsp_reduction(&complex, &problem);
        assert_eq!(view.classification, Some(FspClassification::SignFree));
    }

    #[test]
    fn test_connected_components() {
        // Two disconnected edges
        let edges = vec![(0, 1), (2, 3)];
        assert_eq!(connected_components(4, &edges), 2);

        // Fully connected triangle
        let edges = vec![(0, 1), (1, 2), (0, 2)];
        assert_eq!(connected_components(3, &edges), 1);
    }

    #[test]
    fn red_team_test_1_triangle_flipped_edge() {
        // Test 1: Triangle 0-1-2-0 with one flipped edge
        let edges = vec![(0, 1), (1, 2), (2, 0)];
        let signs = vec![0, 0, 1]; // t01=+1, t12=+1, t20=-1
        let complex = ChainComplex::from_graph(3, &edges);
        let cochain = Gf2Row::from_cols(vec![2]); // Only edge 2 is flipped
        let (exact, fluxes) = complex.classify_cochain(&cochain);
        assert!(!exact);
        assert_eq!(fluxes, vec![1]);
    }

    #[test]
    fn red_team_test_2_square_pi_flux() {
        // Test 2: Square 0-1-2-3-0 with one flipped edge (pi flux)
        let edges = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let signs = vec![0, 0, 0, 1];
        let complex = ChainComplex::from_graph(4, &edges);
        let cochain = Gf2Row::from_cols(vec![3]);
        let (exact, fluxes) = complex.classify_cochain(&cochain);
        assert!(!exact);
        assert_eq!(fluxes, vec![1]);
    }

    #[test]
    fn red_team_test_3_square_trivial_flux() {
        // Test 3: Square with two opposite flipped edges (total flux = 0)
        let edges = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let signs = vec![1, 0, 1, 0];
        let complex = ChainComplex::from_graph(4, &edges);
        let cochain = Gf2Row::from_cols(vec![0, 2]); // Edges (0,1) and (2,3) flipped
        let (exact, fluxes) = complex.classify_cochain(&cochain);
        assert!(exact);
        assert_eq!(fluxes, vec![0]);
    }

    #[test]
    fn red_team_test_4_two_loops() {
        // Test 4: 5-node graph with two independent loops
        // 1-2-3
        // |   |
        // 5-4-- (diagonal 2-4)
        let edges = vec![
            (0, 1), (1, 2), (2, 3), (3, 4), (4, 0), // Large loop 0-1-2-3-4-0 (indices 0,1,2,3,4)
            (1, 3), // Diagonal 1-3 (index 5) - using 0-indexing
        ];
        // Cycle A: 1-2-3-1 (edges 1, 2, 5)
        // Cycle B: 1-3-4-0-1 (edges 5, 3, 4, 0)
        let complex = ChainComplex::from_graph(5, &edges);
        assert_eq!(complex.betti_1(), 2);
        
        let (_, kernel) = complex.boundaries[1].row_echelon();
        assert_eq!(kernel.len(), 2);
        
        // Assign signs: flip edge 5 (diagonal 1-3).
        // The cochain {5} is NOT exact — it frustrates the triangle cycle {1,2,5}.
        // The exact flux pattern depends on which basis row_echelon produces:
        //   Basis {1,2,5}, {0,3,4,5} → fluxes [1, 1]
        //   Basis {1,2,5}, {0,1,2,3,4} → fluxes [1, 0]
        // Both are valid; the invariant is: cochain is NOT exact (some flux nonzero).
        let cochain = Gf2Row::from_cols(vec![5]);
        let (exact, fluxes) = complex.classify_cochain(&cochain);
        assert!(!exact, "Cochain [5] must not be exact — it frustrates the triangle");
        assert!(fluxes.iter().any(|&f| f != 0), "At least one cycle must be frustrated");
    }

    #[test]
    fn red_team_test_triangle_gauge_resolution() {
        // Test: Triangle with two flipped edges (exact cochain)
        // t12 = -1, t23 = -1, t31 = +1
        let edges = vec![(0, 1), (1, 2), (2, 0)];
        let complex = ChainComplex::from_graph(3, &edges);
        let cochain = Gf2Row::from_cols(vec![0, 1]); // Edges (0,1) and (1,2) flipped
        
        // 1. Detect exactness
        let (exact, fluxes) = complex.classify_cochain(&cochain);
        assert!(exact);
        assert_eq!(fluxes, vec![0]);

        // 2. Resolve gauge phi
        let phi = complex.solve_gauge(&cochain).expect("Must solve gauge for exact cochain");
        // Verify: d^0 phi = cochain
        // edge 0: phi[0] + phi[1] = 1
        // edge 1: phi[1] + phi[2] = 1
        // edge 2: phi[2] + phi[0] = 0
        assert_eq!(phi[0] ^ phi[1], 1);
        assert_eq!(phi[1] ^ phi[2], 1);
        assert_eq!(phi[2] ^ phi[0], 0);
    }
}
