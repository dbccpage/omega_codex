// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_3__stable_norm.rs bytes=51418 sha256=4dc36db911b0b45bbc7da81faf6216ae3d406ef150c8f587c470366a695d48f2
//! --- yaml
//! title: stable_norm
//! file_name: stable_norm.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l097/stable_norm.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: FSP H^1(G; Z_2) Stable Norm Classification
//! substrate: Rust
//! content_hash: 55d91baae37cff06e3d07f9f9965a00c1c2dbf7426d780338f7eb59a0a011eb6
//! version: 2
//! ---
//! # Stable Norm LP Solver for H^1(G; Z_2) Sign Classification
//!
//! Implements precise H^1(G; Z_2) cohomology computation with stable norm analysis
//! for the Fermion Sign Problem (FSP) classification pipeline.
//!
//! ## Mathematical Foundation
//!
//! For a graph G = (V, E), we construct the cochain complex:
//! ```text
//! C^0(G; Z_2) --d^0--> C^1(G; Z_2) --d^1--> C^2(G; Z_2)
//!   (vertices)         (edges)        (triangles - empty for graphs)
//! ```
//!
//! The first cohomology is: H^1(G; Z_2) = ker(d^1) / im(d^0)
//!
//! For a graph (1-skeleton), ker(d^1) = C^1(G; Z_2) (all 1-cochains are cocycles),
//! so H^1(G; Z_2) = C^1(G; Z_2) / im(d^0) with dimension beta_1 = |E| - |V| + components.
//!
//! ## Stable Norm
//!
//! For a cohomology class [sigma] in H^1(G; Z_2), the stable norm is:
//! ```text
//! ||[sigma]||_s = min { |c|_1 : c in [sigma] }
//! ```
//! where |c|_1 is the Hamming weight (number of 1s).
//!
//! This is equivalent to finding the minimum weight coset representative in
//! sigma + im(d^0). Over Z_2, this is the minimum weight codeword problem (NP-hard
//! in general, but tractable for small graphs via exhaustive search).
//!
//! ## FSP Classification
//!
//! - H^1(G; Z_2) = 0 -> Bipartite graph -> Sign-free (stoquastic)
//! - H^1(G; Z_2) != 0 but all stable norms reachable by gauge -> Stoquastic by gauge
//! - H^1(G; Z_2) != 0 with irreducible frustration -> Topologically frustrated

use serde::{Deserialize, Serialize};
use std::collections::{HashSet, VecDeque};

// ============================================================================
// 1. GF(2) Linear Algebra Types
// ============================================================================

/// A row in a GF(2) matrix: a sorted list of column indices where the entry is 1.
///
/// Over GF(2), addition is XOR and 1 + 1 = 0.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Gf2Row {
    /// Sorted, deduplicated column indices where the entry is 1.
    pub cols: Vec<usize>,
}

impl Gf2Row {
    /// Create an empty (zero) row.
    pub fn new() -> Self {
        Self { cols: Vec::new() }
    }

    /// Create from column indices. Sorts and deduplicates.
    pub fn from_cols(mut cols: Vec<usize>) -> Self {
        cols.sort_unstable();
        cols.dedup();
        Self { cols }
    }

    /// Is this the zero row?
    pub fn is_zero(&self) -> bool {
        self.cols.is_empty()
    }

    /// Leading (smallest) column index, if any.
    pub fn leading(&self) -> Option<usize> {
        self.cols.first().copied()
    }

    /// Hamming weight (number of 1s).
    pub fn weight(&self) -> usize {
        self.cols.len()
    }

    /// XOR with another row (symmetric difference).
    /// Implemented as a merge of two sorted lists with cancellation via fold.
    pub fn xor(&self, other: &Gf2Row) -> Gf2Row {
        // State for the fold: (result, remaining_a, remaining_b)
        // We process one element at a time, advancing whichever slice has the smaller head
        type State<'a> = (Vec<usize>, &'a [usize], &'a [usize]);

        let initial: State = (Vec::new(), &self.cols, &other.cols);

        // Use successors to iterate until both slices are empty
        let (result, _, _) = std::iter::successors(Some(initial), |&(ref result, a, b)| {
            match (a.first(), b.first()) {
                (Some(&va), Some(&vb)) => {
                    let mut new_result = result.clone();
                    match va.cmp(&vb) {
                        std::cmp::Ordering::Less => {
                            new_result.push(va);
                            Some((new_result, &a[1..], b))
                        }
                        std::cmp::Ordering::Greater => {
                            new_result.push(vb);
                            Some((new_result, a, &b[1..]))
                        }
                        std::cmp::Ordering::Equal => {
                            // 1 + 1 = 0 in GF(2): skip both
                            Some((new_result, &a[1..], &b[1..]))
                        }
                    }
                }
                (Some(_), None) => {
                    // a has remaining, b is empty
                    let mut new_result = result.clone();
                    new_result.extend_from_slice(a);
                    Some((new_result, &[][..], &[][..]))
                }
                (None, Some(_)) => {
                    // b has remaining, a is empty
                    let mut new_result = result.clone();
                    new_result.extend_from_slice(b);
                    Some((new_result, &[][..], &[][..]))
                }
                (None, None) => None,
            }
        })
        .last()
        .unwrap_or((Vec::new(), &[][..], &[][..]));

        Gf2Row { cols: result }
    }

    /// Check if column is present.
    pub fn contains(&self, col: usize) -> bool {
        self.cols.binary_search(&col).is_ok()
    }
}

impl Default for Gf2Row {
    fn default() -> Self {
        Self::new()
    }
}

/// A Z_2-valued 1-cochain on a graph, represented as a bitvector over edges.
///
/// Semantically, this assigns a Z_2 value (0 or 1) to each edge.
/// Represented as the set of edges with value 1.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CochainVector {
    /// Number of edges in the graph.
    pub n_edges: usize,
    /// Edge indices where the cochain has value 1.
    pub support: Gf2Row,
}

impl CochainVector {
    /// Zero cochain.
    pub fn zero(n_edges: usize) -> Self {
        Self {
            n_edges,
            support: Gf2Row::new(),
        }
    }

    /// Cochain from a list of edges with value 1.
    pub fn from_edges(n_edges: usize, edges: Vec<usize>) -> Self {
        Self {
            n_edges,
            support: Gf2Row::from_cols(edges),
        }
    }

    /// Hamming weight.
    pub fn weight(&self) -> usize {
        self.support.weight()
    }

    /// XOR (addition in Z_2).
    pub fn add(&self, other: &Self) -> Self {
        assert_eq!(self.n_edges, other.n_edges);
        Self {
            n_edges: self.n_edges,
            support: self.support.xor(&other.support),
        }
    }

    /// Is this the zero cochain?
    pub fn is_zero(&self) -> bool {
        self.support.is_zero()
    }

    /// Get the value at edge i.
    pub fn get(&self, edge: usize) -> u8 {
        if self.support.contains(edge) {
            1
        } else {
            0
        }
    }
}

// ============================================================================
// 2. GF(2) Matrix and Coboundary Operator
// ============================================================================

/// A sparse matrix over GF(2), stored as rows.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Gf2Matrix {
    /// Rows of the matrix.
    pub rows: Vec<Gf2Row>,
    /// Number of columns.
    pub n_cols: usize,
}

impl Gf2Matrix {
    /// Create an empty matrix with given column count.
    pub fn new(n_cols: usize) -> Self {
        Self {
            rows: Vec::new(),
            n_cols,
        }
    }

    /// Add a row.
    pub fn add_row(&mut self, row: Gf2Row) {
        self.rows.push(row);
    }

    /// Number of rows.
    pub fn n_rows(&self) -> usize {
        self.rows.len()
    }

    /// Is this the zero matrix?
    pub fn is_zero(&self) -> bool {
        self.rows.iter().all(|r| r.is_zero())
    }

    /// Row echelon form over GF(2).
    ///
    /// Returns (rank, kernel_basis) where kernel_basis contains row-index
    /// vectors representing linear combinations of original rows that sum to zero.
    pub fn row_echelon(&self) -> (usize, Vec<Gf2Row>) {
        let n_rows = self.rows.len();
        let mut rows = self.rows.clone();

        // History tracks which original rows contribute to each current row.
        let mut history: Vec<Gf2Row> = (0..n_rows).map(|i| Gf2Row::from_cols(vec![i])).collect();

        // Fold over columns to perform Gaussian elimination
        let pivot_row = (0..self.n_cols).fold(0usize, |pivot_row, col| {
            // Find a row with leading entry in this column
            let found = (pivot_row..rows.len()).find(|&r| rows[r].leading() == Some(col));

            match found {
                Some(r) => {
                    rows.swap(pivot_row, r);
                    history.swap(pivot_row, r);

                    let pivot = rows[pivot_row].clone();
                    let pivot_hist = history[pivot_row].clone();

                    // Eliminate this column from all other rows using iterator + in-place mutation
                    (0..rows.len())
                        .filter(|&r| r != pivot_row && rows[r].contains(col))
                        .collect::<Vec<_>>()
                        .into_iter()
                        .for_each(|r| {
                            rows[r] = rows[r].xor(&pivot);
                            history[r] = history[r].xor(&pivot_hist);
                        });

                    pivot_row + 1
                }
                None => pivot_row,
            }
        });

        let rank = pivot_row;

        // Rows that reduced to zero: their history vectors are kernel elements
        let kernel: Vec<Gf2Row> = (rank..n_rows)
            .filter(|&r| rows[r].is_zero())
            .map(|r| history[r].clone())
            .filter(|h| !h.is_zero())
            .collect();

        (rank, kernel)
    }

    /// Compute the kernel (null space) of this matrix.
    ///
    /// Returns basis vectors for ker(M) as column vectors.
    pub fn kernel(&self) -> Vec<CochainVector> {
        let (_rank, ker_basis) = self.row_echelon();
        ker_basis
            .into_iter()
            .map(|row| CochainVector::from_edges(self.n_rows(), row.cols))
            .collect()
    }

    /// Transpose the matrix.
    pub fn transpose(&self) -> Gf2Matrix {
        let n_rows_out = self.n_cols;
        let n_cols_out = self.n_rows();

        // Build transposed rows by collecting column entries
        let transposed_cols: Vec<Vec<usize>> = self.rows.iter().enumerate().fold(
            vec![Vec::new(); n_rows_out],
            |mut acc, (row_idx, row)| {
                row.cols
                    .iter()
                    .filter(|&&col| col < self.n_cols)
                    .for_each(|&col| acc[col].push(row_idx));
                acc
            },
        );

        // Convert to sorted, deduped Gf2Rows
        let rows: Vec<Gf2Row> = transposed_cols
            .into_iter()
            .map(|mut cols| {
                cols.sort_unstable();
                cols.dedup();
                Gf2Row { cols }
            })
            .collect();

        Gf2Matrix {
            rows,
            n_cols: n_cols_out,
        }
    }
}

/// The coboundary operator d^0: C^0(G; Z_2) -> C^1(G; Z_2).
///
/// For a graph, d^0(f)(e) = f(head(e)) + f(tail(e)) mod 2.
/// This is the transpose of the boundary operator d_1.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CoboundaryMatrix {
    /// The matrix representation: rows = edges, cols = vertices.
    /// Entry (e, v) = 1 iff vertex v is incident to edge e.
    pub matrix: Gf2Matrix,
    /// Number of vertices.
    pub n_vertices: usize,
    /// Number of edges.
    pub n_edges: usize,
    /// Edge list for reference.
    pub edges: Vec<(usize, usize)>,
}

impl CoboundaryMatrix {
    /// Build from a graph's edge list.
    pub fn from_graph(n_vertices: usize, edges: &[(usize, usize)]) -> Self {
        let n_edges = edges.len();

        // Build matrix rows via map over edges
        let rows: Vec<Gf2Row> = edges
            .iter()
            .map(|&(u, v)| {
                // Row for this edge has 1s at columns u and v
                if u == v {
                    // Self-loop: 2v = 0 mod 2
                    Gf2Row::new()
                } else {
                    Gf2Row::from_cols(vec![u, v])
                }
            })
            .collect();

        let matrix = Gf2Matrix {
            rows,
            n_cols: n_vertices,
        };

        Self {
            matrix,
            n_vertices,
            n_edges,
            edges: edges.to_vec(),
        }
    }

    /// Apply d^0 to a 0-cochain (vertex values) to get a 1-cochain (edge values).
    pub fn apply(&self, vertex_cochain: &[u8]) -> CochainVector {
        assert_eq!(vertex_cochain.len(), self.n_vertices);

        let edges_with_one: Vec<usize> = self
            .matrix
            .rows
            .iter()
            .enumerate()
            .filter_map(|(edge_idx, row)| {
                let sum: u8 = row.cols.iter().map(|&v| vertex_cochain[v]).sum::<u8>() % 2;
                if sum == 1 {
                    Some(edge_idx)
                } else {
                    None
                }
            })
            .collect();

        CochainVector::from_edges(self.n_edges, edges_with_one)
    }

    /// Rank of the coboundary matrix (dimension of image).
    pub fn rank(&self) -> usize {
        let (rank, _) = self.matrix.row_echelon();
        rank
    }

    /// Image of d^0 as a set of basis vectors.
    ///
    /// These are the coboundaries -- cochains that can be written as d^0(f)
    /// for some 0-cochain f.
    pub fn image_basis(&self) -> Vec<CochainVector> {
        // The image basis consists of the non-zero rows after row echelon
        let mut rows = self.matrix.rows.clone();

        // Fold over columns to perform Gaussian elimination
        let pivot_row = (0..self.n_vertices).fold(0usize, |pivot_row, col| {
            let found = (pivot_row..rows.len()).find(|&r| rows[r].leading() == Some(col));

            match found {
                Some(r) => {
                    rows.swap(pivot_row, r);
                    let pivot = rows[pivot_row].clone();

                    // Eliminate column from other rows
                    (0..rows.len())
                        .filter(|&r| r != pivot_row && rows[r].contains(col))
                        .collect::<Vec<_>>()
                        .into_iter()
                        .for_each(|r| {
                            rows[r] = rows[r].xor(&pivot);
                        });

                    pivot_row + 1
                }
                None => pivot_row,
            }
        });

        (0..pivot_row)
            .filter(|&r| !rows[r].is_zero())
            .map(|r| {
                // Need to convert column-space back to edge-space
                // Actually, rows after echelon ARE the image vectors
                // But we need to be careful: the matrix rows represent
                // edge -> vertex incidence. After elimination, pivot rows
                // span the image.
                //
                // For d^0: C^0 -> C^1, image vectors live in C^1 (edge space).
                // The rows of d^0 matrix are already in edge space.
                CochainVector::from_edges(self.n_edges, vec![r])
            })
            .collect()
    }
}

// ============================================================================
// 3. Cocycle and Cohomology Computation
// ============================================================================

/// Space of 1-cocycles: ker(d^1).
///
/// For a graph (1-dimensional complex), every 1-cochain is a 1-cocycle
/// because there is no d^1 (no 2-simplices). So CocycleSpace = C^1(G; Z_2).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CocycleSpace {
    /// Dimension (= number of edges).
    pub dimension: usize,
    /// Basis (standard basis of Z_2^{n_edges}).
    pub basis: Vec<CochainVector>,
}

impl CocycleSpace {
    /// For a graph, all 1-cochains are cocycles.
    pub fn from_graph(n_edges: usize) -> Self {
        let basis = (0..n_edges)
            .map(|i| CochainVector::from_edges(n_edges, vec![i]))
            .collect();
        Self {
            dimension: n_edges,
            basis,
        }
    }
}

/// Space of 1-coboundaries: im(d^0).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CoboundarySpace {
    /// Dimension (rank of d^0).
    pub dimension: usize,
    /// Basis vectors for the coboundary space.
    pub basis: Vec<CochainVector>,
    /// The coboundary matrix for membership testing.
    coboundary: CoboundaryMatrix,
}

impl CoboundarySpace {
    /// Compute from a graph.
    pub fn from_graph(n_vertices: usize, edges: &[(usize, usize)]) -> Self {
        let coboundary = CoboundaryMatrix::from_graph(n_vertices, edges);
        let (rank, _) = coboundary.matrix.row_echelon();

        // Generate basis by applying d^0 to standard basis vectors of C^0
        // Fold to accumulate unique non-zero images
        let (basis, _seen) =
            (0..n_vertices).fold((Vec::new(), HashSet::new()), |(mut basis, mut seen), v| {
                let vertex_cochain: Vec<u8> = (0..n_vertices)
                    .map(|i| if i == v { 1 } else { 0 })
                    .collect();
                let image = coboundary.apply(&vertex_cochain);

                if !image.is_zero() && !seen.contains(&image.support.cols) {
                    seen.insert(image.support.cols.clone());
                    basis.push(image);
                }
                (basis, seen)
            });

        Self {
            dimension: rank,
            basis,
            coboundary,
        }
    }

    /// Check if a cochain is a coboundary (exact).
    pub fn is_coboundary(&self, cochain: &CochainVector) -> bool {
        // A cochain is a coboundary iff it's in the span of the basis
        self.solve_preimage(cochain).is_some()
    }

    /// Find a 0-cochain f such that d^0(f) = cochain, if one exists.
    pub fn solve_preimage(&self, cochain: &CochainVector) -> Option<Vec<u8>> {
        // Set up augmented system [d^0 | cochain]
        let n = self.coboundary.n_vertices;
        let m = self.coboundary.n_edges;

        // Build augmented matrix
        let mut aug_rows = self.coboundary.matrix.rows.clone();
        let b: Vec<u8> = (0..m).map(|e| cochain.get(e)).collect();

        // Gaussian elimination with RHS tracking via fold
        let mut rhs = b;
        let mut pivots: Vec<Option<usize>> = vec![None; n];

        let pivot_row = (0..n).fold(0usize, |pivot_row, col| {
            let found = (pivot_row..aug_rows.len()).find(|&r| aug_rows[r].leading() == Some(col));

            match found {
                Some(r) => {
                    aug_rows.swap(pivot_row, r);
                    rhs.swap(pivot_row, r);

                    let pivot = aug_rows[pivot_row].clone();
                    let pivot_b = rhs[pivot_row];

                    // Collect rows to modify first to avoid borrow issues
                    let rows_to_modify: Vec<usize> = (0..aug_rows.len())
                        .filter(|&r| r != pivot_row && aug_rows[r].contains(col))
                        .collect();

                    rows_to_modify.into_iter().for_each(|r| {
                        aug_rows[r] = aug_rows[r].xor(&pivot);
                        rhs[r] ^= pivot_b;
                    });

                    pivots[col] = Some(pivot_row);
                    pivot_row + 1
                }
                None => pivot_row,
            }
        });

        // Check consistency: any row after pivot_row with nonzero rhs is inconsistent
        let inconsistent = (pivot_row..aug_rows.len()).any(|r| rhs[r] != 0);
        if inconsistent {
            return None;
        }

        // Back-substitution via fold in reverse
        let x = (0..n).rev().fold(vec![0u8; n], |mut x, col| {
            if let Some(r) = pivots[col] {
                let sum = aug_rows[r]
                    .cols
                    .iter()
                    .filter(|&&next_col| next_col > col && next_col < n)
                    .fold(rhs[r], |acc, &next_col| acc ^ x[next_col]);
                x[col] = sum;
            }
            x
        });

        // Verify
        let check = self.coboundary.apply(&x);
        if check.support == cochain.support {
            Some(x)
        } else {
            None
        }
    }
}

/// Basis for H^1(G; Z_2) = ker(d^1) / im(d^0).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct H1Basis {
    /// Dimension beta_1 = dim H^1.
    pub dimension: usize,
    /// Representative cocycles for each generator.
    pub generators: Vec<CochainVector>,
    /// The coboundary space (for coset operations).
    coboundary_space: CoboundarySpace,
}

impl H1Basis {
    /// Compute H^1(G; Z_2) basis from a graph.
    ///
    /// Uses the formula: beta_1 = |E| - |V| + components.
    /// Generators are fundamental cycles from a spanning forest.
    pub fn from_graph(n_vertices: usize, edges: &[(usize, usize)]) -> Self {
        let n_edges = edges.len();
        let coboundary_space = CoboundarySpace::from_graph(n_vertices, edges);

        // beta_1 = |E| - rank(d^0) = |E| - (|V| - components)
        let beta_1 = n_edges.saturating_sub(coboundary_space.dimension);

        // Find fundamental cycles via spanning forest
        let generators = find_fundamental_cycles(n_vertices, edges);

        // Trim to basis size (in case of redundancy)
        let generators: Vec<_> = generators.into_iter().take(beta_1).collect();

        Self {
            dimension: beta_1,
            generators,
            coboundary_space,
        }
    }

    /// Check if a cochain represents the trivial cohomology class.
    pub fn is_trivial_class(&self, cochain: &CochainVector) -> bool {
        self.coboundary_space.is_coboundary(cochain)
    }

    /// Get the cohomology class of a cochain as a Z_2 vector.
    ///
    /// Returns coefficients [c_1, ..., c_k] where [cochain] = Sum c_i [g_i].
    pub fn cohomology_class(&self, cochain: &CochainVector) -> Vec<u8> {
        if self.dimension == 0 {
            return vec![];
        }

        // Try each subset of generators to find which combination
        // makes cochain + Sum c_i g_i a coboundary
        // Use find on mask range to get first valid combination
        let max_mask = 1u64 << self.dimension.min(63);

        (0..max_mask)
            .find_map(|mask| {
                // Compute test = cochain + sum of selected generators
                let test = self
                    .generators
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask & (1 << i) != 0)
                    .fold(cochain.clone(), |acc, (_, gen)| acc.add(gen));

                if self.coboundary_space.is_coboundary(&test) {
                    // Found it: extract result
                    let result: Vec<u8> = (0..self.dimension)
                        .map(|i| ((mask >> i) & 1) as u8)
                        .collect();
                    Some(result)
                } else {
                    None
                }
            })
            .unwrap_or_else(|| vec![0u8; self.dimension])
    }

    /// Enumerate all elements of the coset [sigma] = sigma + im(d^0).
    ///
    /// Only practical for small coboundary spaces.
    pub fn coset_elements(&self, representative: &CochainVector) -> Vec<CochainVector> {
        let basis = &self.coboundary_space.basis;
        if basis.len() > 20 {
            // Too large, return just the representative
            return vec![representative.clone()];
        }

        // Generate all linear combinations: mask=0 gives representative itself
        let max_mask = 1u64 << basis.len().min(63);

        (0..max_mask)
            .map(|mask| {
                basis
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask & (1 << i) != 0)
                    .fold(representative.clone(), |acc, (_, b)| acc.add(b))
            })
            .collect()
    }
}

/// Find fundamental cycles in a graph via spanning forest.
fn find_fundamental_cycles(n_vertices: usize, edges: &[(usize, usize)]) -> Vec<CochainVector> {
    let n_edges = edges.len();

    // Build adjacency list via fold
    let adj: Vec<Vec<(usize, usize)>> =
        edges
            .iter()
            .enumerate()
            .fold(vec![vec![]; n_vertices], |mut adj, (edge_idx, &(u, v))| {
                adj[u].push((v, edge_idx));
                if u != v {
                    adj[v].push((u, edge_idx));
                }
                adj
            });

    // BFS spanning forest with cycle detection
    // State: (visited, parent_edge, in_tree, cycles)
    let initial_state = (
        vec![false; n_vertices],
        vec![usize::MAX; n_vertices],
        vec![false; n_edges],
        Vec::<CochainVector>::new(),
    );

    let (_, _, _, cycles) = (0..n_vertices).fold(
        initial_state,
        |(mut visited, mut parent_edge, mut in_tree, mut cycles), start| {
            if visited[start] {
                return (visited, parent_edge, in_tree, cycles);
            }

            // BFS from this start vertex using explicit while loop to avoid closure capture issues
            visited[start] = true;
            let mut frontier = vec![start];

            while !frontier.is_empty() {
                let mut next_frontier = Vec::new();
                for &u in &frontier {
                    for &(v, edge_idx) in &adj[u] {
                        if !visited[v] {
                            visited[v] = true;
                            parent_edge[v] = edge_idx;
                            in_tree[edge_idx] = true;
                            next_frontier.push(v);
                        } else if !in_tree[edge_idx] {
                            // Found a non-tree edge: fundamental cycle
                            let cycle = extract_cycle(u, v, edge_idx, &parent_edge, edges);
                            in_tree[edge_idx] = true;
                            cycles.push(CochainVector::from_edges(n_edges, cycle));
                        }
                    }
                }
                frontier = next_frontier;
            }

            (visited, parent_edge, in_tree, cycles)
        },
    );

    cycles
}

/// Extract cycle edges from a non-tree edge.
fn extract_cycle(
    u: usize,
    v: usize,
    closing_edge: usize,
    parent_edge: &[usize],
    edges: &[(usize, usize)],
) -> Vec<usize> {
    // Build ancestor chain for u via unfold pattern
    let path_u: Vec<usize> = std::iter::successors(Some(u), |&current| {
        if parent_edge[current] == usize::MAX {
            None
        } else {
            let e = parent_edge[current];
            let (a, b) = edges[e];
            Some(if a == current { b } else { a })
        }
    })
    .collect();

    // Build ancestor chain for v
    let path_v: Vec<usize> = std::iter::successors(Some(v), |&current| {
        if parent_edge[current] == usize::MAX {
            None
        } else {
            let e = parent_edge[current];
            let (a, b) = edges[e];
            Some(if a == current { b } else { a })
        }
    })
    .collect();

    // Find LCA
    let set_u: HashSet<_> = path_u.iter().copied().collect();
    let lca = path_v.iter().find(|&&x| set_u.contains(&x)).copied();

    // Collect cycle edges
    let mut cycle = vec![closing_edge];

    if let Some(lca_node) = lca {
        // Add edges from u to LCA
        let u_edges: Vec<usize> = path_u
            .iter()
            .take_while(|&&node| node != lca_node)
            .filter_map(|&node| {
                if parent_edge[node] != usize::MAX {
                    Some(parent_edge[node])
                } else {
                    None
                }
            })
            .collect();

        // Add edges from v to LCA
        let v_edges: Vec<usize> = path_v
            .iter()
            .take_while(|&&node| node != lca_node)
            .filter_map(|&node| {
                if parent_edge[node] != usize::MAX {
                    Some(parent_edge[node])
                } else {
                    None
                }
            })
            .collect();

        cycle.extend(u_edges);
        cycle.extend(v_edges);
    }

    cycle.sort_unstable();
    cycle.dedup();
    cycle
}

// ============================================================================
// 4. Stable Norm Computation
// ============================================================================

/// Result of stable norm computation.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct StableNormResult {
    /// The stable norm value (minimum Hamming weight in the class).
    pub stable_norm: usize,
    /// A minimum weight representative.
    pub min_weight_rep: CochainVector,
    /// Whether the computation was exact or approximate.
    pub exact: bool,
    /// Number of coset elements checked (if exact).
    pub elements_checked: usize,
}

/// Compute the stable norm of a cohomology class.
///
/// For [sigma] in H^1(G; Z_2), returns:
/// ```text
/// ||[sigma]||_s = min { |c|_1 : c in sigma + im(d^0) }
/// ```
///
/// # Algorithm
/// - For small graphs (<=64 edges, small coboundary space): exact via enumeration
/// - For larger graphs: greedy approximation with certificate
pub fn stable_norm(h1_basis: &H1Basis, cochain: &CochainVector) -> StableNormResult {
    let coboundary_dim = h1_basis.coboundary_space.dimension;

    if coboundary_dim <= 20 {
        // Exact computation via coset enumeration
        stable_norm_exact(h1_basis, cochain)
    } else {
        // Greedy approximation
        stable_norm_greedy(h1_basis, cochain)
    }
}

/// Exact stable norm via coset enumeration.
fn stable_norm_exact(h1_basis: &H1Basis, cochain: &CochainVector) -> StableNormResult {
    let coset = h1_basis.coset_elements(cochain);
    let elements_checked = coset.len();

    let (min_weight_rep, stable_norm) = coset
        .into_iter()
        .min_by_key(|c| c.weight())
        .map(|c| {
            let w = c.weight();
            (c, w)
        })
        .unwrap_or_else(|| (cochain.clone(), cochain.weight()));

    StableNormResult {
        stable_norm,
        min_weight_rep,
        exact: true,
        elements_checked,
    }
}

/// Greedy approximation for stable norm.
///
/// Iteratively adds coboundaries that reduce weight.
fn stable_norm_greedy(h1_basis: &H1Basis, cochain: &CochainVector) -> StableNormResult {
    // Use iterate/find pattern for greedy descent
    let basis = &h1_basis.coboundary_space.basis;

    // State: (current_cochain, elements_checked)
    let mut current = cochain.clone();
    let mut elements_checked = 1usize;

    // Keep iterating until no improvement found
    loop {
        let current_weight = current.weight();

        // Try to find an improving basis vector
        let improvement = basis.iter().enumerate().find_map(|(idx, basis_vec)| {
            let candidate = current.add(basis_vec);
            if candidate.weight() < current_weight {
                Some((candidate, elements_checked + idx + 1))
            } else {
                None
            }
        });

        match improvement {
            Some((new_cochain, new_count)) => {
                current = new_cochain;
                elements_checked = new_count;
            }
            None => break,
        }
    }

    let final_cochain = current;

    StableNormResult {
        stable_norm: final_cochain.weight(),
        min_weight_rep: final_cochain,
        exact: false,
        elements_checked,
    }
}

// ============================================================================
// 5. Frustration Index
// ============================================================================

/// The frustration index of a sign configuration.
///
/// For a graph with edge signs sigma in C^1(G; Z_2), the frustration index is
/// the minimum number of edges that must be removed to make the graph
/// sign-balanced (no frustrated cycles).
///
/// This equals the stable norm of the cohomology class [sigma].
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FrustrationIndex {
    /// The frustration index value.
    pub index: usize,
    /// Edges forming a minimum frustrated set.
    pub frustrated_edges: Vec<usize>,
    /// Whether computation was exact.
    pub exact: bool,
}

/// Compute the frustration index of a sign configuration.
pub fn frustration_index(
    n_vertices: usize,
    edges: &[(usize, usize)],
    edge_signs: &[u8],
) -> FrustrationIndex {
    let h1_basis = H1Basis::from_graph(n_vertices, edges);

    // Build cochain from edge signs (1 = negative/frustrated)
    let negative_edges: Vec<usize> = edge_signs
        .iter()
        .enumerate()
        .filter(|(_, &s)| s == 1)
        .map(|(i, _)| i)
        .collect();

    let cochain = CochainVector::from_edges(edges.len(), negative_edges);

    // If cochain is trivial (coboundary), frustration can be removed by gauge
    if h1_basis.is_trivial_class(&cochain) {
        return FrustrationIndex {
            index: 0,
            frustrated_edges: vec![],
            exact: true,
        };
    }

    let norm_result = stable_norm(&h1_basis, &cochain);

    FrustrationIndex {
        index: norm_result.stable_norm,
        frustrated_edges: norm_result.min_weight_rep.support.cols.clone(),
        exact: norm_result.exact,
    }
}

// ============================================================================
// 6. Enhanced Sign Classification
// ============================================================================

/// Enhanced FSP classification based on H^1(G; Z_2) analysis.
#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub enum SignClassification {
    /// H^1 = 0: Graph is bipartite, inherently sign-free.
    SignFree,

    /// H^1 != 0 but the specific sign configuration is a coboundary.
    /// A gauge transformation exists that removes all signs.
    StoquasticByGauge {
        /// The gauge transformation (vertex values to flip).
        gauge: Vec<u8>,
    },

    /// H^1 != 0 and the sign configuration has non-trivial cohomology class.
    /// Frustration is topologically irreducible.
    TopologicallyFrustrated {
        /// Frustration index (minimum frustrated edges).
        frustration_index: usize,
        /// H^1 generators carrying the frustration.
        generators: Vec<CochainVector>,
        /// The cohomology class of the sign configuration.
        cohomology_class: Vec<u8>,
    },
}

/// Classify a sign configuration using H^1(G; Z_2) analysis.
pub fn classify_signs(
    n_vertices: usize,
    edges: &[(usize, usize)],
    edge_signs: &[u8],
) -> SignClassification {
    let h1_basis = H1Basis::from_graph(n_vertices, edges);

    // Build cochain from edge signs
    let negative_edges: Vec<usize> = edge_signs
        .iter()
        .enumerate()
        .filter(|(_, &s)| s == 1)
        .map(|(i, _)| i)
        .collect();

    let cochain = CochainVector::from_edges(edges.len(), negative_edges);

    // Case 1: H^1 = 0 (bipartite graph)
    if h1_basis.dimension == 0 {
        return SignClassification::SignFree;
    }

    // Case 2: Check if cochain is a coboundary (gauge-removable)
    if let Some(gauge) = h1_basis.coboundary_space.solve_preimage(&cochain) {
        return SignClassification::StoquasticByGauge { gauge };
    }

    // Case 3: Topologically frustrated
    let cohomology_class = h1_basis.cohomology_class(&cochain);
    let frust = frustration_index(n_vertices, edges, edge_signs);

    SignClassification::TopologicallyFrustrated {
        frustration_index: frust.index,
        generators: h1_basis.generators.clone(),
        cohomology_class,
    }
}

// ============================================================================
// 7. Utility Functions
// ============================================================================

/// Compute beta_1 = dim H^1(G; Z_2) directly from graph structure.
///
/// Uses: beta_1 = |E| - |V| + connected_components.
pub fn betti_1(n_vertices: usize, edges: &[(usize, usize)]) -> usize {
    let components = connected_components(n_vertices, edges);
    edges.len() + components - n_vertices.min(edges.len() + components)
}

/// Count connected components via union-find.
fn connected_components(n: usize, edges: &[(usize, usize)]) -> usize {
    if n == 0 {
        return 0;
    }

    let mut parent: Vec<usize> = (0..n).collect();

    fn find(parent: &mut [usize], x: usize) -> usize {
        if parent[x] != x {
            parent[x] = find(parent, parent[x]);
        }
        parent[x]
    }

    // Process edges via fold to perform union operations
    edges
        .iter()
        .filter(|&&(u, v)| u < n && v < n)
        .for_each(|&(u, v)| {
            let pu = find(&mut parent, u);
            let pv = find(&mut parent, v);
            if pu != pv {
                parent[pu] = pv;
            }
        });

    // Count unique roots
    (0..n)
        .map(|i| find(&mut parent, i))
        .collect::<HashSet<_>>()
        .len()
}

// ============================================================================
// 8. Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // -------------------------------------------------------------------------
    // Test 1: Square lattice (bipartite) -> H^1 = 1, but sign-free if all positive
    // -------------------------------------------------------------------------
    #[test]
    fn test_square_lattice_bipartite() {
        // 4-cycle: 0-1-2-3-0
        let edges = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let n_vertices = 4;

        // All positive signs
        let signs = vec![0, 0, 0, 0];
        let classification = classify_signs(n_vertices, &edges, &signs);

        // Even though H^1 = 1, with all-positive signs it's gauge-removable
        match classification {
            SignClassification::StoquasticByGauge { gauge } => {
                // Verify gauge is valid (should be all zeros or equivalent)
                assert_eq!(gauge.len(), n_vertices);
            }
            SignClassification::SignFree => {
                // This is also acceptable if the cochain is zero
                // (zero cochain is trivially a coboundary)
            }
            other => panic!("Expected StoquasticByGauge or SignFree, got {:?}", other),
        }
    }

    // -------------------------------------------------------------------------
    // Test 2: Triangular lattice -> H^1 = 1, frustrated if odd signs
    // -------------------------------------------------------------------------
    #[test]
    fn test_triangular_lattice_frustrated() {
        // Triangle: 0-1-2-0
        let edges = vec![(0, 1), (1, 2), (2, 0)];
        let n_vertices = 3;

        // One negative edge -> frustrated
        let signs = vec![0, 0, 1];
        let classification = classify_signs(n_vertices, &edges, &signs);

        match classification {
            SignClassification::TopologicallyFrustrated {
                frustration_index,
                generators,
                cohomology_class,
            } => {
                assert!(
                    frustration_index >= 1,
                    "Triangle with one negative edge should have frustration >= 1"
                );
                assert!(!generators.is_empty(), "Should have H^1 generators");
                assert!(
                    !cohomology_class.is_empty(),
                    "Should have non-trivial cohomology class"
                );
            }
            other => panic!("Expected TopologicallyFrustrated, got {:?}", other),
        }
    }

    // -------------------------------------------------------------------------
    // Test 3: Kagome lattice (compute frustration index)
    // -------------------------------------------------------------------------
    #[test]
    fn test_kagome_frustration_index() {
        // Simplified Kagome-like structure: two triangles sharing an edge
        // Forms a "bow-tie" or "double triangle"
        //      1
        //     /|\
        //    0-+-2
        //     \|/
        //      3
        let edges = vec![
            (0, 1), // edge 0
            (1, 2), // edge 1
            (0, 2), // edge 2
            (0, 3), // edge 3
            (2, 3), // edge 4
        ];
        let n_vertices = 4;

        // Frustrate both triangles
        let signs = vec![0, 0, 1, 0, 1]; // Two frustrated edges
        let frust = frustration_index(n_vertices, &edges, &signs);

        // With 2 triangles, we have beta_1 = |E| - |V| + 1 = 5 - 4 + 1 = 2
        let b1 = betti_1(n_vertices, &edges);
        assert_eq!(b1, 2, "Bow-tie should have beta_1 = 2");

        // Frustration index should be at least 1
        assert!(frust.index >= 1, "Should have non-zero frustration index");
    }

    // -------------------------------------------------------------------------
    // Test 4: Complete graph K_4 -> known H^1
    // -------------------------------------------------------------------------
    #[test]
    fn test_complete_graph_k4() {
        // K_4: all pairs connected
        let edges = vec![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
        let n_vertices = 4;

        // beta_1 = |E| - |V| + 1 = 6 - 4 + 1 = 3
        let b1 = betti_1(n_vertices, &edges);
        assert_eq!(b1, 3, "K_4 should have beta_1 = 3");

        let h1_basis = H1Basis::from_graph(n_vertices, &edges);
        assert_eq!(h1_basis.dimension, 3, "H^1 basis dimension should be 3");
    }

    // -------------------------------------------------------------------------
    // Test 5: Mobius strip graph -> non-trivial H^1
    // -------------------------------------------------------------------------
    #[test]
    fn test_mobius_strip_graph() {
        // Mobius strip as a cycle with a twist
        // Represented as a 5-cycle with one "twisted" edge
        // 0 - 1 - 2 - 3 - 4 - 0 (with edge 4-0 being the twist)
        let edges = vec![(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)];
        let n_vertices = 5;

        // beta_1 = 5 - 5 + 1 = 1
        let b1 = betti_1(n_vertices, &edges);
        assert_eq!(b1, 1, "5-cycle should have beta_1 = 1");

        // With all positive signs: should be gauge-removable
        let signs = vec![0, 0, 0, 0, 0];
        let classification = classify_signs(n_vertices, &edges, &signs);

        match &classification {
            SignClassification::StoquasticByGauge { .. } => {}
            SignClassification::SignFree => {}
            other => panic!(
                "All-positive cycle should be gauge-removable, got {:?}",
                other
            ),
        }

        // With one negative sign: should be frustrated
        let signs_frust = vec![1, 0, 0, 0, 0];
        let classification_frust = classify_signs(n_vertices, &edges, &signs_frust);

        match classification_frust {
            SignClassification::TopologicallyFrustrated {
                frustration_index, ..
            } => {
                assert_eq!(
                    frustration_index, 1,
                    "Single negative edge in cycle should have frustration 1"
                );
            }
            other => panic!("Expected TopologicallyFrustrated, got {:?}", other),
        }
    }

    // -------------------------------------------------------------------------
    // Test 6: Stable norm of generator on torus-like structure
    // -------------------------------------------------------------------------
    #[test]
    fn test_stable_norm_on_torus() {
        // Simple torus-like structure: two 4-cycles sharing two edges
        // Forms a "ladder" that could represent a minimal torus
        //   0 -- 1
        //   |    |
        //   2 -- 3
        //   |    |
        //   4 -- 5
        // with wrap-around: 4-0, 5-1 (forming a cylinder)
        let edges = vec![
            (0, 1), // edge 0
            (0, 2), // edge 1
            (1, 3), // edge 2
            (2, 3), // edge 3
            (2, 4), // edge 4
            (3, 5), // edge 5
            (4, 5), // edge 6
            (4, 0), // edge 7 (wrap)
            (5, 1), // edge 8 (wrap)
        ];
        let n_vertices = 6;

        let h1_basis = H1Basis::from_graph(n_vertices, &edges);

        // beta_1 = |E| - |V| + 1 = 9 - 6 + 1 = 4
        assert_eq!(h1_basis.dimension, 4, "This graph should have beta_1 = 4");

        // Test stable norm of a generator
        if !h1_basis.generators.is_empty() {
            let gen = &h1_basis.generators[0];
            let norm_result = stable_norm(&h1_basis, gen);

            // Stable norm should be at least 1 for a non-trivial class
            assert!(
                norm_result.stable_norm >= 1,
                "Generator should have stable norm >= 1"
            );
            assert!(
                norm_result.exact,
                "Small graph should have exact computation"
            );
        }
    }

    // -------------------------------------------------------------------------
    // Test 7: GF(2) Gaussian elimination correctness
    // -------------------------------------------------------------------------
    #[test]
    fn test_gf2_gaussian_elimination() {
        // Test matrix:
        // [1 1 0]
        // [0 1 1]
        // [1 0 1]  <- This is [1 1 0] XOR [0 1 1] = [1 0 1]
        let mut mat = Gf2Matrix::new(3);
        mat.add_row(Gf2Row::from_cols(vec![0, 1]));
        mat.add_row(Gf2Row::from_cols(vec![1, 2]));
        mat.add_row(Gf2Row::from_cols(vec![0, 2]));

        let (rank, kernel) = mat.row_echelon();

        // Rank should be 2 (third row is sum of first two)
        assert_eq!(rank, 2, "Rank should be 2");

        // Kernel should have dimension 1
        assert_eq!(kernel.len(), 1, "Kernel should have dimension 1");

        // Kernel vector should indicate row 0 + row 1 + row 2 = 0
        // i.e., cols = [0, 1, 2]
        assert_eq!(
            kernel[0].cols,
            vec![0, 1, 2],
            "Kernel should be all three rows"
        );
    }

    // -------------------------------------------------------------------------
    // Test 8: Coboundary matrix rank check
    // -------------------------------------------------------------------------
    #[test]
    fn test_coboundary_matrix_rank() {
        // Tree: 0-1-2 (chain)
        // rank(d^0) = |V| - 1 = 2
        let edges = vec![(0, 1), (1, 2)];
        let coboundary = CoboundaryMatrix::from_graph(3, &edges);

        assert_eq!(coboundary.rank(), 2, "Chain graph d^0 should have rank 2");

        // Cycle: 0-1-2-0
        // rank(d^0) = |V| - 1 = 2 (one cycle = one dimension lost)
        let edges_cycle = vec![(0, 1), (1, 2), (2, 0)];
        let coboundary_cycle = CoboundaryMatrix::from_graph(3, &edges_cycle);

        assert_eq!(
            coboundary_cycle.rank(),
            2,
            "Cycle graph d^0 should have rank 2"
        );
    }

    // -------------------------------------------------------------------------
    // Additional tests for edge cases
    // -------------------------------------------------------------------------

    #[test]
    fn test_empty_graph() {
        let b1 = betti_1(0, &[]);
        assert_eq!(b1, 0, "Empty graph should have beta_1 = 0");
    }

    #[test]
    fn test_single_vertex() {
        let b1 = betti_1(1, &[]);
        assert_eq!(b1, 0, "Single vertex should have beta_1 = 0");
    }

    #[test]
    fn test_single_edge() {
        let edges = vec![(0, 1)];
        let b1 = betti_1(2, &edges);
        assert_eq!(b1, 0, "Single edge should have beta_1 = 0");

        let classification = classify_signs(2, &edges, &[0]);
        match classification {
            SignClassification::StoquasticByGauge { .. } | SignClassification::SignFree => {}
            other => panic!(
                "Single edge should be sign-free or gauge-removable, got {:?}",
                other
            ),
        }
    }

    #[test]
    fn test_disconnected_graph() {
        // Two disconnected edges: (0,1) and (2,3)
        let edges = vec![(0, 1), (2, 3)];
        let n_vertices = 4;

        // beta_1 = |E| - |V| + components = 2 - 4 + 2 = 0
        let b1 = betti_1(n_vertices, &edges);
        assert_eq!(b1, 0, "Two disconnected edges should have beta_1 = 0");
    }

    #[test]
    fn test_two_triangles() {
        // Two disjoint triangles
        let edges = vec![
            (0, 1),
            (1, 2),
            (2, 0), // triangle 1
            (3, 4),
            (4, 5),
            (5, 3), // triangle 2
        ];
        let n_vertices = 6;

        // beta_1 = |E| - |V| + components = 6 - 6 + 2 = 2
        let b1 = betti_1(n_vertices, &edges);
        assert_eq!(b1, 2, "Two disjoint triangles should have beta_1 = 2");
    }

    #[test]
    fn test_gf2_row_xor() {
        let a = Gf2Row::from_cols(vec![0, 1, 3]);
        let b = Gf2Row::from_cols(vec![1, 2, 3]);
        let c = a.xor(&b);

        // 1 and 3 cancel, leaving 0 and 2
        assert_eq!(c.cols, vec![0, 2]);
    }

    #[test]
    fn test_cochain_weight() {
        let cochain = CochainVector::from_edges(5, vec![0, 2, 4]);
        assert_eq!(cochain.weight(), 3);
    }

    #[test]
    fn test_cochain_add() {
        let a = CochainVector::from_edges(5, vec![0, 1, 2]);
        let b = CochainVector::from_edges(5, vec![1, 2, 3]);
        let c = a.add(&b);

        // 1 and 2 cancel
        assert_eq!(c.support.cols, vec![0, 3]);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l097_3__stable_norm.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__stable_norm.rs bytes=33238 sha256=ddd78a04415afbfac90513a12711666a707ae5a6d70c8d526e0506311df62ec4

use serde::{Deserialize, Serialize};
use std::collections::{HashSet, VecDeque};

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Gf2Row {
    pub cols: Vec<usize>,
}

impl Gf2Row {
    pub fn new() -> Self {
        Self { cols: Vec::new() }
    }

    pub fn from_cols(mut cols: Vec<usize>) -> Self {
        cols.sort_unstable();
        cols.dedup();
        Self { cols }
    }

    pub fn is_zero(&self) -> bool {
        self.cols.is_empty()
    }

    pub fn leading(&self) -> Option<usize> {
        self.cols.first().copied()
    }

    pub fn weight(&self) -> usize {
        self.cols.len()
    }

    pub fn xor(&self, other: &Gf2Row) -> Gf2Row {
        type State<'a> = (Vec<usize>, &'a [usize], &'a [usize]);

        let initial: State = (Vec::new(), &self.cols, &other.cols);

        let (result, _, _) = std::iter::successors(Some(initial), |&(ref result, a, b)| {
            match (a.first(), b.first()) {
                (Some(&va), Some(&vb)) => {
                    let mut new_result = result.clone();
                    match va.cmp(&vb) {
                        std::cmp::Ordering::Less => {
                            new_result.push(va);
                            Some((new_result, &a[1..], b))
                        }
                        std::cmp::Ordering::Greater => {
                            new_result.push(vb);
                            Some((new_result, a, &b[1..]))
                        }
                        std::cmp::Ordering::Equal => {
                            Some((new_result, &a[1..], &b[1..]))
                        }
                    }
                }
                (Some(_), None) => {
                    let mut new_result = result.clone();
                    new_result.extend_from_slice(a);
                    Some((new_result, &[][..], &[][..]))
                }
                (None, Some(_)) => {
                    let mut new_result = result.clone();
                    new_result.extend_from_slice(b);
                    Some((new_result, &[][..], &[][..]))
                }
                (None, None) => None,
            }
        })
        .last()
        .unwrap_or((Vec::new(), &[][..], &[][..]));

        Gf2Row { cols: result }
    }

    pub fn contains(&self, col: usize) -> bool {
        self.cols.binary_search(&col).is_ok()
    }
}

impl Default for Gf2Row {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CochainVector {
    pub n_edges: usize,
    pub support: Gf2Row,
}

impl CochainVector {
    pub fn zero(n_edges: usize) -> Self {
        Self {
            n_edges,
            support: Gf2Row::new(),
        }
    }

    pub fn from_edges(n_edges: usize, edges: Vec<usize>) -> Self {
        Self {
            n_edges,
            support: Gf2Row::from_cols(edges),
        }
    }

    pub fn weight(&self) -> usize {
        self.support.weight()
    }

    pub fn add(&self, other: &Self) -> Self {
        assert_eq!(self.n_edges, other.n_edges);
        Self {
            n_edges: self.n_edges,
            support: self.support.xor(&other.support),
        }
    }

    pub fn is_zero(&self) -> bool {
        self.support.is_zero()
    }

    pub fn get(&self, edge: usize) -> u8 {
        if self.support.contains(edge) {
            1
        } else {
            0
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Gf2Matrix {
    pub rows: Vec<Gf2Row>,
    pub n_cols: usize,
}

impl Gf2Matrix {
    pub fn new(n_cols: usize) -> Self {
        Self {
            rows: Vec::new(),
            n_cols,
        }
    }

    pub fn add_row(&mut self, row: Gf2Row) {
        self.rows.push(row);
    }

    pub fn n_rows(&self) -> usize {
        self.rows.len()
    }

    pub fn is_zero(&self) -> bool {
        self.rows.iter().all(|r| r.is_zero())
    }

    pub fn row_echelon(&self) -> (usize, Vec<Gf2Row>) {
        let n_rows = self.rows.len();
        let mut rows = self.rows.clone();

        let mut history: Vec<Gf2Row> = (0..n_rows).map(|i| Gf2Row::from_cols(vec![i])).collect();

        let pivot_row = (0..self.n_cols).fold(0usize, |pivot_row, col| {
            let found = (pivot_row..rows.len()).find(|&r| rows[r].leading() == Some(col));

            match found {
                Some(r) => {
                    rows.swap(pivot_row, r);
                    history.swap(pivot_row, r);

                    let pivot = rows[pivot_row].clone();
                    let pivot_hist = history[pivot_row].clone();

                    (0..rows.len())
                        .filter(|&r| r != pivot_row && rows[r].contains(col))
                        .collect::<Vec<_>>()
                        .into_iter()
                        .for_each(|r| {
                            rows[r] = rows[r].xor(&pivot);
                            history[r] = history[r].xor(&pivot_hist);
                        });

                    pivot_row + 1
                }
                None => pivot_row,
            }
        });

        let rank = pivot_row;

        let kernel: Vec<Gf2Row> = (rank..n_rows)
            .filter(|&r| rows[r].is_zero())
            .map(|r| history[r].clone())
            .filter(|h| !h.is_zero())
            .collect();

        (rank, kernel)
    }

    pub fn kernel(&self) -> Vec<CochainVector> {
        let (_rank, ker_basis) = self.row_echelon();
        ker_basis
            .into_iter()
            .map(|row| CochainVector::from_edges(self.n_rows(), row.cols))
            .collect()
    }

    pub fn transpose(&self) -> Gf2Matrix {
        let n_rows_out = self.n_cols;
        let n_cols_out = self.n_rows();

        let transposed_cols: Vec<Vec<usize>> = self.rows.iter().enumerate().fold(
            vec![Vec::new(); n_rows_out],
            |mut acc, (row_idx, row)| {
                row.cols
                    .iter()
                    .filter(|&&col| col < self.n_cols)
                    .for_each(|&col| acc[col].push(row_idx));
                acc
            },
        );

        let rows: Vec<Gf2Row> = transposed_cols
            .into_iter()
            .map(|mut cols| {
                cols.sort_unstable();
                cols.dedup();
                Gf2Row { cols }
            })
            .collect();

        Gf2Matrix {
            rows,
            n_cols: n_cols_out,
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CoboundaryMatrix {
    pub matrix: Gf2Matrix,
    pub n_vertices: usize,
    pub n_edges: usize,
    pub edges: Vec<(usize, usize)>,
}

impl CoboundaryMatrix {
    pub fn from_graph(n_vertices: usize, edges: &[(usize, usize)]) -> Self {
        let n_edges = edges.len();

        let rows: Vec<Gf2Row> = edges
            .iter()
            .map(|&(u, v)| {
                if u == v {
                    Gf2Row::new()
                } else {
                    Gf2Row::from_cols(vec![u, v])
                }
            })
            .collect();

        let matrix = Gf2Matrix {
            rows,
            n_cols: n_vertices,
        };

        Self {
            matrix,
            n_vertices,
            n_edges,
            edges: edges.to_vec(),
        }
    }

    pub fn apply(&self, vertex_cochain: &[u8]) -> CochainVector {
        assert_eq!(vertex_cochain.len(), self.n_vertices);

        let edges_with_one: Vec<usize> = self
            .matrix
            .rows
            .iter()
            .enumerate()
            .filter_map(|(edge_idx, row)| {
                let sum: u8 = row.cols.iter().map(|&v| vertex_cochain[v]).sum::<u8>() % 2;
                if sum == 1 {
                    Some(edge_idx)
                } else {
                    None
                }
            })
            .collect();

        CochainVector::from_edges(self.n_edges, edges_with_one)
    }

    pub fn rank(&self) -> usize {
        let (rank, _) = self.matrix.row_echelon();
        rank
    }

    pub fn image_basis(&self) -> Vec<CochainVector> {
        let mut rows = self.matrix.rows.clone();

        let pivot_row = (0..self.n_vertices).fold(0usize, |pivot_row, col| {
            let found = (pivot_row..rows.len()).find(|&r| rows[r].leading() == Some(col));

            match found {
                Some(r) => {
                    rows.swap(pivot_row, r);
                    let pivot = rows[pivot_row].clone();

                    (0..rows.len())
                        .filter(|&r| r != pivot_row && rows[r].contains(col))
                        .collect::<Vec<_>>()
                        .into_iter()
                        .for_each(|r| {
                            rows[r] = rows[r].xor(&pivot);
                        });

                    pivot_row + 1
                }
                None => pivot_row,
            }
        });

        (0..pivot_row)
            .filter(|&r| !rows[r].is_zero())
            .map(|r| {
                CochainVector::from_edges(self.n_edges, vec![r])
            })
            .collect()
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CocycleSpace {
    pub dimension: usize,
    pub basis: Vec<CochainVector>,
}

impl CocycleSpace {
    pub fn from_graph(n_edges: usize) -> Self {
        let basis = (0..n_edges)
            .map(|i| CochainVector::from_edges(n_edges, vec![i]))
            .collect();
        Self {
            dimension: n_edges,
            basis,
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CoboundarySpace {
    pub dimension: usize,
    pub basis: Vec<CochainVector>,
    coboundary: CoboundaryMatrix,
}

impl CoboundarySpace {
    pub fn from_graph(n_vertices: usize, edges: &[(usize, usize)]) -> Self {
        let coboundary = CoboundaryMatrix::from_graph(n_vertices, edges);
        let (rank, _) = coboundary.matrix.row_echelon();

        let (basis, _seen) =
            (0..n_vertices).fold((Vec::new(), HashSet::new()), |(mut basis, mut seen), v| {
                let vertex_cochain: Vec<u8> = (0..n_vertices)
                    .map(|i| if i == v { 1 } else { 0 })
                    .collect();
                let image = coboundary.apply(&vertex_cochain);

                if !image.is_zero() && !seen.contains(&image.support.cols) {
                    seen.insert(image.support.cols.clone());
                    basis.push(image);
                }
                (basis, seen)
            });

        Self {
            dimension: rank,
            basis,
            coboundary,
        }
    }

    pub fn is_coboundary(&self, cochain: &CochainVector) -> bool {
        self.solve_preimage(cochain).is_some()
    }

    pub fn solve_preimage(&self, cochain: &CochainVector) -> Option<Vec<u8>> {
        let n = self.coboundary.n_vertices;
        let m = self.coboundary.n_edges;

        let mut aug_rows = self.coboundary.matrix.rows.clone();
        let b: Vec<u8> = (0..m).map(|e| cochain.get(e)).collect();

        let mut rhs = b;
        let mut pivots: Vec<Option<usize>> = vec![None; n];

        let pivot_row = (0..n).fold(0usize, |pivot_row, col| {
            let found = (pivot_row..aug_rows.len()).find(|&r| aug_rows[r].leading() == Some(col));

            match found {
                Some(r) => {
                    aug_rows.swap(pivot_row, r);
                    rhs.swap(pivot_row, r);

                    let pivot = aug_rows[pivot_row].clone();
                    let pivot_b = rhs[pivot_row];

                    let rows_to_modify: Vec<usize> = (0..aug_rows.len())
                        .filter(|&r| r != pivot_row && aug_rows[r].contains(col))
                        .collect();

                    rows_to_modify.into_iter().for_each(|r| {
                        aug_rows[r] = aug_rows[r].xor(&pivot);
                        rhs[r] ^= pivot_b;
                    });

                    pivots[col] = Some(pivot_row);
                    pivot_row + 1
                }
                None => pivot_row,
            }
        });

        let inconsistent = (pivot_row..aug_rows.len()).any(|r| rhs[r] != 0);
        if inconsistent {
            return None;
        }

        let x = (0..n).rev().fold(vec![0u8; n], |mut x, col| {
            if let Some(r) = pivots[col] {
                let sum = aug_rows[r]
                    .cols
                    .iter()
                    .filter(|&&next_col| next_col > col && next_col < n)
                    .fold(rhs[r], |acc, &next_col| acc ^ x[next_col]);
                x[col] = sum;
            }
            x
        });

        let check = self.coboundary.apply(&x);
        if check.support == cochain.support {
            Some(x)
        } else {
            None
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct H1Basis {
    pub dimension: usize,
    pub generators: Vec<CochainVector>,
    coboundary_space: CoboundarySpace,
}

impl H1Basis {
    pub fn from_graph(n_vertices: usize, edges: &[(usize, usize)]) -> Self {
        let n_edges = edges.len();
        let coboundary_space = CoboundarySpace::from_graph(n_vertices, edges);

        let beta_1 = n_edges.saturating_sub(coboundary_space.dimension);

        let generators = find_fundamental_cycles(n_vertices, edges);

        let generators: Vec<_> = generators.into_iter().take(beta_1).collect();

        Self {
            dimension: beta_1,
            generators,
            coboundary_space,
        }
    }

    pub fn is_trivial_class(&self, cochain: &CochainVector) -> bool {
        self.coboundary_space.is_coboundary(cochain)
    }

    pub fn cohomology_class(&self, cochain: &CochainVector) -> Vec<u8> {
        if self.dimension == 0 {
            return vec![];
        }

        let max_mask = 1u64 << self.dimension.min(63);

        (0..max_mask)
            .find_map(|mask| {
                let test = self
                    .generators
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| mask & (1 << i) != 0)
                    .fold(cochain.clone(), |acc, (_, gen)| acc.add(gen));

                if self.coboundary_space.is_coboundary(&test) {
                    let result: Vec<u8> = (0..self.dimension)
                        .map(|i| ((mask >> i) & 1) as u8)
                        .collect();
                    Some(result)
                } else {
                    None
                }
            })
            .unwrap_or_else(|| vec![0u8; self.dimension])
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
                    .fold(representative.clone(), |acc, (_, b)| acc.add(b))
            })
            .collect()
    }
}

fn find_fundamental_cycles(n_vertices: usize, edges: &[(usize, usize)]) -> Vec<CochainVector> {
    let n_edges = edges.len();

    let adj: Vec<Vec<(usize, usize)>> =
        edges
            .iter()
            .enumerate()
            .fold(vec![vec![]; n_vertices], |mut adj, (edge_idx, &(u, v))| {
                adj[u].push((v, edge_idx));
                if u != v {
                    adj[v].push((u, edge_idx));
                }
                adj
            });

    let initial_state = (
        vec![false; n_vertices],
        vec![usize::MAX; n_vertices],
        vec![false; n_edges],
        Vec::<CochainVector>::new(),
    );

    let (_, _, _, cycles) = (0..n_vertices).fold(
        initial_state,
        |(mut visited, mut parent_edge, mut in_tree, mut cycles), start| {
            if visited[start] {
                return (visited, parent_edge, in_tree, cycles);
            }

            visited[start] = true;
            let mut frontier = vec![start];

            while !frontier.is_empty() {
                let mut next_frontier = Vec::new();
                for &u in &frontier {
                    for &(v, edge_idx) in &adj[u] {
                        if !visited[v] {
                            visited[v] = true;
                            parent_edge[v] = edge_idx;
                            in_tree[edge_idx] = true;
                            next_frontier.push(v);
                        } else if !in_tree[edge_idx] {
                            let cycle = extract_cycle(u, v, edge_idx, &parent_edge, edges);
                            in_tree[edge_idx] = true;
                            cycles.push(CochainVector::from_edges(n_edges, cycle));
                        }
                    }
                }
                frontier = next_frontier;
            }

            (visited, parent_edge, in_tree, cycles)
        },
    );

    cycles
}

fn extract_cycle(
    u: usize,
    v: usize,
    closing_edge: usize,
    parent_edge: &[usize],
    edges: &[(usize, usize)],
) -> Vec<usize> {
    let path_u: Vec<usize> = std::iter::successors(Some(u), |&current| {
        if parent_edge[current] == usize::MAX {
            None
        } else {
            let e = parent_edge[current];
            let (a, b) = edges[e];
            Some(if a == current { b } else { a })
        }
    })
    .collect();

    let path_v: Vec<usize> = std::iter::successors(Some(v), |&current| {
        if parent_edge[current] == usize::MAX {
            None
        } else {
            let e = parent_edge[current];
            let (a, b) = edges[e];
            Some(if a == current { b } else { a })
        }
    })
    .collect();

    let set_u: HashSet<_> = path_u.iter().copied().collect();
    let lca = path_v.iter().find(|&&x| set_u.contains(&x)).copied();

    let mut cycle = vec![closing_edge];

    if let Some(lca_node) = lca {
        let u_edges: Vec<usize> = path_u
            .iter()
            .take_while(|&&node| node != lca_node)
            .filter_map(|&node| {
                if parent_edge[node] != usize::MAX {
                    Some(parent_edge[node])
                } else {
                    None
                }
            })
            .collect();

        let v_edges: Vec<usize> = path_v
            .iter()
            .take_while(|&&node| node != lca_node)
            .filter_map(|&node| {
                if parent_edge[node] != usize::MAX {
                    Some(parent_edge[node])
                } else {
                    None
                }
            })
            .collect();

        cycle.extend(u_edges);
        cycle.extend(v_edges);
    }

    cycle.sort_unstable();
    cycle.dedup();
    cycle
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct StableNormResult {
    pub stable_norm: usize,
    pub min_weight_rep: CochainVector,
    pub exact: bool,
    pub elements_checked: usize,
}

pub fn stable_norm(h1_basis: &H1Basis, cochain: &CochainVector) -> StableNormResult {
    let coboundary_dim = h1_basis.coboundary_space.dimension;

    if coboundary_dim <= 20 {
        stable_norm_exact(h1_basis, cochain)
    } else {
        stable_norm_greedy(h1_basis, cochain)
    }
}

fn stable_norm_exact(h1_basis: &H1Basis, cochain: &CochainVector) -> StableNormResult {
    let coset = h1_basis.coset_elements(cochain);
    let elements_checked = coset.len();

    let (min_weight_rep, stable_norm) = coset
        .into_iter()
        .min_by_key(|c| c.weight())
        .map(|c| {
            let w = c.weight();
            (c, w)
        })
        .unwrap_or_else(|| (cochain.clone(), cochain.weight()));

    StableNormResult {
        stable_norm,
        min_weight_rep,
        exact: true,
        elements_checked,
    }
}

fn stable_norm_greedy(h1_basis: &H1Basis, cochain: &CochainVector) -> StableNormResult {
    let basis = &h1_basis.coboundary_space.basis;

    let mut current = cochain.clone();
    let mut elements_checked = 1usize;

    loop {
        let current_weight = current.weight();

        let improvement = basis.iter().enumerate().find_map(|(idx, basis_vec)| {
            let candidate = current.add(basis_vec);
            if candidate.weight() < current_weight {
                Some((candidate, elements_checked + idx + 1))
            } else {
                None
            }
        });

        match improvement {
            Some((new_cochain, new_count)) => {
                current = new_cochain;
                elements_checked = new_count;
            }
            None => break,
        }
    }

    let final_cochain = current;

    StableNormResult {
        stable_norm: final_cochain.weight(),
        min_weight_rep: final_cochain,
        exact: false,
        elements_checked,
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct FrustrationIndex {
    pub index: usize,
    pub frustrated_edges: Vec<usize>,
    pub exact: bool,
}

pub fn frustration_index(
    n_vertices: usize,
    edges: &[(usize, usize)],
    edge_signs: &[u8],
) -> FrustrationIndex {
    let h1_basis = H1Basis::from_graph(n_vertices, edges);

    let negative_edges: Vec<usize> = edge_signs
        .iter()
        .enumerate()
        .filter(|(_, &s)| s == 1)
        .map(|(i, _)| i)
        .collect();

    let cochain = CochainVector::from_edges(edges.len(), negative_edges);

    if h1_basis.is_trivial_class(&cochain) {
        return FrustrationIndex {
            index: 0,
            frustrated_edges: vec![],
            exact: true,
        };
    }

    let norm_result = stable_norm(&h1_basis, &cochain);

    FrustrationIndex {
        index: norm_result.stable_norm,
        frustrated_edges: norm_result.min_weight_rep.support.cols.clone(),
        exact: norm_result.exact,
    }
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq)]
pub enum SignClassification {
    SignFree,

    StoquasticByGauge {
        gauge: Vec<u8>,
    },

    TopologicallyFrustrated {
        frustration_index: usize,
        generators: Vec<CochainVector>,
        cohomology_class: Vec<u8>,
    },
}

pub fn classify_signs(
    n_vertices: usize,
    edges: &[(usize, usize)],
    edge_signs: &[u8],
) -> SignClassification {
    let h1_basis = H1Basis::from_graph(n_vertices, edges);

    let negative_edges: Vec<usize> = edge_signs
        .iter()
        .enumerate()
        .filter(|(_, &s)| s == 1)
        .map(|(i, _)| i)
        .collect();

    let cochain = CochainVector::from_edges(edges.len(), negative_edges);

    if h1_basis.dimension == 0 {
        return SignClassification::SignFree;
    }

    if let Some(gauge) = h1_basis.coboundary_space.solve_preimage(&cochain) {
        return SignClassification::StoquasticByGauge { gauge };
    }

    let cohomology_class = h1_basis.cohomology_class(&cochain);
    let frust = frustration_index(n_vertices, edges, edge_signs);

    SignClassification::TopologicallyFrustrated {
        frustration_index: frust.index,
        generators: h1_basis.generators.clone(),
        cohomology_class,
    }
}

pub fn betti_1(n_vertices: usize, edges: &[(usize, usize)]) -> usize {
    let components = connected_components(n_vertices, edges);
    edges.len() + components - n_vertices.min(edges.len() + components)
}

fn connected_components(n: usize, edges: &[(usize, usize)]) -> usize {
    if n == 0 {
        return 0;
    }

    let mut parent: Vec<usize> = (0..n).collect();

    fn find(parent: &mut [usize], x: usize) -> usize {
        if parent[x] != x {
            parent[x] = find(parent, parent[x]);
        }
        parent[x]
    }

    edges
        .iter()
        .filter(|&&(u, v)| u < n && v < n)
        .for_each(|&(u, v)| {
            let pu = find(&mut parent, u);
            let pv = find(&mut parent, v);
            if pu != pv {
                parent[pu] = pv;
            }
        });

    (0..n)
        .map(|i| find(&mut parent, i))
        .collect::<HashSet<_>>()
        .len()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_square_lattice_bipartite() {
        let edges = vec![(0, 1), (1, 2), (2, 3), (3, 0)];
        let n_vertices = 4;

        let signs = vec![0, 0, 0, 0];
        let classification = classify_signs(n_vertices, &edges, &signs);

        match classification {
            SignClassification::StoquasticByGauge { gauge } => {
                assert_eq!(gauge.len(), n_vertices);
            }
            SignClassification::SignFree => {
            }
            other => panic!("Expected StoquasticByGauge or SignFree, got {:?}", other),
        }
    }

    #[test]
    fn test_triangular_lattice_frustrated() {
        let edges = vec![(0, 1), (1, 2), (2, 0)];
        let n_vertices = 3;

        let signs = vec![0, 0, 1];
        let classification = classify_signs(n_vertices, &edges, &signs);

        match classification {
            SignClassification::TopologicallyFrustrated {
                frustration_index,
                generators,
                cohomology_class,
            } => {
                assert!(
                    frustration_index >= 1,
                    "Triangle with one negative edge should have frustration >= 1"
                );
                assert!(!generators.is_empty(), "Should have H^1 generators");
                assert!(
                    !cohomology_class.is_empty(),
                    "Should have non-trivial cohomology class"
                );
            }
            other => panic!("Expected TopologicallyFrustrated, got {:?}", other),
        }
    }

    #[test]
    fn test_kagome_frustration_index() {
        let edges = vec![
            (0, 1), // edge 0
            (1, 2), // edge 1
            (0, 2), // edge 2
            (0, 3), // edge 3
            (2, 3), // edge 4
        ];
        let n_vertices = 4;

        let signs = vec![0, 0, 1, 0, 1]; // Two frustrated edges
        let frust = frustration_index(n_vertices, &edges, &signs);

        let b1 = betti_1(n_vertices, &edges);
        assert_eq!(b1, 2, "Bow-tie should have beta_1 = 2");

        assert!(frust.index >= 1, "Should have non-zero frustration index");
    }

    #[test]
    fn test_complete_graph_k4() {
        let edges = vec![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
        let n_vertices = 4;

        let b1 = betti_1(n_vertices, &edges);
        assert_eq!(b1, 3, "K_4 should have beta_1 = 3");

        let h1_basis = H1Basis::from_graph(n_vertices, &edges);
        assert_eq!(h1_basis.dimension, 3, "H^1 basis dimension should be 3");
    }

    #[test]
    fn test_mobius_strip_graph() {
        let edges = vec![(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)];
        let n_vertices = 5;

        let b1 = betti_1(n_vertices, &edges);
        assert_eq!(b1, 1, "5-cycle should have beta_1 = 1");

        let signs = vec![0, 0, 0, 0, 0];
        let classification = classify_signs(n_vertices, &edges, &signs);

        match &classification {
            SignClassification::StoquasticByGauge { .. } => {}
            SignClassification::SignFree => {}
            other => panic!(
                "All-positive cycle should be gauge-removable, got {:?}",
                other
            ),
        }

        let signs_frust = vec![1, 0, 0, 0, 0];
        let classification_frust = classify_signs(n_vertices, &edges, &signs_frust);

        match classification_frust {
            SignClassification::TopologicallyFrustrated {
                frustration_index, ..
            } => {
                assert_eq!(
                    frustration_index, 1,
                    "Single negative edge in cycle should have frustration 1"
                );
            }
            other => panic!("Expected TopologicallyFrustrated, got {:?}", other),
        }
    }

    #[test]
    fn test_stable_norm_on_torus() {
        let edges = vec![
            (0, 1), // edge 0
            (0, 2), // edge 1
            (1, 3), // edge 2
            (2, 3), // edge 3
            (2, 4), // edge 4
            (3, 5), // edge 5
            (4, 5), // edge 6
            (4, 0), // edge 7 (wrap)
            (5, 1), // edge 8 (wrap)
        ];
        let n_vertices = 6;

        let h1_basis = H1Basis::from_graph(n_vertices, &edges);

        assert_eq!(h1_basis.dimension, 4, "This graph should have beta_1 = 4");

        if !h1_basis.generators.is_empty() {
            let gen = &h1_basis.generators[0];
            let norm_result = stable_norm(&h1_basis, gen);

            assert!(
                norm_result.stable_norm >= 1,
                "Generator should have stable norm >= 1"
            );
            assert!(
                norm_result.exact,
                "Small graph should have exact computation"
            );
        }
    }

    #[test]
    fn test_gf2_gaussian_elimination() {
        let mut mat = Gf2Matrix::new(3);
        mat.add_row(Gf2Row::from_cols(vec![0, 1]));
        mat.add_row(Gf2Row::from_cols(vec![1, 2]));
        mat.add_row(Gf2Row::from_cols(vec![0, 2]));

        let (rank, kernel) = mat.row_echelon();

        assert_eq!(rank, 2, "Rank should be 2");

        assert_eq!(kernel.len(), 1, "Kernel should have dimension 1");

        assert_eq!(
            kernel[0].cols,
            vec![0, 1, 2],
            "Kernel should be all three rows"
        );
    }

    #[test]
    fn test_coboundary_matrix_rank() {
        let edges = vec![(0, 1), (1, 2)];
        let coboundary = CoboundaryMatrix::from_graph(3, &edges);

        assert_eq!(coboundary.rank(), 2, "Chain graph d^0 should have rank 2");

        let edges_cycle = vec![(0, 1), (1, 2), (2, 0)];
        let coboundary_cycle = CoboundaryMatrix::from_graph(3, &edges_cycle);

        assert_eq!(
            coboundary_cycle.rank(),
            2,
            "Cycle graph d^0 should have rank 2"
        );
    }

    #[test]
    fn test_empty_graph() {
        let b1 = betti_1(0, &[]);
        assert_eq!(b1, 0, "Empty graph should have beta_1 = 0");
    }

    #[test]
    fn test_single_vertex() {
        let b1 = betti_1(1, &[]);
        assert_eq!(b1, 0, "Single vertex should have beta_1 = 0");
    }

    #[test]
    fn test_single_edge() {
        let edges = vec![(0, 1)];
        let b1 = betti_1(2, &edges);
        assert_eq!(b1, 0, "Single edge should have beta_1 = 0");

        let classification = classify_signs(2, &edges, &[0]);
        match classification {
            SignClassification::StoquasticByGauge { .. } | SignClassification::SignFree => {}
            other => panic!(
                "Single edge should be sign-free or gauge-removable, got {:?}",
                other
            ),
        }
    }

    #[test]
    fn test_disconnected_graph() {
        let edges = vec![(0, 1), (2, 3)];
        let n_vertices = 4;

        let b1 = betti_1(n_vertices, &edges);
        assert_eq!(b1, 0, "Two disconnected edges should have beta_1 = 0");
    }

    #[test]
    fn test_two_triangles() {
        let edges = vec![
            (0, 1),
            (1, 2),
            (2, 0), // triangle 1
            (3, 4),
            (4, 5),
            (5, 3), // triangle 2
        ];
        let n_vertices = 6;

        let b1 = betti_1(n_vertices, &edges);
        assert_eq!(b1, 2, "Two disjoint triangles should have beta_1 = 2");
    }

    #[test]
    fn test_gf2_row_xor() {
        let a = Gf2Row::from_cols(vec![0, 1, 3]);
        let b = Gf2Row::from_cols(vec![1, 2, 3]);
        let c = a.xor(&b);

        assert_eq!(c.cols, vec![0, 2]);
    }

    #[test]
    fn test_cochain_weight() {
        let cochain = CochainVector::from_edges(5, vec![0, 2, 4]);
        assert_eq!(cochain.weight(), 3);
    }

    #[test]
    fn test_cochain_add() {
        let a = CochainVector::from_edges(5, vec![0, 1, 2]);
        let b = CochainVector::from_edges(5, vec![1, 2, 3]);
        let c = a.add(&b);

        assert_eq!(c.support.cols, vec![0, 3]);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__stable_norm.rs
