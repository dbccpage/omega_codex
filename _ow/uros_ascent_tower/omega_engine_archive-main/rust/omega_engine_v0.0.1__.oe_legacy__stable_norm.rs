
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
