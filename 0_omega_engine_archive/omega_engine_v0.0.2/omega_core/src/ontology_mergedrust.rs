//! # Born Deviation Types — Ontology Layer
//!
//! This module consolidates Born rule deviation result types used across the
//! Ascent Tower. Each variant represents a genuinely different measurement
//! context for comparing L1 framework predictions to standard quantum mechanics.
//!
//! ## Variant Summary
//!
//! | Type | Context | Fields |
//! |------|---------|--------|
//! | `BellBornDeviation` | Bell/CHSH graph test | graph_size, scalar p_l1/p_qm, deviation |
//! | `FalsificationBornDeviation` | Full vertex enumeration | n, max/mean deviation, Vec probabilities |
//!
//! ## Source Lambdas
//!
//! - `BellBornDeviation`: Originally `BornDeviationResult` in `l028/bell_tsirelson.rs`
//! - `FalsificationBornDeviation`: Originally `BornDeviationResult` in `l028/falsification.rs`

// ============================================================================
// 1. BellBornDeviation — Bell/CHSH Graph Context
// ============================================================================

/// Result of Born rule deviation test in a Bell/CHSH graph context.
///
/// Compares L1 framework probability with quantum mechanical prediction
/// for a single graph configuration. Used in Bell violation tests.
///
/// Originally `BornDeviationResult` in `l028/bell_tsirelson.rs`.
#[derive(Debug, Clone)]
pub struct BellBornDeviation {
    /// Size of the Bell graph (number of nodes in the path).
    pub graph_size: usize,
    /// L1 framework probability for the measured outcome.
    pub p_l1: f64,
    /// Quantum mechanical probability for the measured outcome.
    pub p_qm: f64,
    /// Absolute deviation |p_l1 - p_qm|.
    pub deviation: f64,
}

// ============================================================================
// 2. FalsificationBornDeviation — Full Vertex Enumeration Context
// ============================================================================

/// Result of Born rule deviation test via full vertex enumeration.
///
/// Compares L1 framework probabilities with QM probabilities across all
/// vertices of an odd ring graph. Used for Planck-scale falsifiability tests.
///
/// Originally `BornDeviationResult` in `l028/falsification.rs`.
#[derive(Debug, Clone)]
pub struct FalsificationBornDeviation {
    /// Graph size (odd ring).
    pub n: usize,
    /// Maximum deviation max_x |P_l1(x) - P_qm(x)|.
    pub max_deviation: f64,
    /// Mean deviation across all vertices.
    pub mean_deviation: f64,
    /// L1 probabilities at each vertex.
    pub p_l1: Vec<f64>,
    /// QM probabilities at each vertex (from ground state).
    pub p_qm: Vec<f64>,
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bell_born_deviation_construction() {
        let result = BellBornDeviation {
            graph_size: 5,
            p_l1: 0.45,
            p_qm: 0.50,
            deviation: 0.05,
        };
        assert_eq!(result.graph_size, 5);
        assert!((result.deviation - 0.05).abs() < 1e-10);
    }

    #[test]
    fn test_falsification_born_deviation_construction() {
        let result = FalsificationBornDeviation {
            n: 5,
            max_deviation: 0.02,
            mean_deviation: 0.01,
            p_l1: vec![0.2, 0.2, 0.2, 0.2, 0.2],
            p_qm: vec![0.19, 0.21, 0.2, 0.2, 0.2],
        };
        assert_eq!(result.n, 5);
        assert_eq!(result.p_l1.len(), 5);
    }
}


//! # Chain Complex Types — Ontology Layer
//!
//! This module consolidates all chain complex representations used across the
//! Ascent Tower. Each variant represents a genuinely different mathematical
//! representation optimized for a specific use case.
//!
//! ## Variant Summary
//!
//! | Type | Representation | Use Case |
//! |------|----------------|----------|
//! | `OrdinalChainComplex` | BTreeMap<u32, BoundaryMap> | UROS tier routing, d²=0 enforcement |
//! | `MatrixChainComplex` | Vec<DMatrix<f64>> | Homological algebra, SVD-based kernel/image |
//! | `DenseChainComplex` | Vec<Vec<Vec<f64>>> | DGA, pure-std dense matrices, no external deps |
//!
//! ## Source Lambdas
//!
//! - `OrdinalChainComplex`: Originally in `l028/chain_complex.rs`
//! - `MatrixChainComplex`: Originally in `l028/connecting_homomorphism.rs`
//! - `DenseChainComplex`: Originally in `l031/categorical_algebra.rs`

use std::collections::BTreeMap;

// ============================================================================
// 1. OrdinalChainComplex — UROS Tier Routing
// ============================================================================

/// Morphism types from the UROS routing table.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MorphismType {
    Compute,
    Verify,
    Generate,
    Search,
    Judge,
}

/// A boundary map from one tier to the next.
///
/// Maps lambda ranges at tier `source_tier` to their target tier,
/// preserving the morphism type invariant.
#[derive(Debug, Clone)]
pub struct BoundaryMap {
    /// Source tier index.
    pub source_tier: u32,
    /// Target tier index (must equal next map's source_tier).
    pub target_tier: u32,
    /// Lambda ID ranges covered by this boundary.
    pub lambda_ranges: Vec<(u32, u32)>,
    /// The morphism type tag (COMPUTE, VERIFY, GENERATE, SEARCH, JUDGE).
    pub morphism_type: MorphismType,
}

/// Chain complex over the UROS tier structure.
///
/// Enforces the fundamental invariant: d² = 0.
/// For the routing table, this means:
/// - Each tier's output domain matches the next tier's input domain
/// - No lambda can be routed through two consecutive boundary maps
///   and arrive at a different tier than expected
///
/// Originally from `l028/chain_complex.rs`.
#[derive(Debug, Clone)]
pub struct OrdinalChainComplex {
    /// Boundary maps indexed by source tier.
    pub boundaries: BTreeMap<u32, BoundaryMap>,
    /// Maximum tier index.
    pub max_tier: u32,
}

/// Error type for chain complex violations.
#[derive(Debug, Clone)]
pub struct ExactnessViolation {
    /// The pair of boundaries where d²≠0.
    pub boundary_a_tier: u32,
    pub boundary_b_tier: u32,
    /// Description of the violation.
    pub description: String,
}

impl std::fmt::Display for ExactnessViolation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "d²≠0 VIOLATION: boundary[{}→{}] does not compose to zero: {}",
            self.boundary_a_tier, self.boundary_b_tier, self.description
        )
    }
}

impl std::error::Error for ExactnessViolation {}

impl OrdinalChainComplex {
    /// Construct a new chain complex from boundary maps.
    ///
    /// Verifies the d²=0 invariant at construction time.
    /// Returns an error if any pair of consecutive boundaries violates exactness.
    pub fn new(boundaries: Vec<BoundaryMap>) -> Result<Self, ExactnessViolation> {
        let max_tier = boundaries
            .iter()
            .map(|b| b.source_tier.max(b.target_tier))
            .max()
            .unwrap_or(0);
        let mut map = BTreeMap::new();
        for b in boundaries {
            map.insert(b.source_tier, b);
        }

        let complex = OrdinalChainComplex {
            boundaries: map,
            max_tier,
        };

        // Verify d²=0 at construction
        complex.verify_exactness()?;

        Ok(complex)
    }

    /// Verify the exactness condition: d_{n-1} ∘ d_n = 0 for all n.
    pub fn verify_exactness(&self) -> Result<(), ExactnessViolation> {
        for (tier_a, boundary_a) in &self.boundaries {
            let tier_b = boundary_a.target_tier;

            if let Some(boundary_b) = self.boundaries.get(&tier_b) {
                let tier_c = boundary_b.target_tier;

                for &(start_a, end_a) in &boundary_a.lambda_ranges {
                    for &(start_c, end_c) in &boundary_b.lambda_ranges {
                        if start_a <= end_c && start_c <= end_a {
                            if boundary_a.morphism_type == boundary_b.morphism_type
                                && *tier_a == tier_c
                            {
                                return Err(ExactnessViolation {
                                    boundary_a_tier: *tier_a,
                                    boundary_b_tier: tier_b,
                                    description: format!(
                                        "Circular routing: tier {}→{}→{} with same morphism type {:?} \
                                         creates a non-trivial cycle (d²≠0). \
                                         Lambda range [{},{}] would re-enter tier {}.",
                                        tier_a,
                                        tier_b,
                                        tier_c,
                                        boundary_a.morphism_type,
                                        start_a,
                                        end_a,
                                        tier_a,
                                    ),
                                });
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Get the boundary map for a given source tier.
    pub fn boundary(&self, tier: u32) -> Option<&BoundaryMap> {
        self.boundaries.get(&tier)
    }

    /// Get the total number of boundary maps.
    pub fn len(&self) -> usize {
        self.boundaries.len()
    }

    /// Check if the complex is empty.
    pub fn is_empty(&self) -> bool {
        self.boundaries.is_empty()
    }

    /// Get the maximum tier index.
    pub fn max_tier(&self) -> u32 {
        self.max_tier
    }

    /// Compute the l1 coboundary norm for a specific tier.
    pub fn coboundary_norm(&self, _tier: u32) -> u32 {
        if self.verify_exactness().is_ok() {
            0
        } else {
            1
        }
    }
}

// ============================================================================
// 2. MatrixChainComplex — Homological Algebra with nalgebra
// ============================================================================

use nalgebra::DMatrix;

/// A chain complex represented as a sequence of boundary matrices.
/// d_n: C_n -> C_{n-1}, with d_{n-1} * d_n = 0.
///
/// Uses nalgebra DMatrix for SVD-based kernel/image computations.
/// Originally from `l028/connecting_homomorphism.rs`.
#[derive(Debug, Clone)]
pub struct MatrixChainComplex {
    /// Boundary maps d_n. Index i corresponds to d_{i+1}: C_{i+1} -> C_i.
    pub boundaries: Vec<DMatrix<f64>>,
    /// Dimensions of each C_n (C_0, C_1, ...).
    pub dimensions: Vec<usize>,
}

impl MatrixChainComplex {
    /// Create a new chain complex with given boundary matrices.
    /// boundaries[i] is d_{i+1}: C_{i+1} -> C_i.
    pub fn new(boundaries: Vec<DMatrix<f64>>) -> Self {
        let mut dimensions = Vec::new();
        if !boundaries.is_empty() {
            dimensions.push(boundaries[0].nrows());
            for b in &boundaries {
                dimensions.push(b.ncols());
            }
        }
        Self {
            boundaries,
            dimensions,
        }
    }

    /// Get the dimension of C_n.
    pub fn dim(&self, n: usize) -> usize {
        self.dimensions.get(n).copied().unwrap_or(0)
    }

    /// Get the boundary map d_n: C_n -> C_{n-1}.
    /// Returns None if n = 0 or n > length.
    pub fn boundary(&self, n: usize) -> Option<&DMatrix<f64>> {
        if n == 0 {
            None
        } else {
            self.boundaries.get(n - 1)
        }
    }
}

// ============================================================================
// 3. DenseChainComplex — Pure-Std Dense Matrices (DGA/Homology)
// ============================================================================

/// A Z-graded chain complex over f64 vectors.
///
/// The differentials d_n: C_n -> C_{n-1} satisfy d² = 0.
/// Stored as dense matrices (Vec<Vec<f64>>).
///
/// Originally from `l031/categorical_algebra.rs`.
#[derive(Debug, Clone)]
pub struct DenseChainComplex {
    /// Boundary maps d_n: C_n -> C_{n-1}, stored as dense matrices.
    /// differentials[i] maps degree (i+min_degree) -> degree (i+min_degree-1).
    /// Each matrix is row-major: differentials[i][row][col].
    pub differentials: Vec<Vec<Vec<f64>>>,
    /// Dimensions of each chain group C_n, indexed from min_degree.
    pub dimensions: Vec<usize>,
    /// Minimum degree in the complex.
    pub min_degree: i32,
}

impl DenseChainComplex {
    /// Constructs a new chain complex, validating d² = 0.
    pub fn new(
        differentials: Vec<Vec<Vec<f64>>>,
        dimensions: Vec<usize>,
        min_degree: i32,
    ) -> Result<Self, &'static str> {
        // Validate dimensions match differentials
        if differentials.len() + 1 != dimensions.len() && !differentials.is_empty() {
            return Err("Number of differentials must be one less than number of chain groups");
        }

        // Validate matrix dimensions
        for (i, d) in differentials.iter().enumerate() {
            if i + 1 >= dimensions.len() {
                return Err("Differential index out of range");
            }
            let expected_rows = dimensions[i];
            let expected_cols = dimensions[i + 1];

            if d.len() != expected_rows {
                return Err("Differential has wrong number of rows");
            }
            for row in d {
                if row.len() != expected_cols {
                    return Err("Differential row has wrong number of columns");
                }
            }
        }

        let complex = Self {
            differentials,
            dimensions,
            min_degree,
        };

        // Verify d² = 0
        if !complex.verify_d_squared(1e-10) {
            return Err("d squared is not zero");
        }

        Ok(complex)
    }

    /// Verifies that d_{n-1} circ d_n = 0 for all n within the given tolerance.
    pub fn verify_d_squared(&self, tol: f64) -> bool {
        if self.differentials.len() < 2 {
            return true;
        }

        for i in 0..self.differentials.len() - 1 {
            let d_low = &self.differentials[i];
            let d_high = &self.differentials[i + 1];

            let composition = dense_matrix_multiply(d_low, d_high);

            for row in &composition {
                for &val in row {
                    if val.abs() > tol {
                        return false;
                    }
                }
            }
        }

        true
    }

    /// Returns the degree range (min, max) of the complex.
    pub fn degree_range(&self) -> (i32, i32) {
        let max_degree = self.min_degree + (self.dimensions.len() as i32) - 1;
        (self.min_degree, max_degree)
    }

    /// Returns the dimension of the chain group C_n.
    pub fn chain_group_dim(&self, n: i32) -> usize {
        let idx = (n - self.min_degree) as usize;
        if idx < self.dimensions.len() {
            self.dimensions[idx]
        } else {
            0
        }
    }
}

/// Dense matrix multiplication (pure std, no external crates).
pub fn dense_matrix_multiply(a: &[Vec<f64>], b: &[Vec<f64>]) -> Vec<Vec<f64>> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }

    let m = a.len();
    let k = a[0].len();
    let n = if b.is_empty() { 0 } else { b[0].len() };

    if k == 0 || b.len() != k {
        return vec![vec![0.0; n]; m];
    }

    let mut result = vec![vec![0.0; n]; m];
    for i in 0..m {
        for j in 0..n {
            let mut sum = 0.0;
            for l in 0..k {
                sum += a[i][l] * b[l][j];
            }
            result[i][j] = sum;
        }
    }
    result
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ordinal_chain_complex_valid() {
        let boundaries = vec![
            BoundaryMap {
                source_tier: 1,
                target_tier: 2,
                lambda_ranges: vec![(1, 10)],
                morphism_type: MorphismType::Compute,
            },
            BoundaryMap {
                source_tier: 2,
                target_tier: 3,
                lambda_ranges: vec![(11, 20)],
                morphism_type: MorphismType::Compute,
            },
        ];

        let complex = OrdinalChainComplex::new(boundaries);
        assert!(complex.is_ok());
    }

    #[test]
    fn test_matrix_chain_complex() {
        let d1 = DMatrix::from_row_slice(1, 2, &[1.0, -1.0]);
        let cc = MatrixChainComplex::new(vec![d1]);

        assert_eq!(cc.dim(0), 1);
        assert_eq!(cc.dim(1), 2);
    }

    #[test]
    fn test_dense_chain_complex_d_squared() {
        let differentials = vec![vec![vec![1.0, -1.0]]];
        let dimensions = vec![1, 2];
        let complex = DenseChainComplex::new(differentials, dimensions, 0).unwrap();
        assert!(complex.verify_d_squared(1e-10));
    }

    #[test]
    fn test_dense_matrix_multiply() {
        let a = vec![vec![1.0, 2.0], vec![3.0, 4.0]];
        let b = vec![vec![5.0, 6.0], vec![7.0, 8.0]];
        let c = dense_matrix_multiply(&a, &b);

        assert_eq!(c[0][0], 19.0);
        assert_eq!(c[0][1], 22.0);
        assert_eq!(c[1][0], 43.0);
        assert_eq!(c[1][1], 50.0);
    }
}


//! CODEX-1: Structural / Hypergraph Base (Analyst Role)
//!
//! The Analyst's structural foundation. Bridges the Lambda Tower (Λ171–Λ420)
//! to hypergraph-based structural analysis.
//!
//! Builds a hypergraph representation of an ATP module where nodes are
//! declarations and hyperedges connect declarations that share types.

use crate::compiler::parser::{AtpModule, Declaration};
use std::collections::{HashMap, HashSet};

/// A hypergraph node representing a declaration.
#[derive(Debug, Clone)]
pub struct HypergraphNode {
    /// Index of the declaration.
    pub index: usize,
    /// Name of the declaration.
    pub name: String,
    /// Kind of declaration.
    pub kind: &'static str,
    /// Types referenced by this declaration.
    pub referenced_types: Vec<String>,
}

/// A hyperedge connecting declarations that share a type.
#[derive(Debug, Clone)]
pub struct Hyperedge {
    /// The shared type name.
    pub shared_type: String,
    /// Indices of declarations connected by this edge.
    pub connected_nodes: Vec<usize>,
}

/// Structural hypergraph of an ATP module.
#[derive(Debug, Clone, Default)]
pub struct StructuralHypergraph {
    /// Nodes (one per declaration).
    pub nodes: Vec<HypergraphNode>,
    /// Hyperedges (one per shared type).
    pub edges: Vec<Hyperedge>,
    /// Number of connected components in the hypergraph.
    pub connected_components: usize,
    /// Maximum hyperedge degree (most-shared type).
    pub max_edge_degree: usize,
    /// Density: edges / nodes.
    pub density: f64,
}

/// Extract referenced types from a declaration.
fn extract_types(decl: &Declaration) -> Vec<String> {
    match decl {
        Declaration::Manifold(m) => vec![m.name.clone()],
        Declaration::Morphism(m) => vec![
            m.source.base_name().to_string(),
            m.target.base_name().to_string(),
        ],
        Declaration::Sheaf(s) => vec![s.name.clone()],
        Declaration::Adjunction(a) => vec![
            a.left.source.base_name().to_string(),
            a.left.target.base_name().to_string(),
            a.right.source.base_name().to_string(),
            a.right.target.base_name().to_string(),
        ],
        Declaration::Orbit(o) => vec![
            o.source.base_name().to_string(),
            o.target.base_name().to_string(),
        ],
        Declaration::Functor(f) => vec![f.source_cat.clone(), f.target_cat.clone()],
        Declaration::NaturalTransformation(nt) => {
            vec![nt.source_functor.clone(), nt.target_functor.clone()]
        }
        Declaration::Category(c) => c.objects.clone(),
        Declaration::Operator(op) => vec![
            op.source.base_name().to_string(),
            op.target.base_name().to_string(),
        ],
        Declaration::Cohomology(ch) => vec![
            ch.source.base_name().to_string(),
            ch.target.base_name().to_string(),
        ],
        Declaration::Bundle(b) => vec![
            b.fiber.base_name().to_string(),
            b.base.base_name().to_string(),
        ],
        Declaration::Tensor(t) => t.params.clone(),
        Declaration::Topos(t) => t.objects.clone(),
        Declaration::Presheaf(p) => vec![p.name.clone()],
        Declaration::Operad(o) => vec![o.name.clone()],
        Declaration::Network(n) => n.nodes.clone(),
        Declaration::Deploy(d) => vec![d.morphism.clone(), d.target_node.clone()],
    }
}

/// Build a structural hypergraph from an ATP module.
///
/// CODEX-1 (Analyst): structural / hypergraph base.
/// Nodes = declarations, hyperedges = shared type references.
pub fn build_structural_hypergraph(module: &AtpModule) -> StructuralHypergraph {
    let mut nodes = Vec::new();
    let mut type_to_nodes: HashMap<String, Vec<usize>> = HashMap::new();

    module
        .declarations
        .iter()
        .enumerate()
        .for_each(|(i, decl)| {
            let (kind, name) = match decl {
                Declaration::Manifold(m) => ("manifold", m.name.clone()),
                Declaration::Morphism(m) => ("morphism", m.name.clone()),
                Declaration::Sheaf(s) => ("sheaf", s.name.clone()),
                Declaration::Adjunction(a) => ("adjunction", a.name.clone()),
                Declaration::Orbit(o) => ("orbit", o.name.clone()),
                Declaration::Functor(f) => ("functor", f.name.clone()),
                Declaration::NaturalTransformation(nt) => {
                    ("natural_transformation", nt.name.clone())
                }
                Declaration::Category(c) => ("category", c.name.clone()),
                Declaration::Operator(op) => ("operator", op.name.clone()),
                Declaration::Cohomology(ch) => ("cohomology", ch.name.clone()),
                Declaration::Bundle(b) => ("bundle", b.name.clone()),
                Declaration::Tensor(t) => ("tensor", t.name.clone()),
                Declaration::Topos(t) => ("topos", t.name.clone()),
                Declaration::Presheaf(p) => ("presheaf", p.name.clone()),
                Declaration::Operad(o) => ("operad", o.name.clone()),
                Declaration::Network(n) => ("network", n.name.clone()),
                Declaration::Deploy(d) => ("deploy", d.morphism.clone()),
            };

            let referenced_types = extract_types(decl);
            referenced_types.iter().for_each(|ty| {
                type_to_nodes.entry(ty.clone()).or_default().push(i);
            });

            nodes.push(HypergraphNode {
                index: i,
                name,
                kind,
                referenced_types,
            });
        });

    // Build hyperedges for types shared by 2+ declarations.
    let edges: Vec<Hyperedge> = type_to_nodes
        .into_iter()
        .filter(|(_, indices)| indices.len() >= 2)
        .map(|(shared_type, connected_nodes)| Hyperedge {
            shared_type,
            connected_nodes,
        })
        .collect();

    let max_edge_degree = edges
        .iter()
        .map(|e| e.connected_nodes.len())
        .max()
        .unwrap_or(0);

    // Connected components via union-find on edges.
    let n = nodes.len();
    let connected_components = if n == 0 {
        0
    } else {
        let mut parent: Vec<usize> = (0..n).collect();
        fn find(p: &mut [usize], x: usize) -> usize {
            if p[x] != x {
                p[x] = find(p, p[x]);
            }
            p[x]
        }
        edges.iter().for_each(|edge| {
            if edge.connected_nodes.len() >= 2 {
                let root = find(&mut parent, edge.connected_nodes[0]);
                edge.connected_nodes[1..].iter().for_each(|&idx| {
                    let r = find(&mut parent, idx);
                    if root != r {
                        parent[r] = root;
                    }
                });
            }
        });
        let mut roots = HashSet::new();
        (0..n).for_each(|i| {
            roots.insert(find(&mut parent, i));
        });
        roots.len()
    };

    let density = if n > 0 {
        edges.len() as f64 / n as f64
    } else {
        0.0
    };

    StructuralHypergraph {
        nodes,
        edges,
        connected_components,
        max_edge_degree,
        density,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let hg = build_structural_hypergraph(&module);
        assert_eq!(hg.nodes.len(), 0);
        assert_eq!(hg.edges.len(), 0);
    }

    #[test]
    fn test_shared_type_creates_edge() {
        let src = "\
            morphism f : A -> B where\n  f(x) = g(x)\n  proof p : ok\n\
            morphism g : B -> C where\n  g(x) = h(x)\n  proof q : ok\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let hg = build_structural_hypergraph(&module);
        assert_eq!(hg.nodes.len(), 2);
        // B is shared between both morphisms.
        assert!(!hg.edges.is_empty());
    }
}


//! CODEX-3: Category / Higher-Arity Structure (Analyst Role)
//!
//! Analyzes the categorical layer of an ATP module — counting
//! objects, morphisms, and higher-arity structures (functors,
//! natural transformations, adjunctions). Computes category-theoretic
//! metrics: morphism density, functor-to-category ratio, arity spectrum.

use crate::compiler::parser::{AtpModule, Declaration};

/// Category-theoretic analysis from the Analyst perspective.
#[derive(Debug, Clone, Default)]
pub struct CategoryAnalysis {
    /// Number of 0-cells (objects): manifolds + category objects.
    pub object_count: usize,
    /// Number of 1-cells (arrows): morphisms + operators.
    pub arrow_count: usize,
    /// Number of 2-cells (transformations): functors + natural transformations.
    pub two_cell_count: usize,
    /// Number of 3-cells (meta): adjunctions.
    pub three_cell_count: usize,
    /// Maximum categorical arity present (0=objects only, 1=arrows, 2=functors, 3=adjunctions).
    pub max_arity: u8,
    /// Arrow density: arrows / objects (how connected the categorical structure is).
    pub arrow_density: f64,
    /// Higher-arity ratio: (2-cells + 3-cells) / (0-cells + 1-cells).
    pub higher_arity_ratio: f64,
}

/// Analyze the categorical structure of an ATP module.
///
/// CODEX-3 (Analyst): category / higher-arity structure.
pub fn analyze_category_structure(module: &AtpModule) -> CategoryAnalysis {
    let mut ca = CategoryAnalysis::default();

    module.declarations.iter().for_each(|decl| match decl {
        Declaration::Manifold(_) => ca.object_count += 1,
        Declaration::Category(c) => ca.object_count += c.objects.len().max(1),
        Declaration::Sheaf(_)
        | Declaration::Presheaf(_)
        | Declaration::Bundle(_)
        | Declaration::Topos(_)
        | Declaration::Operad(_) => ca.object_count += 1,
        Declaration::Morphism(_)
        | Declaration::Operator(_)
        | Declaration::Orbit(_)
        | Declaration::Cohomology(_) => ca.arrow_count += 1,
        Declaration::Functor(_) | Declaration::NaturalTransformation(_) => ca.two_cell_count += 1,
        Declaration::Adjunction(_) => ca.three_cell_count += 1,
        Declaration::Tensor(_) | Declaration::Network(_) | Declaration::Deploy(_) => {}
    });

    // Max arity.
    ca.max_arity = if ca.three_cell_count > 0 {
        3
    } else if ca.two_cell_count > 0 {
        2
    } else if ca.arrow_count > 0 {
        1
    } else {
        0
    };

    // Arrow density.
    ca.arrow_density = if ca.object_count > 0 {
        ca.arrow_count as f64 / ca.object_count as f64
    } else {
        0.0
    };

    // Higher-arity ratio.
    let lower = ca.object_count + ca.arrow_count;
    ca.higher_arity_ratio = if lower > 0 {
        (ca.two_cell_count + ca.three_cell_count) as f64 / lower as f64
    } else {
        0.0
    };

    ca
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let ca = analyze_category_structure(&module);
        assert_eq!(ca.max_arity, 0);
        assert_eq!(ca.object_count, 0);
    }

    #[test]
    fn test_manifold_and_morphism() {
        let src = "\
            manifold A : Dim(2) where\n  section x : A\n  proof p : ok\n\
            morphism f : A -> B where\n  f(x) = g(x)\n  proof q : ok\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let ca = analyze_category_structure(&module);
        assert_eq!(ca.object_count, 1);
        assert_eq!(ca.arrow_count, 1);
        assert_eq!(ca.max_arity, 1);
        assert!((ca.arrow_density - 1.0).abs() < 1e-9);
    }

    #[test]
    fn test_higher_arity() {
        let src = "\
            manifold M : Dim(1) where\n  section x : M\n  proof p : ok\n\
            functor F : C -> D where\n  object A -> B\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let ca = analyze_category_structure(&module);
        assert_eq!(ca.two_cell_count, 1);
        assert_eq!(ca.max_arity, 2);
    }
}


//! CODEX-4: Temporal / Information Flow (Analyst Role)
//!
//! Analyzes information flow through an ATP module — tracing how types
//! propagate from source to target across morphisms/operators. Detects
//! flow chains, sinks, sources, and information bottlenecks.

use crate::compiler::parser::{AtpModule, Declaration};
use std::collections::{HashMap, HashSet};

/// Information flow analysis from the Analyst perspective.
#[derive(Debug, Clone, Default)]
pub struct TemporalFlowAnalysis {
    /// Source types: appear only in source position of arrows.
    pub source_only_types: Vec<String>,
    /// Sink types: appear only in target position of arrows.
    pub sink_only_types: Vec<String>,
    /// Bridging types: appear in both source and target positions.
    pub bridging_types: Vec<String>,
    /// Maximum flow chain length (longest A→B→C→... path).
    pub max_chain_length: usize,
    /// Total number of directed edges (arrow declarations).
    pub directed_edge_count: usize,
    /// Information flow density: edges / unique types.
    pub flow_density: f64,
}

/// Analyze temporal / information flow in an ATP module.
///
/// CODEX-4 (Analyst): temporal / information flow.
/// Traces type propagation across morphisms and operators.
pub fn analyze_temporal_flow(module: &AtpModule) -> TemporalFlowAnalysis {
    let mut tfa = TemporalFlowAnalysis::default();
    let mut sources = HashSet::new();
    let mut targets = HashSet::new();
    let mut adjacency: HashMap<String, Vec<String>> = HashMap::new();

    // Collect directed edges from arrows.
    module.declarations.iter().for_each(|decl| match decl {
        Declaration::Morphism(m) => {
            sources.insert(m.source.base_name().to_string());
            targets.insert(m.target.base_name().to_string());
            adjacency
                .entry(m.source.base_name().to_string())
                .or_default()
                .push(m.target.base_name().to_string());
            tfa.directed_edge_count += 1;
        }
        Declaration::Operator(op) => {
            sources.insert(op.source.base_name().to_string());
            targets.insert(op.target.base_name().to_string());
            adjacency
                .entry(op.source.base_name().to_string())
                .or_default()
                .push(op.target.base_name().to_string());
            tfa.directed_edge_count += 1;
        }
        Declaration::Orbit(o) => {
            sources.insert(o.source.base_name().to_string());
            targets.insert(o.target.base_name().to_string());
            adjacency
                .entry(o.source.base_name().to_string())
                .or_default()
                .push(o.target.base_name().to_string());
            tfa.directed_edge_count += 1;
        }
        Declaration::Cohomology(ch) => {
            sources.insert(ch.source.base_name().to_string());
            targets.insert(ch.target.base_name().to_string());
            adjacency
                .entry(ch.source.base_name().to_string())
                .or_default()
                .push(ch.target.base_name().to_string());
            tfa.directed_edge_count += 1;
        }
        _ => {}
    });

    // Source-only: in sources but not targets.
    tfa.source_only_types = sources.difference(&targets).cloned().collect();
    tfa.source_only_types.sort();

    // Sink-only: in targets but not sources.
    tfa.sink_only_types = targets.difference(&sources).cloned().collect();
    tfa.sink_only_types.sort();

    // Bridging: in both.
    tfa.bridging_types = sources.intersection(&targets).cloned().collect();
    tfa.bridging_types.sort();

    // Max chain length via DFS.
    let all_types: HashSet<_> = sources.union(&targets).cloned().collect();
    let max_chain = all_types.iter().fold(0, |acc, start| {
        let mut visited = HashSet::new();
        let depth = dfs_chain_length(start, &adjacency, &mut visited);
        acc.max(depth)
    });
    tfa.max_chain_length = max_chain;

    tfa.flow_density = if all_types.is_empty() {
        0.0
    } else {
        tfa.directed_edge_count as f64 / all_types.len() as f64
    };

    tfa
}

fn dfs_chain_length(
    node: &str,
    adj: &HashMap<String, Vec<String>>,
    visited: &mut HashSet<String>,
) -> usize {
    if !visited.insert(node.to_string()) {
        return 0;
    }
    let max_child = adj
        .get(node)
        .map(|neighbors| {
            neighbors
                .iter()
                .map(|n| dfs_chain_length(n, adj, visited))
                .max()
                .unwrap_or(0)
        })
        .unwrap_or(0);
    visited.remove(node);
    1 + max_child
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let tfa = analyze_temporal_flow(&module);
        assert_eq!(tfa.directed_edge_count, 0);
    }

    #[test]
    fn test_chain_detection() {
        let src = "\
            morphism f : A -> B where\n  f(x) = g(x)\n  proof p : ok\n\
            morphism g : B -> C where\n  g(x) = h(x)\n  proof q : ok\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let tfa = analyze_temporal_flow(&module);
        assert_eq!(tfa.directed_edge_count, 2);
        assert_eq!(tfa.max_chain_length, 3); // A→B→C = 3 nodes
        assert!(tfa.source_only_types.contains(&"A".to_string()));
        assert!(tfa.sink_only_types.contains(&"C".to_string()));
        assert!(tfa.bridging_types.contains(&"B".to_string()));
    }
}


//! CODEX-5: Creativity / Generation (Cartographer Role)
//!
//! Measures the creative potential of an ATP module — how many novel
//! constructions or structural patterns are present. Detects unusual
//! declaration combinations, high-arity compositions, and generative
//! patterns (orbits feeding back, adjunctions creating dualities).

use crate::compiler::parser::{AtpModule, Declaration};

/// Creativity analysis from the Cartographer perspective.
#[derive(Debug, Clone, Default)]
pub struct CreativityAnalysis {
    /// Number of generative patterns detected.
    pub generative_pattern_count: usize,
    /// Number of feedback loops (orbits with source == target).
    pub feedback_loop_count: usize,
    /// Number of duality generators (adjunctions).
    pub duality_generator_count: usize,
    /// Number of structural rewrite seeds (operads).
    pub rewrite_seed_count: usize,
    /// Novelty score: ratio of uncommon constructs to total declarations.
    pub novelty_score: f64,
    /// Whether the module has generative potential.
    pub has_generative_potential: bool,
}

/// Analyze the creative/generative potential of an ATP module.
///
/// CODEX-5 (Cartographer): creativity / generation.
pub fn analyze_creativity(module: &AtpModule) -> CreativityAnalysis {
    let mut ca = CreativityAnalysis::default();
    let mut uncommon_count = 0usize;

    module.declarations.iter().for_each(|decl| match decl {
        Declaration::Orbit(o) => {
            ca.generative_pattern_count += 1;
            if o.source.base_name() == o.target.base_name() {
                ca.feedback_loop_count += 1;
            }
        }
        Declaration::Adjunction(_) => {
            ca.duality_generator_count += 1;
            ca.generative_pattern_count += 1;
        }
        Declaration::Operad(_) => {
            ca.rewrite_seed_count += 1;
            ca.generative_pattern_count += 1;
            uncommon_count += 1;
        }
        Declaration::NaturalTransformation(_) => {
            ca.generative_pattern_count += 1;
            uncommon_count += 1;
        }
        Declaration::Topos(_) => uncommon_count += 1,
        Declaration::Cohomology(_) => uncommon_count += 1,
        _ => {}
    });

    ca.novelty_score = if module.declarations.is_empty() {
        0.0
    } else {
        uncommon_count as f64 / module.declarations.len() as f64
    };

    ca.has_generative_potential = ca.generative_pattern_count > 0;
    ca
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let ca = analyze_creativity(&module);
        assert!(!ca.has_generative_potential);
        assert_eq!(ca.novelty_score, 0.0);
    }

    #[test]
    fn test_orbit_generative() {
        use crate::compiler::lexer::tokenize;
        use crate::compiler::parser::parse;
        let src = "orbit feedback : A -> A where\n  feedback(x) = step(x)\n  proof p : ok";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let ca = analyze_creativity(&module);
        assert!(ca.has_generative_potential);
        assert_eq!(ca.feedback_loop_count, 1);
    }
}


//! CODEX-6: Cognitive / Scaffolding / Narrative (Cartographer Role)
//!
//! Evaluates how well an ATP module supports cognitive understanding.
//! Measures scaffolding quality: does the module have a clear narrative
//! arc (foundation → construction → verification)? Are declarations
//! properly scaffolded with proofs?

use crate::compiler::parser::{AtpModule, Declaration};

/// Narrative phase of a declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NarrativePhase {
    /// Setup: foundational objects (manifolds, categories).
    Foundation,
    /// Build: constructive relations (morphisms, functors, sheaves).
    Construction,
    /// Verify: proof-heavy, consistency (adjunctions, cohomology).
    Verification,
    /// Deploy: operational infrastructure (networks, deploys, tensors).
    Deployment,
}

/// Cognitive scaffolding analysis from the Cartographer perspective.
#[derive(Debug, Clone, Default)]
pub struct CognitiveScaffoldingAnalysis {
    /// Number of declarations in foundation phase.
    pub foundation_count: usize,
    /// Number of declarations in construction phase.
    pub construction_count: usize,
    /// Number of declarations in verification phase.
    pub verification_count: usize,
    /// Number of declarations in deployment phase.
    pub deployment_count: usize,
    /// Whether the narrative arc is well-ordered (foundation before construction
    /// before verification before deployment).
    pub has_ordered_narrative: bool,
    /// Scaffolding score: fraction of declarations that have at least one proof.
    pub scaffolding_score: f64,
}

fn classify_phase(decl: &Declaration) -> NarrativePhase {
    match decl {
        Declaration::Manifold(_) | Declaration::Category(_) => NarrativePhase::Foundation,
        Declaration::Morphism(_)
        | Declaration::Operator(_)
        | Declaration::Functor(_)
        | Declaration::NaturalTransformation(_)
        | Declaration::Sheaf(_)
        | Declaration::Presheaf(_)
        | Declaration::Bundle(_) => NarrativePhase::Construction,
        Declaration::Adjunction(_)
        | Declaration::Cohomology(_)
        | Declaration::Orbit(_)
        | Declaration::Topos(_)
        | Declaration::Operad(_) => NarrativePhase::Verification,
        Declaration::Network(_) | Declaration::Deploy(_) | Declaration::Tensor(_) => {
            NarrativePhase::Deployment
        }
    }
}

fn has_proof(decl: &Declaration) -> bool {
    match decl {
        Declaration::Manifold(m) => !m.proofs.is_empty(),
        Declaration::Morphism(m) => !m.proofs.is_empty(),
        Declaration::Sheaf(s) => !s.proofs.is_empty(),
        Declaration::Adjunction(_) => true, // unit + counit are proofs
        Declaration::Orbit(o) => !o.proofs.is_empty(),
        Declaration::Category(c) => !c.proofs.is_empty(),
        Declaration::Cohomology(ch) => !ch.proofs.is_empty(),
        Declaration::Operator(op) => !op.proofs.is_empty(),
        Declaration::Bundle(b) => !b.proofs.is_empty(),
        Declaration::Topos(t) => !t.proofs.is_empty(),
        Declaration::Presheaf(p) => !p.proofs.is_empty(),
        Declaration::Operad(o) => !o.proofs.is_empty(),
        Declaration::Tensor(_) => true, // disjointness proof implicit
        _ => false,
    }
}

/// Analyze cognitive scaffolding and narrative structure.
///
/// CODEX-6 (Cartographer): cognitive / scaffolding / narrative.
pub fn analyze_cognitive_scaffolding(module: &AtpModule) -> CognitiveScaffoldingAnalysis {
    let mut csa = CognitiveScaffoldingAnalysis::default();
    let mut phases: Vec<NarrativePhase> = Vec::new();
    let mut proven_count = 0usize;

    module.declarations.iter().for_each(|decl| {
        let phase = classify_phase(decl);
        match phase {
            NarrativePhase::Foundation => csa.foundation_count += 1,
            NarrativePhase::Construction => csa.construction_count += 1,
            NarrativePhase::Verification => csa.verification_count += 1,
            NarrativePhase::Deployment => csa.deployment_count += 1,
        }
        phases.push(phase);
        if has_proof(decl) {
            proven_count += 1;
        }
    });

    // Check narrative ordering: all foundation phases come before all
    // construction, which come before all verification, which come before deployment.
    let mut max_phase_seen = 0u8;
    csa.has_ordered_narrative = true;
    phases.iter().for_each(|phase| {
        let p = match phase {
            NarrativePhase::Foundation => 0,
            NarrativePhase::Construction => 1,
            NarrativePhase::Verification => 2,
            NarrativePhase::Deployment => 3,
        };
        if p < max_phase_seen {
            csa.has_ordered_narrative = false;
        }
        max_phase_seen = max_phase_seen.max(p);
    });

    csa.scaffolding_score = if module.declarations.is_empty() {
        1.0
    } else {
        proven_count as f64 / module.declarations.len() as f64
    };

    csa
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let csa = analyze_cognitive_scaffolding(&module);
        assert_eq!(csa.scaffolding_score, 1.0);
        assert!(csa.has_ordered_narrative);
    }

    #[test]
    fn test_ordered_narrative() {
        let src = "\
            manifold M : Dim(1) where\n  section x : M\n  proof p : ok\n\
            morphism f : M -> N where\n  f(x) = g(x)\n  proof q : ok\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let csa = analyze_cognitive_scaffolding(&module);
        assert!(csa.has_ordered_narrative);
        assert_eq!(csa.foundation_count, 1);
        assert_eq!(csa.construction_count, 1);
    }
}


//! CODEX-7: Modality — Necessity, Possibility (Cartographer Role)
//!
//! Analyzes modal structure of an ATP module. In the AutoP framework,
//! modality manifests as:
//! - Necessity (□): proofs, invariant properties, preservation statements.
//! - Possibility (◇): existential sections, orbit existence, deploy targets.
//!
//! Computes the modal balance (necessity vs possibility) of a module.

use crate::compiler::parser::{AtpModule, Declaration};

/// A modal assertion.
#[derive(Debug, Clone)]
pub struct ModalAssertion {
    /// Owning declaration name.
    pub declaration_name: String,
    /// Kind: "necessity" or "possibility".
    pub modality: ModalKind,
    /// Source of the modal assertion (proof label, section name, etc.).
    pub source: String,
}

/// Modal kind.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ModalKind {
    /// □ — must hold in all contexts.
    Necessity,
    /// ◇ — exists in some context.
    Possibility,
}

/// Modal analysis from the Cartographer perspective.
#[derive(Debug, Clone, Default)]
pub struct ModalityAnalysis {
    /// Total necessity assertions (proofs, invariants).
    pub necessity_count: usize,
    /// Total possibility assertions (sections, existential constructs).
    pub possibility_count: usize,
    /// Modal balance: necessity / (necessity + possibility). 1.0 = all necessary, 0.0 = all possible.
    pub modal_balance: f64,
    /// Detailed modal assertions.
    pub assertions: Vec<ModalAssertion>,
}

/// Analyze the modal structure of an ATP module.
///
/// CODEX-7 (Cartographer): modality (necessity, possibility).
pub fn analyze_modality(module: &AtpModule) -> ModalityAnalysis {
    let mut ma = ModalityAnalysis::default();

    module.declarations.iter().for_each(|decl| {
        match decl {
            Declaration::Manifold(m) => {
                // Sections are possibility (existence).
                m.sections.iter().for_each(|sec| {
                    ma.possibility_count += 1;
                    ma.assertions.push(ModalAssertion {
                        declaration_name: m.name.clone(),
                        modality: ModalKind::Possibility,
                        source: format!("section:{}", sec.name),
                    });
                });
                // Proofs are necessity (must hold).
                m.proofs.iter().for_each(|proof| {
                    ma.necessity_count += 1;
                    ma.assertions.push(ModalAssertion {
                        declaration_name: m.name.clone(),
                        modality: ModalKind::Necessity,
                        source: format!("proof:{}", proof.name),
                    });
                });
            }
            Declaration::Morphism(m) => {
                m.proofs.iter().for_each(|proof| {
                    ma.necessity_count += 1;
                    ma.assertions.push(ModalAssertion {
                        declaration_name: m.name.clone(),
                        modality: ModalKind::Necessity,
                        source: format!("proof:{}", proof.name),
                    });
                });
            }
            Declaration::Sheaf(s) => {
                s.sections.iter().for_each(|sec| {
                    ma.possibility_count += 1;
                    ma.assertions.push(ModalAssertion {
                        declaration_name: s.name.clone(),
                        modality: ModalKind::Possibility,
                        source: format!("section:{}", sec.name),
                    });
                });
                s.proofs.iter().for_each(|proof| {
                    ma.necessity_count += 1;
                    ma.assertions.push(ModalAssertion {
                        declaration_name: s.name.clone(),
                        modality: ModalKind::Necessity,
                        source: format!("proof:{}", proof.name),
                    });
                });
            }
            Declaration::Adjunction(a) => {
                // Unit and counit are necessity.
                ma.necessity_count += 2;
                ma.assertions.push(ModalAssertion {
                    declaration_name: a.name.clone(),
                    modality: ModalKind::Necessity,
                    source: "unit".into(),
                });
                ma.assertions.push(ModalAssertion {
                    declaration_name: a.name.clone(),
                    modality: ModalKind::Necessity,
                    source: "counit".into(),
                });
            }
            Declaration::Orbit(o) => {
                // Orbit existence is possibility; orbit proofs are necessity.
                ma.possibility_count += 1;
                ma.assertions.push(ModalAssertion {
                    declaration_name: o.name.clone(),
                    modality: ModalKind::Possibility,
                    source: "orbit_existence".into(),
                });
                o.proofs.iter().for_each(|proof| {
                    ma.necessity_count += 1;
                    ma.assertions.push(ModalAssertion {
                        declaration_name: o.name.clone(),
                        modality: ModalKind::Necessity,
                        source: format!("proof:{}", proof.name),
                    });
                });
            }
            Declaration::Category(c) => {
                c.proofs.iter().for_each(|proof| {
                    ma.necessity_count += 1;
                    ma.assertions.push(ModalAssertion {
                        declaration_name: c.name.clone(),
                        modality: ModalKind::Necessity,
                        source: format!("proof:{}", proof.name),
                    });
                });
            }
            Declaration::Deploy(d) => {
                // Deploy is possibility (can deploy morphism).
                ma.possibility_count += 1;
                ma.assertions.push(ModalAssertion {
                    declaration_name: d.morphism.clone(),
                    modality: ModalKind::Possibility,
                    source: format!("deploy_to:{}", d.target_node),
                });
            }
            _ => {}
        }
    });

    let total = ma.necessity_count + ma.possibility_count;
    ma.modal_balance = if total > 0 {
        ma.necessity_count as f64 / total as f64
    } else {
        0.5 // perfectly balanced (vacuous)
    };

    ma
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let ma = analyze_modality(&module);
        assert_eq!(ma.necessity_count, 0);
        assert_eq!(ma.modal_balance, 0.5);
    }

    #[test]
    fn test_manifold_sections_and_proofs() {
        let src = "manifold M : Dim(2) where\n  section x : M\n  proof p : bounded";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let ma = analyze_modality(&module);
        assert_eq!(ma.possibility_count, 1); // section
        assert_eq!(ma.necessity_count, 1); // proof
        assert!((ma.modal_balance - 0.5).abs() < 1e-9);
    }
}


// --- yaml
// title: l000_core_types
// file_name: core_types.rs
// file_location: ~/anomalon_kernel/omega_core/src/ascent/lambdas/l000/core_types.rs
// status: Coal
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

//! # L000 — Core Types (Re-exported from `crate::types`)
//!
//! The fundamental ground field types the entire algebra is built over.
//! Canonical definitions live in `crate::types::*`. L000 re-exports them
//! so any consumer can import the full ground field from one path:
//!
//! ```rust
//! use crate::ascent::lambdas::l000::*;
//! ```
//!
//! ## Contents
//!
//! | Source | Types |
//! |--------|-------|
//! | `types::C64` | Complex number with full arithmetic |
//! | `types::category` | `Obj`, `Mor`, `FiniteCategory` |
//! | `types::ir` | `LiteralKind`, `Node`, `IR` |
//! | `types::quarantine` | `EpistemicState`, `PassiveState`, `ActiveState`, `Quarantine` |
//! | `types::topos` | `Functor`, `Presheaf`, `Adjunction` traits |

// Complex number — the scalar field
pub use crate::types::C64;

// Category theory primitives — objects and morphisms
pub use crate::types::category::{FiniteCategory, Mor, Obj};

// Intermediate representation — AST ground types
pub use crate::types::ir::{LiteralKind, Node, IR};

// Epistemic quarantine — type-level state separation
pub use crate::types::quarantine::{ActiveState, EpistemicState, PassiveState, Quarantine};

// Topos / Presheaf traits — categorical algebra
pub use crate::types::topos::{Adjunction, Functor, Presheaf};


// --- yaml
// title: l000_dependency
// file_name: dependency.rs
// file_location: ~/anomalon_kernel/omega_core/src/ascent/lambdas/l000/dependency.rs
// status: Coal
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

//! # L000 — Dependency Graph Types
//!
//! Node, edge, and audit types for the agent-skill dependency graph.
//! The dependency graph is a FinitePoset with section values.
//! Obstructions are edges where ‖δ_e(σ)‖₁ > 0.

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

use crate::ascent::algebra::lambdas::l000_1::heyting::DepStatus;
use crate::ascent::algebra::lambdas::l028::coboundary::{FinitePoset, Section};

// ============================================================================
// Dependency Graph Node Types
// ============================================================================

/// Node kind in the agent-skill dependency graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum DepNodeKind {
    Agent,
    Skill,
    Family,
    Representation,
}

/// A node in the agent-skill dependency graph.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DepNode {
    pub id: String,
    pub kind: DepNodeKind,
    pub tier: u8,
    pub status: DepStatus,
}

impl DepNode {
    /// Compute the section value: `(tier / 15) * status_weight`.
    pub fn section_value(&self) -> i64 {
        let normalized_tier = if self.tier > 15 { 15 } else { self.tier as i64 };
        (normalized_tier * 1000 / 15) * self.status.weight_i64()
    }
}

// ============================================================================
// Obstruction Types
// ============================================================================

/// Edge kind classifying the type of obstruction detected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ObstructionEdgeKind {
    /// Agent tier != skill tier
    TierMismatch,
    /// Diamond agent references Goo skill
    StatusInconsistency,
    /// Skill has incomplete RepSwitch
    MissingRepresentation,
    /// Skill with no agent reference
    OrphanNode,
    /// Skill violates family constraint
    FamilyViolation,
    /// Disk state != registry state
    RegistryDrift,
}

/// An obstruction = edge where `||delta_e(sigma)||_1 > 0`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SkillObstruction {
    pub source: String,
    pub target: String,
    pub delta: f64,
    pub edge_kind: ObstructionEdgeKind,
    pub description: String,
    /// Class key for Hardened Lambda deduplication.
    pub obstruction_class: String,
}

/// A resolved obstruction stored as an idempotent endofunctor.
/// Once registered, future audits auto-resolve matching obstructions.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HardenedLambda {
    pub obstruction_class: String,
    pub correction_description: String,
    pub affected_paths: Vec<String>,
    pub resolved_at: String,
}

/// Correction proposal (replaces autoskill's proposal format).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CorrectionProposal {
    pub obstruction: SkillObstruction,
    pub proposed_fix: String,
    pub target_file: String,
    pub confidence: f64,
    /// True if a Hardened Lambda already exists for this obstruction class.
    pub auto_resolvable: bool,
}

// ============================================================================
// Dependency Graph & Audit Result
// ============================================================================

/// The dependency graph as a FinitePoset with section values.
#[derive(Debug, Clone)]
pub struct DependencyGraph {
    pub poset: FinitePoset,
    pub section: Section,
    pub node_map: HashMap<String, DepNode>,
}

/// Full dependency audit result (companion to TowerAuditResult).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct DependencyAuditResult {
    pub total_nodes: usize,
    pub total_edges: usize,
    pub l1_norm: f64,
    pub per_bond_density: f64,
    pub obstructions: Vec<SkillObstruction>,
    pub orphan_skills: Vec<String>,
    pub missing_representations: Vec<String>,
    pub proposals: Vec<CorrectionProposal>,
    pub hardened_count: usize,
    pub trivially_resolved: Vec<String>,
    pub new_obstructions: Vec<String>,
}


//! # Double Slit Experiment Types — Ontology Layer
//!
//! This module consolidates double-slit interference result types used across
//! the Ascent Tower. Each variant represents a different measurement context.
//!
//! ## Variant Summary
//!
//! | Type | Context | Key Fields |
//! |------|---------|------------|
//! | `DoubleSlitResult` | Quantum walk interference | max_constructive/destructive, probs |
//! | `FalsificationDoubleSlitResult` | L1 vs QM comparison | pattern_l1/qm, deviations |
//!
//! ## Source Lambdas
//!
//! - `DoubleSlitResult`: Originally in `l058/double_slit_l1.rs`
//! - `FalsificationDoubleSlitResult`: Originally `DoubleSlitResult` in `l028/falsification.rs`

// ============================================================================
// 1. DoubleSlitResult — Quantum Walk Interference
// ============================================================================

/// Result of a double-slit experiment using quantum walk formalism.
///
/// Compares coherent (both-slits-open) quantum evolution against
/// incoherent classical mixture (single-slit distributions).
///
/// Originally in `l058/double_slit_l1.rs`.
#[derive(Debug, Clone)]
pub struct DoubleSlitResult {
    /// Maximum constructive interference: max(P_quantum - P_classical).
    pub max_constructive: f64,
    /// Maximum destructive interference: min(P_quantum - P_classical).
    pub max_destructive: f64,
    /// Whether measurable interference was detected.
    pub has_interference: bool,
    /// Probability distribution from coherent (both-slits) evolution.
    pub probs_quantum: Vec<(i64, f64)>,
    /// Probability distribution from incoherent (classical mixture) evolution.
    pub probs_classical: Vec<(i64, f64)>,
}

// ============================================================================
// 2. FalsificationDoubleSlitResult — L1 Framework vs QM Comparison
// ============================================================================

/// Result of double-slit interference test under L1 framework.
///
/// Compares L1 defect transport predictions with standard QM interference
/// pattern. Used for Planck-scale falsifiability tests.
///
/// Originally `DoubleSlitResult` in `l028/falsification.rs`.
#[derive(Debug, Clone)]
pub struct FalsificationDoubleSlitResult {
    /// Number of detector positions.
    pub n: usize,
    /// Interference pattern computed from L1 defect transport.
    pub pattern_l1: Vec<f64>,
    /// Standard QM interference pattern |psi_1 + psi_2|^2.
    pub pattern_qm: Vec<f64>,
    /// Maximum deviation between L1 and QM patterns.
    pub max_deviation: f64,
    /// Mean deviation across all detectors.
    pub mean_deviation: f64,
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_double_slit_result() {
        let result = DoubleSlitResult {
            max_constructive: 0.15,
            max_destructive: -0.12,
            has_interference: true,
            probs_quantum: vec![(0, 0.3), (1, 0.2), (-1, 0.2)],
            probs_classical: vec![(0, 0.25), (1, 0.25), (-1, 0.25)],
        };
        assert!(result.has_interference);
    }

    #[test]
    fn test_falsification_double_slit_result() {
        let result = FalsificationDoubleSlitResult {
            n: 10,
            pattern_l1: vec![0.1; 10],
            pattern_qm: vec![0.1; 10],
            max_deviation: 0.0,
            mean_deviation: 0.0,
        };
        assert_eq!(result.n, 10);
        assert!(result.max_deviation < 1e-10);
    }
}


//! ENC-1: Structural Foundations
//!
//! Domain: invariants, symmetries, equivalence classes, embeddings, morphisms, adjunctions.
//! Wires to kernels k01-k07.
//!
//! Extracts structural foundation metrics from an `AtpModule`:
//! declaration counts by kind, proof coverage, adjunction completeness.

use crate::compiler::parser::{AtpModule, Declaration};

/// Structural foundation extracted from an ATP module.
#[derive(Debug, Clone, Default)]
pub struct StructuralFoundation {
    /// Count of manifold declarations (0-simplices).
    pub manifold_count: usize,
    /// Count of morphism declarations (1-simplices / arrows).
    pub morphism_count: usize,
    /// Count of sheaf declarations.
    pub sheaf_count: usize,
    /// Count of adjunction declarations (dualities).
    pub adjunction_count: usize,
    /// Count of orbit declarations (blessed cycles).
    pub orbit_count: usize,
    /// Count of functor declarations.
    pub functor_count: usize,
    /// Count of natural transformation declarations.
    pub natural_transformation_count: usize,
    /// Count of category declarations.
    pub category_count: usize,
    /// Count of cohomology declarations.
    pub cohomology_count: usize,
    /// Count of operator declarations.
    pub operator_count: usize,
    /// Count of tensor declarations.
    pub tensor_count: usize,
    /// Count of bundle declarations.
    pub bundle_count: usize,
    /// Count of topos declarations.
    pub topos_count: usize,
    /// Count of presheaf declarations.
    pub presheaf_count: usize,
    /// Count of operad declarations.
    pub operad_count: usize,
    /// Count of network declarations.
    pub network_count: usize,
    /// Count of deploy declarations.
    pub deploy_count: usize,
    /// Total number of declarations.
    pub total_declarations: usize,
    /// Total number of proof blocks across all declarations.
    pub total_proofs: usize,
    /// Proof coverage ratio: proofs / declarations that require proofs.
    pub proof_coverage: f64,
    /// Number of unique type names referenced across all declarations.
    pub unique_type_count: usize,
}

/// Extract the structural foundation of an ATP module.
///
/// Corresponds to ENC-1 (invariants, symmetries, equivalence classes,
/// embeddings, morphisms, adjunctions). Wires to k01-k07 kernels.
pub fn extract_structural_foundation(module: &AtpModule) -> StructuralFoundation {
    let mut sf = StructuralFoundation::default();

    let mut proof_bearing_decls = 0usize;
    let mut type_names = std::collections::HashSet::new();

    module.declarations.iter().for_each(|decl| {
        sf.total_declarations += 1;
        match decl {
            Declaration::Manifold(m) => {
                sf.manifold_count += 1;
                sf.total_proofs += m.proofs.len();
                proof_bearing_decls += 1;
                type_names.insert(m.name.clone());
            }
            Declaration::Morphism(m) => {
                sf.morphism_count += 1;
                sf.total_proofs += m.proofs.len();
                proof_bearing_decls += 1;
                type_names.insert(m.source.base_name().to_string());
                type_names.insert(m.target.base_name().to_string());
            }
            Declaration::Sheaf(s) => {
                sf.sheaf_count += 1;
                sf.total_proofs += s.proofs.len();
                proof_bearing_decls += 1;
                type_names.insert(s.name.clone());
            }
            Declaration::Adjunction(a) => {
                sf.adjunction_count += 1;
                // Unit and counit count as proofs.
                sf.total_proofs += 2;
                proof_bearing_decls += 1;
                type_names.insert(a.left.source.base_name().to_string());
                type_names.insert(a.left.target.base_name().to_string());
                type_names.insert(a.right.source.base_name().to_string());
                type_names.insert(a.right.target.base_name().to_string());
            }
            Declaration::Tensor(t) => {
                sf.tensor_count += 1;
                sf.total_proofs += 1; // disjointness proof
                proof_bearing_decls += 1;
                t.params.iter().for_each(|p| {
                    type_names.insert(p.clone());
                });
            }
            Declaration::Orbit(o) => {
                sf.orbit_count += 1;
                sf.total_proofs += o.proofs.len();
                proof_bearing_decls += 1;
                type_names.insert(o.source.base_name().to_string());
                type_names.insert(o.target.base_name().to_string());
            }
            Declaration::Functor(f) => {
                sf.functor_count += 1;
                type_names.insert(f.source_cat.clone());
                type_names.insert(f.target_cat.clone());
            }
            Declaration::NaturalTransformation(nt) => {
                sf.natural_transformation_count += 1;
                type_names.insert(nt.source_functor.clone());
                type_names.insert(nt.target_functor.clone());
            }
            Declaration::Category(c) => {
                sf.category_count += 1;
                sf.total_proofs += c.proofs.len();
                proof_bearing_decls += 1;
                c.objects.iter().for_each(|obj| {
                    type_names.insert(obj.clone());
                });
            }
            Declaration::Cohomology(ch) => {
                sf.cohomology_count += 1;
                sf.total_proofs += ch.proofs.len();
                proof_bearing_decls += 1;
            }
            Declaration::Operator(op) => {
                sf.operator_count += 1;
                sf.total_proofs += op.proofs.len();
                proof_bearing_decls += 1;
            }
            Declaration::Bundle(b) => {
                sf.bundle_count += 1;
                sf.total_proofs += b.proofs.len();
                proof_bearing_decls += 1;
            }
            Declaration::Topos(t) => {
                sf.topos_count += 1;
                sf.total_proofs += t.proofs.len();
                proof_bearing_decls += 1;
            }
            Declaration::Presheaf(p) => {
                sf.presheaf_count += 1;
                sf.total_proofs += p.proofs.len();
                proof_bearing_decls += 1;
            }
            Declaration::Operad(o) => {
                sf.operad_count += 1;
                sf.total_proofs += o.proofs.len();
                proof_bearing_decls += 1;
            }
            Declaration::Network(n) => {
                sf.network_count += 1;
                n.nodes.iter().for_each(|node| {
                    type_names.insert(node.clone());
                });
            }
            Declaration::Deploy(_) => {
                sf.deploy_count += 1;
            }
        }
    });

    sf.unique_type_count = type_names.len();
    sf.proof_coverage = if proof_bearing_decls > 0 {
        sf.total_proofs as f64 / proof_bearing_decls as f64
    } else {
        1.0 // vacuously covered
    };

    sf
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let sf = extract_structural_foundation(&module);
        assert_eq!(sf.total_declarations, 0);
        assert_eq!(sf.proof_coverage, 1.0);
    }

    #[test]
    fn test_manifold_with_proof() {
        let tokens = tokenize("manifold M : Dim(3) where\n  section x : M\n  proof p : bounded");
        let module = parse(&tokens).unwrap();
        let sf = extract_structural_foundation(&module);
        assert_eq!(sf.manifold_count, 1);
        assert_eq!(sf.total_proofs, 1);
        assert_eq!(sf.total_declarations, 1);
        assert!(sf.proof_coverage >= 1.0);
    }

    #[test]
    fn test_mixed_declarations() {
        let src = "\
            manifold A : Dim(2) where\n  section x : A\n  proof p : ok\n\
            morphism f : A -> B where\n  f(x) = g(x)\n  proof q : invertible\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let sf = extract_structural_foundation(&module);
        assert_eq!(sf.manifold_count, 1);
        assert_eq!(sf.morphism_count, 1);
        assert_eq!(sf.total_declarations, 2);
        assert!(sf.unique_type_count >= 2);
    }
}


//! # Complexity — Unified Module Complexity Analysis
//!
//! Single-pass complexity analysis of an ATP module across three dimensions:
//!
//! 1. **Time/Space** (CODEX-2 Analyst): equation/proof counts (time proxy),
//!    unique types (space proxy), max type depth, proof/equation ratio.
//!
//! 2. **Information** (ENC-5): Shannon entropy of declaration-kind distribution,
//!    Kolmogorov complexity proxy (serialized byte length / declarations).
//!
//! 3. **Representational**: declaration diversity (how many distinct kinds used).
//!
//! This file consolidates `complexity_time_space.rs` and `information_complexity.rs`
//! into a single primitive with one traversal. Those files are retained as
//! re-exports for backward compatibility.

use crate::compiler::parser::{AtpModule, Declaration};
use std::collections::{HashMap, HashSet};

// ─── Unified result ──────────────────────────────────────────────────

/// Unified complexity profile of an ATP module.
///
/// One struct, one analysis pass, all dimensions.
#[derive(Debug, Clone, Default)]
pub struct ModuleComplexity {
    // — Time / Space —
    /// Total equations across all declarations (processing work).
    pub total_equations: usize,
    /// Total proofs across all declarations.
    pub total_proofs: usize,
    /// Time proxy: equations + proofs.
    pub time_proxy: usize,
    /// Number of unique type names (memory footprint).
    pub space_proxy: usize,
    /// Proof-to-equation ratio (verification overhead).
    pub proof_equation_ratio: f64,
    /// Maximum nesting depth of type parameters.
    pub max_type_depth: usize,

    // — Information —
    /// Total number of declarations.
    pub declaration_count: usize,
    /// Shannon entropy (bits) of declaration-kind distribution.
    pub declaration_entropy: f64,
    /// Count of declarations per kind.
    pub kind_distribution: HashMap<String, usize>,
    /// Proof density: total proofs / declarations.
    pub proof_density: f64,
    /// Kolmogorov complexity proxy: serialized bytes / declarations.
    pub kolmogorov_proxy: f64,
    /// Total byte length of serialized module.
    pub serialized_bytes: usize,

    // — Representational —
    /// Number of distinct declaration kinds used.
    pub representational_diversity: usize,
}

// ─── Helpers ─────────────────────────────────────────────────────────

/// Shannon entropy (in bits) of a distribution.
fn shannon_entropy(counts: &[usize], total: usize) -> f64 {
    if total == 0 {
        return 0.0;
    }
    let total_f = total as f64;
    counts
        .iter()
        .filter(|&&c| c > 0)
        .map(|&c| {
            let p = c as f64 / total_f;
            -p * p.log2()
        })
        .sum()
}

/// Compute the nesting depth of a TypeExpr.
fn type_depth(ty: &crate::compiler::parser::TypeExpr) -> usize {
    let kids = ty.children();
    if kids.is_empty() {
        1
    } else {
        1 + kids.iter().map(|k| type_depth(k)).max().unwrap_or(0)
    }
}

/// Classify a declaration into its kind name.
fn decl_kind(decl: &Declaration) -> &'static str {
    match decl {
        Declaration::Manifold(_) => "manifold",
        Declaration::Morphism(_) => "morphism",
        Declaration::Sheaf(_) => "sheaf",
        Declaration::Adjunction(_) => "adjunction",
        Declaration::Tensor(_) => "tensor",
        Declaration::Orbit(_) => "orbit",
        Declaration::Functor(_) => "functor",
        Declaration::NaturalTransformation(_) => "natural_transformation",
        Declaration::Category(_) => "category",
        Declaration::Network(_) => "network",
        Declaration::Deploy(_) => "deploy",
        Declaration::Operad(_) => "operad",
        Declaration::Bundle(_) => "bundle",
        Declaration::Topos(_) => "topos",
        Declaration::Presheaf(_) => "presheaf",
        Declaration::Cohomology(_) => "cohomology",
        Declaration::Operator(_) => "operator",
    }
}

// ─── Single-pass analysis ────────────────────────────────────────────

/// Analyze the complexity of an ATP module in a single pass.
///
/// Covers all three dimensions: time/space (CODEX-2), information (ENC-5),
/// and representational diversity. Replaces the separate `analyze_complexity`
/// functions that previously lived in `complexity_time_space.rs` and
/// `information_complexity.rs`.
pub fn analyze_complexity(module: &AtpModule) -> ModuleComplexity {
    let mut mc = ModuleComplexity::default();
    mc.declaration_count = module.declarations.len();

    let mut types = HashSet::new();

    module.declarations.iter().for_each(|decl| {
        // Kind distribution (information dimension)
        let kind = decl_kind(decl);
        *mc.kind_distribution.entry(kind.to_string()).or_insert(0) += 1;

        // Per-declaration traversal (unified)
        match decl {
            Declaration::Manifold(m) => {
                types.insert(m.name.clone());
                mc.total_proofs += m.proofs.len();
            }
            Declaration::Morphism(m) => {
                types.insert(m.source.base_name().to_string());
                types.insert(m.target.base_name().to_string());
                mc.total_equations += m.equations.len();
                mc.total_proofs += m.proofs.len();
                mc.max_type_depth = mc
                    .max_type_depth
                    .max(type_depth(&m.source))
                    .max(type_depth(&m.target));
            }
            Declaration::Sheaf(s) => {
                types.insert(s.name.clone());
                mc.total_proofs += s.proofs.len();
            }
            Declaration::Adjunction(a) => {
                types.insert(a.left.source.base_name().to_string());
                types.insert(a.left.target.base_name().to_string());
                mc.total_proofs += 2; // unit + counit
            }
            Declaration::Orbit(o) => {
                types.insert(o.source.base_name().to_string());
                types.insert(o.target.base_name().to_string());
                mc.total_equations += o.equations.len();
                mc.total_proofs += o.proofs.len();
            }
            Declaration::Functor(f) => {
                types.insert(f.source_cat.clone());
                types.insert(f.target_cat.clone());
            }
            Declaration::Category(c) => {
                c.objects.iter().for_each(|obj| {
                    types.insert(obj.clone());
                });
                mc.total_proofs += c.proofs.len();
            }
            Declaration::Operator(op) => {
                mc.total_equations += op.equations.len();
                mc.total_proofs += op.proofs.len();
            }
            Declaration::Cohomology(ch) => {
                mc.total_equations += ch.equations.len();
                mc.total_proofs += ch.proofs.len();
            }
            Declaration::Bundle(b) => {
                mc.total_proofs += b.proofs.len();
            }
            Declaration::Topos(t) => {
                mc.total_proofs += t.proofs.len();
            }
            Declaration::Presheaf(p) => {
                mc.total_proofs += p.proofs.len();
            }
            Declaration::Operad(o) => {
                mc.total_proofs += o.proofs.len();
            }
            Declaration::Tensor(_) => {
                mc.total_proofs += 1;
            }
            Declaration::NaturalTransformation(_) => {}
            Declaration::Network(_) => {}
            Declaration::Deploy(_) => {}
        }
    });

    // Derived metrics
    mc.space_proxy = types.len();
    mc.time_proxy = mc.total_equations + mc.total_proofs;
    mc.representational_diversity = mc.kind_distribution.len();

    mc.proof_equation_ratio = if mc.total_equations > 0 {
        mc.total_proofs as f64 / mc.total_equations as f64
    } else if mc.total_proofs > 0 {
        f64::INFINITY
    } else {
        0.0
    };

    mc.proof_density = if mc.declaration_count > 0 {
        mc.total_proofs as f64 / mc.declaration_count as f64
    } else {
        0.0
    };

    // Shannon entropy
    let counts: Vec<usize> = mc.kind_distribution.values().copied().collect();
    mc.declaration_entropy = shannon_entropy(&counts, mc.declaration_count);

    // Kolmogorov proxy
    let serialized = serde_json::to_string(module).unwrap_or_default();
    mc.serialized_bytes = serialized.len();
    mc.kolmogorov_proxy = if mc.declaration_count > 0 {
        mc.serialized_bytes as f64 / mc.declaration_count as f64
    } else {
        0.0
    };

    mc
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let mc = analyze_complexity(&module);
        assert_eq!(mc.declaration_count, 0);
        assert_eq!(mc.time_proxy, 0);
        assert_eq!(mc.representational_diversity, 0);
        assert_eq!(mc.declaration_entropy, 0.0);
    }

    #[test]
    fn test_morphism_with_equations() {
        let src = "morphism f : A -> B where\n  f(x) = g(x)\n  proof p : ok";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let mc = analyze_complexity(&module);
        assert_eq!(mc.representational_diversity, 1);
        assert!(mc.time_proxy >= 2); // 1 equation + 1 proof
        assert_eq!(mc.declaration_count, 1);
        // Single kind → entropy = 0
        assert!((mc.declaration_entropy - 0.0).abs() < 1e-9);
    }

    #[test]
    fn test_mixed_kinds_positive_entropy() {
        let src = "\
            manifold A : Dim(2) where\n  section x : A\n  proof p : ok\n\
            morphism f : A -> B where\n  f(x) = g(x)\n  proof q : ok\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let mc = analyze_complexity(&module);
        assert_eq!(mc.declaration_count, 2);
        assert!(mc.declaration_entropy > 0.0);
        assert!(mc.kolmogorov_proxy > 0.0);
        assert_eq!(mc.representational_diversity, 2);
    }
}


//! ENC-2: Representational Systems
//!
//! Domain: algebraic, geometric, analytic, computational, linguistic,
//! Russian-language, multimodal.
//!
//! Classifies an ATP module's declarations by representation kind and
//! enables switching between algebraic/geometric/analytic views of the
//! same mathematical object.

use crate::compiler::parser::{AtpModule, Declaration};

/// The seven representation kinds from ENC-2.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RepresentationKind {
    /// Groups, rings, morphisms, operators — algebraic structure.
    Algebraic,
    /// Manifolds, bundles, Riemannian — geometric structure.
    Geometric,
    /// Sheaves, presheaves, cohomology — analytic/sheaf-theoretic.
    Analytic,
    /// Networks, deploys, tensors — computational/operational.
    Computational,
    /// Functors, natural transformations, categories — linguistic/structural.
    Linguistic,
    /// Reserved for Russian-language fusion (Luda's domain).
    RussianLanguage,
    /// Multi-domain declarations spanning multiple kinds.
    Multimodal,
}

/// Profile of representation kinds in an ATP module.
#[derive(Debug, Clone, Default)]
pub struct RepresentationalProfile {
    pub algebraic: usize,
    pub geometric: usize,
    pub analytic: usize,
    pub computational: usize,
    pub linguistic: usize,
    pub multimodal: usize,
    /// Dominant representation kind.
    pub dominant: Option<RepresentationKind>,
    /// Total declarations classified.
    pub total: usize,
}

/// Classify a declaration into its primary representation kind.
fn classify_declaration(decl: &Declaration) -> RepresentationKind {
    match decl {
        // Geometric: manifolds, bundles
        Declaration::Manifold(_) | Declaration::Bundle(_) => RepresentationKind::Geometric,
        // Algebraic: morphisms, operators, orbits, adjunctions, operads
        Declaration::Morphism(_)
        | Declaration::Operator(_)
        | Declaration::Orbit(_)
        | Declaration::Adjunction(_)
        | Declaration::Operad(_) => RepresentationKind::Algebraic,
        // Analytic: sheaves, presheaves, cohomology, topos
        Declaration::Sheaf(_)
        | Declaration::Presheaf(_)
        | Declaration::Cohomology(_)
        | Declaration::Topos(_) => RepresentationKind::Analytic,
        // Computational: networks, deploys, tensors
        Declaration::Network(_) | Declaration::Deploy(_) | Declaration::Tensor(_) => {
            RepresentationKind::Computational
        }
        // Linguistic: functors, natural transformations, categories
        Declaration::Functor(_)
        | Declaration::NaturalTransformation(_)
        | Declaration::Category(_) => RepresentationKind::Linguistic,
    }
}

/// Classify all declarations in an ATP module by representation kind.
///
/// Corresponds to ENC-2 (representational systems). Enables switching
/// between algebraic/geometric/analytic views of the same object.
pub fn classify_representations(module: &AtpModule) -> RepresentationalProfile {
    let mut profile = RepresentationalProfile::default();

    module.declarations.iter().for_each(|decl| {
        profile.total += 1;
        match classify_declaration(decl) {
            RepresentationKind::Algebraic => profile.algebraic += 1,
            RepresentationKind::Geometric => profile.geometric += 1,
            RepresentationKind::Analytic => profile.analytic += 1,
            RepresentationKind::Computational => profile.computational += 1,
            RepresentationKind::Linguistic => profile.linguistic += 1,
            RepresentationKind::RussianLanguage | RepresentationKind::Multimodal => {
                profile.multimodal += 1;
            }
        }
    });

    // Determine dominant kind.
    let counts = [
        (RepresentationKind::Algebraic, profile.algebraic),
        (RepresentationKind::Geometric, profile.geometric),
        (RepresentationKind::Analytic, profile.analytic),
        (RepresentationKind::Computational, profile.computational),
        (RepresentationKind::Linguistic, profile.linguistic),
    ];
    profile.dominant = counts.iter().max_by_key(|(_, c)| c).map(|(k, _)| *k);

    profile
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_geometric_dominant() {
        let src = "manifold A : Dim(3) where\n  section x : A\n  proof p : ok";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let profile = classify_representations(&module);
        assert_eq!(profile.geometric, 1);
        assert_eq!(profile.dominant, Some(RepresentationKind::Geometric));
    }

    #[test]
    fn test_algebraic_dominant() {
        let src = "\
            morphism f : A -> B where\n  f(x) = g(x)\n  proof p : ok\n\
            morphism g : B -> C where\n  g(x) = h(x)\n  proof q : ok\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let profile = classify_representations(&module);
        assert_eq!(profile.algebraic, 2);
        assert_eq!(profile.dominant, Some(RepresentationKind::Algebraic));
    }

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let profile = classify_representations(&module);
        assert_eq!(profile.total, 0);
    }
}


//! ENC-3: Transformational Systems
//!
//! Domain: functors, natural transformations, dualities, lifts,
//! collapses, structural rewrites.
//! Wires to kernels k08-k12.
//!
//! Analyzes the transformational structure of an ATP module —
//! counting structure-preserving maps, dualities, and rewrite potential.
//! Also accepts a `Diagram` (string diagram) for rewrite analysis.

use crate::compiler::parser::{AtpModule, Declaration};
use crate::compiler::string_diagram::Diagram;

/// Transformational profile of an ATP module.
#[derive(Debug, Clone, Default)]
pub struct TransformationalProfile {
    /// k08: Number of functors (structure-preserving maps).
    pub functor_count: usize,
    /// k09: Number of natural transformations (systematic functor transforms).
    pub natural_transformation_count: usize,
    /// k10: Number of adjunctions (dualities / paired transformations).
    pub duality_count: usize,
    /// Total object mappings across all functors.
    pub total_object_maps: usize,
    /// Total morphism mappings across all functors.
    pub total_morphism_maps: usize,
    /// Whether the module has any transformational structure at all.
    pub has_transformations: bool,
}

/// Diagram rewrite analysis (string diagram level).
#[derive(Debug, Clone, Default)]
pub struct DiagramRewriteProfile {
    /// Number of nodes (morphisms) in the diagram.
    pub node_count: usize,
    /// Number of wires (objects/resources) in the diagram.
    pub wire_count: usize,
    /// Number of self-loops (trace operations).
    pub loop_count: usize,
    /// Genus of the diagram as a surface.
    pub genus: usize,
    /// Euler characteristic.
    pub euler_characteristic: i32,
    /// Number of connected components.
    pub connected_components: usize,
    /// Whether the diagram is closed (no free boundary wires).
    pub is_closed: bool,
}

/// Analyze the transformational structure of an ATP module.
///
/// Corresponds to ENC-3 (functors, natural transformations, dualities,
/// lifts, collapses, structural rewrites). Wires to k08-k12 kernels.
pub fn analyze_transformations(module: &AtpModule) -> TransformationalProfile {
    let mut tp = TransformationalProfile::default();

    module.declarations.iter().for_each(|decl| match decl {
        Declaration::Functor(f) => {
            tp.functor_count += 1;
            tp.total_object_maps += f.object_map.len();
            tp.total_morphism_maps += f.morphism_map.len();
        }
        Declaration::NaturalTransformation(_) => {
            tp.natural_transformation_count += 1;
        }
        Declaration::Adjunction(_) => {
            tp.duality_count += 1;
        }
        _ => {}
    });

    tp.has_transformations =
        tp.functor_count > 0 || tp.natural_transformation_count > 0 || tp.duality_count > 0;

    tp
}

/// Analyze a string diagram for rewrite potential.
///
/// Extracts topological metrics from a compiler-level `Diagram` that
/// indicate how much structural rewriting is possible.
pub fn analyze_diagram(diagram: &Diagram) -> DiagramRewriteProfile {
    DiagramRewriteProfile {
        node_count: diagram.nodes.len(),
        wire_count: diagram.wires.len(),
        loop_count: diagram.loop_count(),
        genus: diagram.genus(),
        euler_characteristic: diagram.euler_characteristic(),
        connected_components: diagram.connected_components(),
        is_closed: diagram.is_closed(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_no_transformations() {
        let src = "manifold M : Dim(3) where\n  section x : M\n  proof p : ok";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let tp = analyze_transformations(&module);
        assert!(!tp.has_transformations);
        assert_eq!(tp.functor_count, 0);
    }

    #[test]
    fn test_functor_detected() {
        let src = "functor F : C -> D where\n  object A -> B\n  morphism f -> g";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let tp = analyze_transformations(&module);
        assert_eq!(tp.functor_count, 1);
        assert!(tp.has_transformations);
        assert!(tp.total_object_maps + tp.total_morphism_maps > 0);
    }

    #[test]
    fn test_diagram_analysis() {
        let diagram = Diagram::new();
        let profile = analyze_diagram(&diagram);
        assert_eq!(profile.node_count, 0);
        assert_eq!(profile.wire_count, 0);
        assert!(profile.is_closed);
    }
}


//! ENC-4: Dynamical Systems
//!
//! Domain: flows, update rules, differential structure, discrete dynamics,
//! fixed-point systems.
//! Wires to kernels k13-k17.
//!
//! Analyzes the dynamical profile of an ATP module — detecting orbits
//! (blessed cycles = intentional flows), cohomology (obstruction/fixed-point
//! candidates), and time-evolution patterns.

use crate::compiler::parser::{AtpModule, Declaration};

/// Dynamical profile of an ATP module.
#[derive(Debug, Clone, Default)]
pub struct DynamicalProfile {
    /// k13: Number of orbit declarations (blessed cycles / flows).
    pub orbit_count: usize,
    /// Names of orbits (for reporting).
    pub orbit_names: Vec<String>,
    /// Number of cohomology declarations (obstruction / fixed-point candidates).
    pub cohomology_count: usize,
    /// Number of self-referencing morphisms (source type == target type).
    pub endomorphism_count: usize,
    /// Whether the module has any dynamical structure.
    pub has_dynamics: bool,
    /// Ratio of orbits to total declarations (dynamism index).
    pub dynamism_index: f64,
}

/// Analyze the dynamical structure of an ATP module.
///
/// Corresponds to ENC-4 (flows, update rules, differential structure,
/// discrete dynamics, fixed-point). Wires to k13-k17 kernels.
pub fn analyze_dynamics(module: &AtpModule) -> DynamicalProfile {
    let mut dp = DynamicalProfile::default();

    module.declarations.iter().for_each(|decl| {
        match decl {
            Declaration::Orbit(o) => {
                dp.orbit_count += 1;
                dp.orbit_names.push(o.name.clone());
                // Check if it's an endomorphism (same source and target).
                if o.source.base_name() == o.target.base_name() {
                    dp.endomorphism_count += 1;
                }
            }
            Declaration::Cohomology(_) => {
                dp.cohomology_count += 1;
            }
            Declaration::Morphism(m) => {
                // Detect endomorphisms (potential discrete dynamics).
                if m.source.base_name() == m.target.base_name() {
                    dp.endomorphism_count += 1;
                }
            }
            _ => {}
        }
    });

    dp.has_dynamics = dp.orbit_count > 0 || dp.endomorphism_count > 0;
    dp.dynamism_index = if module.declarations.is_empty() {
        0.0
    } else {
        dp.orbit_count as f64 / module.declarations.len() as f64
    };

    dp
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_no_dynamics() {
        let src = "manifold M : Dim(3) where\n  section x : M\n  proof p : ok";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let dp = analyze_dynamics(&module);
        assert!(!dp.has_dynamics);
        assert_eq!(dp.orbit_count, 0);
    }

    #[test]
    fn test_endomorphism_detected() {
        let src = "morphism evolve : State -> State where\n  evolve(x) = step(x)\n  proof p : ok";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let dp = analyze_dynamics(&module);
        assert_eq!(dp.endomorphism_count, 1);
        assert!(dp.has_dynamics);
    }

    #[test]
    fn test_orbit_detected() {
        let src = "orbit feedback : Output -> Input where\n  feedback(r) = adjust(r)\n  proof p : liveness";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let dp = analyze_dynamics(&module);
        assert_eq!(dp.orbit_count, 1);
        assert!(dp.has_dynamics);
        assert!(dp.dynamism_index > 0.0);
    }
}


//! ENC-6: Cognitive & Pedagogical
//!
//! Domain: chunking, scaffolding, abstraction ladders, analogy,
//! curriculum sequencing.
//!
//! Ranks ATP declarations by pedagogical ordering — from foundational
//! (manifolds, base categories) through intermediate (morphisms, sheaves)
//! to advanced (adjunctions, operads, topos). Bridge to the education engine.

use crate::compiler::parser::{AtpModule, Declaration};

/// Abstraction level for pedagogical ordering.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AbstractionLevel {
    /// Level 0: foundational objects (manifolds, categories).
    Foundational = 0,
    /// Level 1: basic structure (sheaves, presheaves, bundles).
    BasicStructure = 1,
    /// Level 2: arrows/maps (morphisms, operators).
    ArrowMaps = 2,
    /// Level 3: higher structure (functors, natural transformations).
    HigherStructure = 3,
    /// Level 4: advanced (adjunctions, operads, topos, orbits).
    Advanced = 4,
    /// Level 5: infrastructure (networks, deploys, tensors).
    Infrastructure = 5,
}

/// A single entry in the pedagogical ordering.
#[derive(Debug, Clone)]
pub struct PedagogicalEntry {
    /// Name of the declaration.
    pub name: String,
    /// Kind of declaration.
    pub kind: String,
    /// Abstraction level.
    pub level: AbstractionLevel,
}

/// Pedagogical profile of an ATP module.
#[derive(Debug, Clone, Default)]
pub struct PedagogicalProfile {
    /// Ordered list of declarations by pedagogical sequence.
    pub ordering: Vec<PedagogicalEntry>,
    /// Count of declarations per abstraction level.
    pub level_counts: [usize; 6],
    /// Mean abstraction level.
    pub mean_level: f64,
}

/// Determine the abstraction level of a declaration.
fn abstraction_level(decl: &Declaration) -> (AbstractionLevel, String, String) {
    match decl {
        Declaration::Manifold(m) => (
            AbstractionLevel::Foundational,
            m.name.clone(),
            "manifold".into(),
        ),
        Declaration::Category(c) => (
            AbstractionLevel::Foundational,
            c.name.clone(),
            "category".into(),
        ),
        Declaration::Sheaf(s) => (
            AbstractionLevel::BasicStructure,
            s.name.clone(),
            "sheaf".into(),
        ),
        Declaration::Presheaf(p) => (
            AbstractionLevel::BasicStructure,
            p.name.clone(),
            "presheaf".into(),
        ),
        Declaration::Bundle(b) => (
            AbstractionLevel::BasicStructure,
            b.name.clone(),
            "bundle".into(),
        ),
        Declaration::Morphism(m) => (
            AbstractionLevel::ArrowMaps,
            m.name.clone(),
            "morphism".into(),
        ),
        Declaration::Operator(o) => (
            AbstractionLevel::ArrowMaps,
            o.name.clone(),
            "operator".into(),
        ),
        Declaration::Cohomology(ch) => (
            AbstractionLevel::ArrowMaps,
            ch.name.clone(),
            "cohomology".into(),
        ),
        Declaration::Functor(f) => (
            AbstractionLevel::HigherStructure,
            f.name.clone(),
            "functor".into(),
        ),
        Declaration::NaturalTransformation(nt) => (
            AbstractionLevel::HigherStructure,
            nt.name.clone(),
            "natural_transformation".into(),
        ),
        Declaration::Adjunction(a) => (
            AbstractionLevel::Advanced,
            a.name.clone(),
            "adjunction".into(),
        ),
        Declaration::Operad(o) => (AbstractionLevel::Advanced, o.name.clone(), "operad".into()),
        Declaration::Topos(t) => (AbstractionLevel::Advanced, t.name.clone(), "topos".into()),
        Declaration::Orbit(o) => (AbstractionLevel::Advanced, o.name.clone(), "orbit".into()),
        Declaration::Network(n) => (
            AbstractionLevel::Infrastructure,
            n.name.clone(),
            "network".into(),
        ),
        Declaration::Deploy(d) => (
            AbstractionLevel::Infrastructure,
            d.morphism.clone(),
            "deploy".into(),
        ),
        Declaration::Tensor(t) => (
            AbstractionLevel::Infrastructure,
            t.name.clone(),
            "tensor".into(),
        ),
    }
}

/// Rank declarations by pedagogical ordering — foundational objects first,
/// advanced constructs last.
///
/// Corresponds to ENC-6 (chunking, scaffolding, abstraction ladders,
/// analogy, curriculum sequencing).
pub fn rank_pedagogical_order(module: &AtpModule) -> PedagogicalProfile {
    let mut entries: Vec<PedagogicalEntry> = Vec::with_capacity(module.declarations.len());
    let mut level_counts = [0usize; 6];

    module.declarations.iter().for_each(|decl| {
        let (level, name, kind) = abstraction_level(decl);
        level_counts[level as usize] += 1;
        entries.push(PedagogicalEntry { name, kind, level });
    });

    // Sort by abstraction level (stable sort preserves declaration order within levels).
    entries.sort_by_key(|e| e.level);

    let mean_level = if entries.is_empty() {
        0.0
    } else {
        entries.iter().map(|e| e.level as usize as f64).sum::<f64>() / entries.len() as f64
    };

    PedagogicalProfile {
        ordering: entries,
        level_counts,
        mean_level,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let pp = rank_pedagogical_order(&module);
        assert!(pp.ordering.is_empty());
        assert_eq!(pp.mean_level, 0.0);
    }

    #[test]
    fn test_ordering_foundational_first() {
        let src = "\
            morphism f : A -> B where\n  f(x) = g(x)\n  proof p : ok\n\
            manifold M : Dim(2) where\n  section x : M\n  proof q : bounded\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let pp = rank_pedagogical_order(&module);
        assert_eq!(pp.ordering.len(), 2);
        // Manifold (foundational) should come before morphism (arrow).
        assert_eq!(pp.ordering[0].kind, "manifold");
        assert_eq!(pp.ordering[1].kind, "morphism");
    }

    #[test]
    fn test_mean_level() {
        let src = "manifold M : Dim(1) where\n  section x : M\n  proof p : ok";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let pp = rank_pedagogical_order(&module);
        assert_eq!(pp.mean_level, 0.0); // Foundational = 0
    }
}


//! ENC-7: Linguistic & Semantic
//!
//! Domain: syntax, semantics, aspect, case, metaphor, cross-domain mapping.
//! Wires to the Russian-language fusion system (Luda's domain).
//!
//! Extracts naming patterns, cross-domain type references, and semantic
//! structure from an ATP module's declarations.

use crate::compiler::parser::{AtpModule, Declaration};
use std::collections::{HashMap, HashSet};

/// Linguistic profile of an ATP module.
#[derive(Debug, Clone, Default)]
pub struct LinguisticProfile {
    /// All declaration names.
    pub declaration_names: Vec<String>,
    /// Names that appear in both source and target of a morphism/operator
    /// (cross-domain references).
    pub cross_domain_types: Vec<String>,
    /// Number of morphisms/operators that bridge different type namespaces.
    pub cross_domain_morphism_count: usize,
    /// Naming pattern counts (e.g., how many names use snake_case vs CamelCase).
    pub snake_case_count: usize,
    pub camel_case_count: usize,
    /// Average declaration name length.
    pub avg_name_length: f64,
    /// Unique type names used across source/target positions.
    pub type_vocabulary_size: usize,
}

/// Check if a name uses snake_case.
fn is_snake_case(name: &str) -> bool {
    name.contains('_') && name == name.to_lowercase()
}

/// Check if a name uses CamelCase (starts uppercase, no underscores).
fn is_camel_case(name: &str) -> bool {
    !name.contains('_') && name.chars().next().is_some_and(|c| c.is_uppercase())
}

/// Analyze the linguistic/semantic structure of an ATP module.
///
/// Corresponds to ENC-7 (syntax, semantics, aspect, case, metaphor,
/// cross-domain mapping). Wires to the Russian-language fusion system.
pub fn analyze_linguistic(module: &AtpModule) -> LinguisticProfile {
    let mut lp = LinguisticProfile::default();
    let mut all_type_names = HashSet::new();
    let mut source_types = HashSet::new();
    let mut target_types = HashSet::new();

    module.declarations.iter().for_each(|decl| {
        let name = match decl {
            Declaration::Manifold(m) => m.name.clone(),
            Declaration::Morphism(m) => {
                source_types.insert(m.source.base_name().to_string());
                target_types.insert(m.target.base_name().to_string());
                all_type_names.insert(m.source.base_name().to_string());
                all_type_names.insert(m.target.base_name().to_string());
                m.name.clone()
            }
            Declaration::Sheaf(s) => s.name.clone(),
            Declaration::Adjunction(a) => {
                all_type_names.insert(a.left.source.base_name().to_string());
                all_type_names.insert(a.left.target.base_name().to_string());
                all_type_names.insert(a.right.source.base_name().to_string());
                all_type_names.insert(a.right.target.base_name().to_string());
                a.name.clone()
            }
            Declaration::Orbit(o) => {
                source_types.insert(o.source.base_name().to_string());
                target_types.insert(o.target.base_name().to_string());
                all_type_names.insert(o.source.base_name().to_string());
                all_type_names.insert(o.target.base_name().to_string());
                o.name.clone()
            }
            Declaration::Functor(f) => {
                all_type_names.insert(f.source_cat.clone());
                all_type_names.insert(f.target_cat.clone());
                f.name.clone()
            }
            Declaration::NaturalTransformation(nt) => nt.name.clone(),
            Declaration::Category(c) => c.name.clone(),
            Declaration::Operator(op) => {
                source_types.insert(op.source.base_name().to_string());
                target_types.insert(op.target.base_name().to_string());
                all_type_names.insert(op.source.base_name().to_string());
                all_type_names.insert(op.target.base_name().to_string());
                op.name.clone()
            }
            Declaration::Tensor(t) => t.name.clone(),
            Declaration::Network(n) => n.name.clone(),
            Declaration::Deploy(d) => d.morphism.clone(),
            Declaration::Operad(o) => o.name.clone(),
            Declaration::Bundle(b) => b.name.clone(),
            Declaration::Topos(t) => t.name.clone(),
            Declaration::Presheaf(p) => p.name.clone(),
            Declaration::Cohomology(ch) => ch.name.clone(),
        };

        if is_snake_case(&name) {
            lp.snake_case_count += 1;
        } else if is_camel_case(&name) {
            lp.camel_case_count += 1;
        }

        lp.declaration_names.push(name);
    });

    // Cross-domain types: appear in both source and target positions.
    lp.cross_domain_types = source_types.intersection(&target_types).cloned().collect();
    lp.cross_domain_types.sort();

    // Count morphisms that bridge different namespaces.
    let mut morphism_cross_count = HashMap::new();
    module.declarations.iter().for_each(|decl| {
        if let Declaration::Morphism(m) = decl {
            if m.source.base_name() != m.target.base_name() {
                *morphism_cross_count
                    .entry(format!("{}→{}", m.source.base_name(), m.target.base_name()))
                    .or_insert(0usize) += 1;
            }
        }
    });
    lp.cross_domain_morphism_count = morphism_cross_count.len();

    lp.type_vocabulary_size = all_type_names.len();
    lp.avg_name_length = if lp.declaration_names.is_empty() {
        0.0
    } else {
        lp.declaration_names.iter().map(|n| n.len()).sum::<usize>() as f64
            / lp.declaration_names.len() as f64
    };

    lp
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::compiler::lexer::tokenize;
    use crate::compiler::parser::parse;

    #[test]
    fn test_empty_module() {
        let module = AtpModule {
            declarations: vec![],
        };
        let lp = analyze_linguistic(&module);
        assert!(lp.declaration_names.is_empty());
        assert_eq!(lp.type_vocabulary_size, 0);
    }

    #[test]
    fn test_cross_domain_detection() {
        let src = "\
            morphism f : A -> B where\n  f(x) = g(x)\n  proof p : ok\n\
            morphism g : B -> C where\n  g(x) = h(x)\n  proof q : ok\n\
        ";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let lp = analyze_linguistic(&module);
        // B appears in both source (g) and target (f), so it's cross-domain.
        assert!(lp.cross_domain_types.contains(&"B".to_string()));
    }

    #[test]
    fn test_naming_pattern() {
        let src = "manifold MySpace : Dim(2) where\n  section x : MySpace\n  proof p : ok";
        let tokens = tokenize(src);
        let module = parse(&tokens).unwrap();
        let lp = analyze_linguistic(&module);
        assert_eq!(lp.camel_case_count, 1); // MySpace
        assert_eq!(lp.snake_case_count, 0);
    }
}


//! Expressibility Analysis for Substrate Evolution
//!
//! The core of the auto-poietic loop: given a mathematical structure,
//! determine whether it can be expressed in the current computational
//! substrate, and if not, propose extensions.
//!
//! # The Expressibility Question
//!
//! For mathematical structure M and substrate S:
//! - Can S express M directly?
//! - Can S express M with workarounds?
//! - Does S need extension to express M?
//!
//! # Integration
//!
//! The substrate-architect agent uses this module to evaluate
//! proposals from meta-9-fsp and design appropriate responses.

use serde::{Deserialize, Serialize};

/// Mathematical structures that may need computational expression
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum MathStructure {
    /// Basic algebraic structure (group, ring, field, etc.)
    Algebraic {
        name: String,
        operations: Vec<String>,
        axioms: Vec<String>,
    },

    /// Category-theoretic structure
    Categorical {
        name: String,
        objects: String,        // Description of object type
        morphisms: String,      // Description of morphism type
        structure: Vec<String>, // Additional structure (products, exponentials, etc.)
    },

    /// Type-theoretic feature
    TypeTheoretic { name: String, feature: TypeFeature },

    /// Graded/filtered structure
    Graded {
        name: String,
        grading_monoid: String, // What the grades come from (Z, Z₂, R, etc.)
        base_structure: Box<MathStructure>,
    },

    /// Homological structure
    Homological {
        name: String,
        chain_type: String, // Chain complex, cochain complex, etc.
        coefficient_ring: String,
    },

    /// Topological/geometric structure
    Topological {
        name: String,
        base_space: String,
        structure_sheaf: Option<String>,
    },

    /// FSP-specific structure
    FermionSignProblem { component: FSPComponent },

    /// Custom structure (for extensibility)
    Custom {
        name: String,
        description: String,
        requirements: Vec<String>,
    },
}

/// Type-theoretic features that may be needed
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum TypeFeature {
    /// Higher-kinded types: Functor<F>
    HigherKindedTypes,

    /// Dependent types: Π(x:A).B(x)
    DependentTypes,

    /// Universe polymorphism: Type : Type
    UniversePolymorphism,

    /// Effect tracking in types
    EffectSystem,

    /// Linear/affine types with explicit tracking
    LinearTypes,

    /// Refinement types: {x:Int | x > 0}
    RefinementTypes,

    /// Graded modal types: □_r A
    GradedModalTypes,

    /// Row polymorphism (for extensible records/effects)
    RowPolymorphism,

    /// GADTs (already partially in Rust)
    GADTs,

    /// Type families / type-level computation
    TypeFamilies,
}

/// FSP-specific components
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum FSPComponent {
    /// Z₂ grading for fermion parity
    FermionParity,

    /// Sign accumulation tracking
    SignAccumulation,

    /// Grassmann algebra operations
    GrassmannAlgebra,

    /// Cohomology computations
    Cohomology { degree: u32 },

    /// Path integral formalism
    PathIntegral,

    /// Lefschetz thimbles
    LefschetzThimbles,

    /// Coend-based sign analysis
    CoendSign,
}

/// Result of expressibility analysis
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum ExpressibilityVerdict {
    /// Structure is directly expressible in current substrate
    Direct {
        how: String,
        existing_module: Option<String>,
    },

    /// Expressible via runtime checks and assertions
    RuntimeChecks {
        checks: Vec<String>,
        overhead: RuntimeOverhead,
    },

    /// Expressible via Rust macros (proc_macro)
    MacroExpansion {
        macro_type: MacroType,
        specification: String,
    },

    /// Requires embedded DSL
    EmbeddedDSL {
        dsl_pattern: DSLPattern,
        syntax: String,
        semantics: String,
    },

    /// Requires transpilation from richer language
    Transpile {
        source_language: SourceLanguage,
        extraction_method: String,
    },

    /// Requires fundamentally new substrate
    NewSubstrate {
        specification: SubstrateSpec,
        justification: String,
        effort_estimate: EffortLevel,
    },

    /// Structure is not computationally meaningful
    NotComputable { reason: String },
}

/// Runtime overhead classification
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum RuntimeOverhead {
    /// Negligible: simple assertions
    Negligible,
    /// Linear: O(n) checks
    Linear,
    /// Polynomial: O(n^k) checks
    Polynomial(u32),
    /// Exponential: not practical
    Exponential,
}

/// Macro types for code generation
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum MacroType {
    /// Declarative macro (macro_rules!)
    Declarative,
    /// Derive macro (#[derive(...)])
    Derive,
    /// Attribute macro (#[attr])
    Attribute,
    /// Function-like procedural macro
    ProcMacro,
}

/// DSL patterns for embedding
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum DSLPattern {
    /// Free monad: syntax as data, interpretation as algebra
    FreeMonad,
    /// Tagless final: syntax as typeclass, multiple interpretations
    TaglessFinal,
    /// GADT-based: type-safe syntax with phantom types
    GADTBased,
    /// Quoted DSL: quasi-quotation with splicing
    Quoted,
}

/// Source languages for transpilation
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum SourceLanguage {
    /// Lean 4 (dependent types, tactics, metaprogramming)
    Lean4,
    /// Agda (dependent types, cubical features)
    Agda,
    /// Coq (proof assistant, extraction)
    Coq,
    /// Idris 2 (dependent types, effects)
    Idris2,
    /// F* (effects, refinements, proofs)
    FStar,
    /// Custom DSL designed for this purpose
    CustomDSL(String),
}

/// Specification for a new substrate
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SubstrateSpec {
    /// Name of the proposed substrate
    pub name: String,

    /// Core type system features
    pub type_features: Vec<TypeFeature>,

    /// Evaluation strategy
    pub evaluation: EvaluationStrategy,

    /// Target backend
    pub backend: CompilationTarget,

    /// Key innovations over current substrate
    pub innovations: Vec<String>,
}

/// Evaluation strategies
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum EvaluationStrategy {
    /// Strict (call-by-value)
    Strict,
    /// Lazy (call-by-need)
    Lazy,
    /// Call-by-push-value (subsumes both)
    CBPV,
    /// Linear (resource-aware)
    Linear,
}

/// Compilation targets
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum CompilationTarget {
    /// Compile to Rust
    Rust,
    /// Compile to LLVM IR
    LLVM,
    /// Compile to WebAssembly
    Wasm,
    /// Interpreted (for prototyping)
    Interpreted,
}

/// Effort level estimates
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum EffortLevel {
    /// Days of work
    Minor,
    /// Weeks of work
    Moderate,
    /// Months of work
    Significant,
    /// Major undertaking (years / research project)
    Major,
}

/// Proposal for substrate extension
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SubstrateProposal {
    /// What mathematical structure this addresses
    pub target_structure: MathStructure,

    /// The proposed solution
    pub solution: ExpressibilityVerdict,

    /// Prerequisites (other structures that must be expressible first)
    pub prerequisites: Vec<MathStructure>,

    /// Estimated effort
    pub effort: EffortLevel,

    /// Risk assessment
    pub risks: Vec<String>,

    /// Success criteria
    pub success_criteria: Vec<String>,
}

/// Analyze expressibility of a mathematical structure in current substrate
pub fn analyze_expressibility(structure: &MathStructure) -> ExpressibilityVerdict {
    match structure {
        MathStructure::Algebraic { name, .. } => {
            // Most algebraic structures are expressible via traits
            ExpressibilityVerdict::Direct {
                how: format!("Implement {} as Rust traits with associated types", name),
                existing_module: Some("catkit".to_string()),
            }
        }

        MathStructure::TypeTheoretic { feature, .. } => analyze_type_feature(feature),

        MathStructure::Graded {
            grading_monoid,
            base_structure,
            ..
        } => {
            if grading_monoid == "Z2" {
                // Z₂ grading is expressible via our graded_modal module
                ExpressibilityVerdict::Direct {
                    how: "Use substrate::graded_modal::Parity".to_string(),
                    existing_module: Some("catkit/substrate/graded_modal.rs".to_string()),
                }
            } else {
                // Other gradings may need DSL
                ExpressibilityVerdict::EmbeddedDSL {
                    dsl_pattern: DSLPattern::TaglessFinal,
                    syntax: format!("Graded DSL over {}", grading_monoid),
                    semantics: format!(
                        "Interpret graded operations over base: {:?}",
                        base_structure
                    ),
                }
            }
        }

        MathStructure::FermionSignProblem { component } => analyze_fsp_component(component),

        MathStructure::Homological { name, .. } => {
            // Chain complexes expressible but cohomology computation needs DSL
            ExpressibilityVerdict::EmbeddedDSL {
                dsl_pattern: DSLPattern::FreeMonad,
                syntax: format!("{} as free algebra", name),
                semantics: "Interpret via boundary/coboundary operators".to_string(),
            }
        }

        MathStructure::Categorical { structure, .. } => {
            if structure.iter().any(|s| s.contains("exponential")) {
                // Exponentials (function objects) need HKT
                ExpressibilityVerdict::MacroExpansion {
                    macro_type: MacroType::ProcMacro,
                    specification: "Generate exponential object witnesses via proc_macro"
                        .to_string(),
                }
            } else {
                ExpressibilityVerdict::Direct {
                    how: "Standard categorical encoding via traits".to_string(),
                    existing_module: Some("catkit".to_string()),
                }
            }
        }

        _ => ExpressibilityVerdict::RuntimeChecks {
            checks: vec!["Generic runtime validation".to_string()],
            overhead: RuntimeOverhead::Linear,
        },
    }
}

/// Analyze type-theoretic feature expressibility
fn analyze_type_feature(feature: &TypeFeature) -> ExpressibilityVerdict {
    match feature {
        TypeFeature::HigherKindedTypes => ExpressibilityVerdict::MacroExpansion {
            macro_type: MacroType::ProcMacro,
            specification: "HKT simulation via associated type families".to_string(),
        },

        TypeFeature::DependentTypes => ExpressibilityVerdict::Transpile {
            source_language: SourceLanguage::Lean4,
            extraction_method: "Lean 4 → Rust extraction via custom backend".to_string(),
        },

        TypeFeature::UniversePolymorphism => ExpressibilityVerdict::NewSubstrate {
            specification: SubstrateSpec {
                name: "Anomalon-Lang".to_string(),
                type_features: vec![
                    TypeFeature::DependentTypes,
                    TypeFeature::UniversePolymorphism,
                ],
                evaluation: EvaluationStrategy::CBPV,
                backend: CompilationTarget::Rust,
                innovations: vec![
                    "Universe polymorphism".to_string(),
                    "Type : Type hierarchy".to_string(),
                ],
            },
            justification:
                "Universe polymorphism fundamentally incompatible with Rust's type system"
                    .to_string(),
            effort_estimate: EffortLevel::Major,
        },

        TypeFeature::EffectSystem => ExpressibilityVerdict::EmbeddedDSL {
            dsl_pattern: DSLPattern::TaglessFinal,
            syntax: "Effect rows via traits".to_string(),
            semantics: "Algebraic effects with handlers".to_string(),
        },

        TypeFeature::LinearTypes => ExpressibilityVerdict::Direct {
            how: "Rust's ownership system IS linear/affine types".to_string(),
            existing_module: None,
        },

        TypeFeature::GradedModalTypes => ExpressibilityVerdict::Direct {
            how: "Use substrate::graded_modal module".to_string(),
            existing_module: Some("catkit/substrate/graded_modal.rs".to_string()),
        },

        _ => ExpressibilityVerdict::RuntimeChecks {
            checks: vec!["Feature partially available".to_string()],
            overhead: RuntimeOverhead::Negligible,
        },
    }
}

/// Analyze FSP component expressibility
fn analyze_fsp_component(component: &FSPComponent) -> ExpressibilityVerdict {
    match component {
        FSPComponent::FermionParity => ExpressibilityVerdict::Direct {
            how: "Use substrate::graded_modal::Parity".to_string(),
            existing_module: Some("catkit/substrate/graded_modal.rs".to_string()),
        },

        FSPComponent::SignAccumulation => ExpressibilityVerdict::Direct {
            how: "Use substrate::effect_system::SignEffectHandler".to_string(),
            existing_module: Some("catkit/substrate/effect_system.rs".to_string()),
        },

        FSPComponent::GrassmannAlgebra => ExpressibilityVerdict::EmbeddedDSL {
            dsl_pattern: DSLPattern::TaglessFinal,
            syntax: "GrassmannSym trait with generators and wedge product".to_string(),
            semantics: "Multiple interpreters: Evaluator, SignExtractor, etc.".to_string(),
        },

        FSPComponent::Cohomology { degree } => {
            if *degree <= 2 {
                ExpressibilityVerdict::Direct {
                    how: format!("H^{} computation via existing catkit modules", degree),
                    existing_module: Some("catkit/single_obstruction".to_string()),
                }
            } else {
                ExpressibilityVerdict::EmbeddedDSL {
                    dsl_pattern: DSLPattern::FreeMonad,
                    syntax: "Spectral sequence DSL".to_string(),
                    semantics: format!("Compute H^{} via spectral sequences", degree),
                }
            }
        }

        FSPComponent::PathIntegral => ExpressibilityVerdict::EmbeddedDSL {
            dsl_pattern: DSLPattern::FreeMonad,
            syntax: "Path integral as formal sum over configurations".to_string(),
            semantics: "Symbolic computation with sign tracking".to_string(),
        },

        FSPComponent::LefschetzThimbles => ExpressibilityVerdict::Direct {
            how: "Use existing lefschetz_thimble.rs module".to_string(),
            existing_module: Some("engines/lefschetz_thimble.rs".to_string()),
        },

        FSPComponent::CoendSign => ExpressibilityVerdict::Direct {
            how: "Use existing coend_sign.rs module".to_string(),
            existing_module: Some("engines/coend_sign.rs".to_string()),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_fsp_parity_expressible() {
        let structure = MathStructure::FermionSignProblem {
            component: FSPComponent::FermionParity,
        };
        let verdict = analyze_expressibility(&structure);
        assert!(matches!(verdict, ExpressibilityVerdict::Direct { .. }));
    }

    #[test]
    fn test_dependent_types_need_transpilation() {
        let structure = MathStructure::TypeTheoretic {
            name: "Dependent types".to_string(),
            feature: TypeFeature::DependentTypes,
        };
        let verdict = analyze_expressibility(&structure);
        assert!(matches!(verdict, ExpressibilityVerdict::Transpile { .. }));
    }

    #[test]
    fn test_linear_types_direct() {
        let structure = MathStructure::TypeTheoretic {
            name: "Linear types".to_string(),
            feature: TypeFeature::LinearTypes,
        };
        let verdict = analyze_expressibility(&structure);
        assert!(matches!(verdict, ExpressibilityVerdict::Direct { .. }));
    }
}


//! # Game Theory Types — Ontology Layer
//!
//! This module consolidates Nash equilibrium and related game-theoretic types
//! used across the Ascent Tower. Each variant is optimized for a specific
//! game structure (2-player, 2x2 binary, n-player).
//!
//! ## Variant Summary
//!
//! | Type | Players | Strategy Rep | Use Case |
//! |------|---------|--------------|----------|
//! | `NashEquilibrium` | 2 | Vec-based MixedStrategy | Sheaf-theoretic games |
//! | `BinaryNashEquilibrium` | 2 | [f64; 2] arrays | 2x2 matrix games |
//! | `NPlayerNashEquilibrium` | n | Vec<MixedStrategy> | General n-player games |
//!
//! ## Source Lambdas
//!
//! - `NashEquilibrium`: Originally in `l033/game_theoretic_sheaves.rs`
//! - `BinaryNashEquilibrium`: Originally `NashEquilibrium` in `l040/vol_iv_t2_logic_computation/game_theory.rs`
//! - `NPlayerNashEquilibrium`: Originally `NashEquilibrium` in `l250/game_semantics.rs`

use serde::{Deserialize, Serialize};

// ============================================================================
// 1. MixedStrategy — Common Type for Variable-Size Strategies
// ============================================================================

/// A mixed strategy represented as a probability distribution over actions.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MixedStrategy {
    /// Probability of each pure strategy.
    pub probabilities: Vec<f64>,
}

impl MixedStrategy {
    /// Create a pure strategy (all weight on one action).
    pub fn pure(n_strategies: usize, action: usize) -> Self {
        let mut probs = vec![0.0; n_strategies];
        if action < n_strategies {
            probs[action] = 1.0;
        }
        Self {
            probabilities: probs,
        }
    }

    /// Create a uniform random strategy.
    pub fn uniform(n_strategies: usize) -> Self {
        let p = if n_strategies > 0 {
            1.0 / n_strategies as f64
        } else {
            0.0
        };
        Self {
            probabilities: vec![p; n_strategies],
        }
    }

    /// Check if this is a pure strategy.
    pub fn is_pure(&self) -> bool {
        self.probabilities.iter().filter(|&&p| p > 0.5).count() == 1
    }
}

// ============================================================================
// 2. NashEquilibrium — 2-Player Sheaf-Theoretic Games
// ============================================================================

/// Nash equilibrium for 2-player games with sheaf-theoretic structure.
///
/// Uses Vec-based MixedStrategy for arbitrary action spaces.
/// Tracks convergence iterations for iterative algorithms.
///
/// Originally in `l033/game_theoretic_sheaves.rs`.
#[derive(Debug, Clone)]
pub struct NashEquilibrium {
    /// Equilibrium strategy for player 1.
    pub strategy1: MixedStrategy,
    /// Equilibrium strategy for player 2.
    pub strategy2: MixedStrategy,
    /// Expected payoff for player 1 at equilibrium.
    pub payoff1: f64,
    /// Expected payoff for player 2 at equilibrium.
    pub payoff2: f64,
    /// True if equilibrium is pure (both players use pure strategies).
    pub is_pure: bool,
    /// Number of iterations to converge.
    pub iterations: usize,
}

// ============================================================================
// 3. BinaryNashEquilibrium — 2x2 Matrix Games
// ============================================================================

/// Nash equilibrium for 2x2 matrix games (binary action space).
///
/// Uses fixed-size arrays for efficient representation of the most common
/// game structure in textbook examples (Prisoner's Dilemma, Hawk-Dove, etc.).
///
/// Originally `NashEquilibrium` in `l040/vol_iv_t2_logic_computation/game_theory.rs`.
#[derive(Debug, Clone)]
pub struct BinaryNashEquilibrium {
    /// Player 1's strategy: probability of each action [p(A1), p(A2)].
    pub p1_strategy: [f64; 2],
    /// Player 2's strategy: probability of each action [p(B1), p(B2)].
    pub p2_strategy: [f64; 2],
    /// True if both players use pure strategies.
    pub is_pure: bool,
    /// Expected payoff for player 1.
    pub p1_payoff: f64,
    /// Expected payoff for player 2.
    pub p2_payoff: f64,
}

// ============================================================================
// 4. NPlayerNashEquilibrium — General N-Player Games
// ============================================================================

/// Nash equilibrium for general n-player games.
///
/// Supports arbitrary numbers of players with variable action spaces.
/// Used in game semantics and computational game theory.
///
/// Originally `NashEquilibrium` in `l250/game_semantics.rs`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct NPlayerNashEquilibrium {
    /// Strategy profile: one MixedStrategy per player.
    pub strategies: Vec<MixedStrategy>,
    /// Expected payoff for each player at equilibrium.
    pub payoffs: Vec<f64>,
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mixed_strategy_pure() {
        let s = MixedStrategy::pure(3, 1);
        assert_eq!(s.probabilities, vec![0.0, 1.0, 0.0]);
        assert!(s.is_pure());
    }

    #[test]
    fn test_mixed_strategy_uniform() {
        let s = MixedStrategy::uniform(4);
        assert_eq!(s.probabilities.len(), 4);
        for &p in &s.probabilities {
            assert!((p - 0.25).abs() < 1e-10);
        }
        assert!(!s.is_pure());
    }

    #[test]
    fn test_nash_equilibrium_construction() {
        let eq = NashEquilibrium {
            strategy1: MixedStrategy::pure(2, 0),
            strategy2: MixedStrategy::pure(2, 1),
            payoff1: 3.0,
            payoff2: 2.0,
            is_pure: true,
            iterations: 10,
        };
        assert!(eq.is_pure);
    }

    #[test]
    fn test_binary_nash_equilibrium() {
        let eq = BinaryNashEquilibrium {
            p1_strategy: [0.5, 0.5],
            p2_strategy: [0.5, 0.5],
            is_pure: false,
            p1_payoff: 1.5,
            p2_payoff: 1.5,
        };
        assert!(!eq.is_pure);
    }

    #[test]
    fn test_n_player_nash_equilibrium() {
        let eq = NPlayerNashEquilibrium {
            strategies: vec![
                MixedStrategy::uniform(2),
                MixedStrategy::uniform(2),
                MixedStrategy::uniform(3),
            ],
            payoffs: vec![1.0, 2.0, 1.5],
        };
        assert_eq!(eq.strategies.len(), 3);
        assert_eq!(eq.payoffs.len(), 3);
    }
}


// --- yaml
// title: l000_guard
// file_name: guard.rs
// file_location: ~/anomalon_kernel/omega_core/src/ascent/lambdas/l000/guard.rs
// status: Coal
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

//! # L000 — Guard Faculty Types
//!
//! Types produced by the Guard faculty of Pontius Pilate.
//! Structural health, audit results, and cohomological diagnostics.
//! These are the *output* types — the values the Guard generates.

use serde::{Deserialize, Serialize};

use super::lambda_hunter::{KolmogorovMetrics, MissingLambda, OrphanLambda};
use crate::ascent::theory::metas::meta_12::dgla_audit::DglaAuditResult;

// ============================================================================
// LambdaHealth — per-Lambda structural health
// ============================================================================

/// Health status of a single Lambda in the Ascent Tower.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LambdaHealth {
    pub id: String,
    pub numeric_id: u32,
    pub file_count: usize,
    pub total_loc: usize,
    pub test_count: usize,
    pub stub_count: usize,
    pub has_yaml_header: bool,
    pub is_registered: bool,
    /// Categorical markers found: impl Functor, impl Monad, etc.
    pub categorical_markers: Vec<String>,
    pub issues: Vec<String>,
}

impl LambdaHealth {
    pub fn is_healthy(&self) -> bool {
        self.stub_count == 0 && self.test_count > 0 && self.is_registered && self.issues.is_empty()
    }

    pub fn test_density(&self) -> f64 {
        if self.total_loc == 0 {
            return 0.0;
        }
        (self.test_count as f64 / self.total_loc as f64) * 100.0
    }
}

// ============================================================================
// TowerHealth — RG Stability Dashboard
// ============================================================================

/// Instrumentation for the Ascent Tower's structural stability.
/// Treating the Tower as a Renormalization Group (RG) flow over theory space.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TowerHealth {
    /// ℓ¹ coboundary residual: ε_δ = |δf|_1 (core SOT invariant)
    pub coboundary_residual: f64,
    /// Scale-independent entropy: H = log(|E| + 1)
    pub tower_entropy: f64,
    /// Longest depth path in the execution graph (DFS)
    pub max_dependency_depth: usize,
    /// Loop transformation topological drift: H_loop = |x_f - x_i|
    pub holonomy_drift: f64,
    /// Invocation ratio of derived lambdas vs generators: R = derived / generators
    pub generator_compression_ratio: f64,
    /// Speed of stabilization: C = |state_t+1 - state_t|
    pub convergence_rate: f64,
    /// Global Lambda activity ratio
    pub overall_lambda_utilization: f64,
}

// ============================================================================
// TowerAuditResult — the full Pontius Pilate audit
// ============================================================================

/// Complete Pontius Pilate audit of the UROS Ascent Tower.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TowerAuditResult {
    // -- Guard --
    pub lambdas: Vec<LambdaHealth>,
    pub total_lambdas: usize,
    pub total_files: usize,
    pub total_loc: usize,
    pub total_tests: usize,
    pub total_stubs: usize,
    pub healthy_count: usize,
    pub unhealthy_count: usize,
    pub dead_count: usize,
    pub health_score: f64,

    // -- Guard: H^1 Cohomological Diagnostic --
    pub h1_diagnostic: Option<H1CohomologyDiagnostic>,

    // -- Guard: DGLA Enforcement --
    pub dgla_audit: Option<DglaAuditResult>,

    // -- Hunter --
    pub missing_lambdas: Vec<MissingLambda>,
    pub orphan_lambdas: Vec<OrphanLambda>,

    // -- Builder (Kolmogorov) --
    pub kolmogorov: KolmogorovMetrics,

    // -- Verdict --
    pub verdict: String,

    // -- Drift --
    pub drift: Vec<super::lambda_hunter::RegistryDrift>,

    // -- RG Stability Dashboard --
    pub stability_gauges: Option<TowerHealth>,
}

/// H^1 cohomological diagnostic from the coend_sign engine.
///
/// Treats the inter-Lambda dependency graph as a lattice and runs
/// `analyze_coend_obstruction` to detect sign-like inconsistencies.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct H1CohomologyDiagnostic {
    /// Dimension of H^1(G; Z_2) — number of independent sign cycles.
    pub h1_dimension: usize,
    /// Whether the tower is "stoquastic" (no sign contradictions).
    pub is_stoquastic: bool,
    /// Number of sign-inconsistent dependency cycles detected.
    pub n_sign_cycles: usize,
    /// Stabilizer entropy: how much of the sign structure is gauge-removable.
    pub stabilizer_entropy: f64,
    /// Classification: "Stoquastic", "GaugeRemovable", or "TopologicallyIrreducible"
    pub classification: String,
}


// --- yaml
// title: l000_hunter
// file_name: hunter.rs
// file_location: ~/anomalon_kernel/omega_core/src/ascent/lambdas/l000/hunter.rs
// status: Coal
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

//! # L000 — Hunter & Builder Faculty Types
//!
//! Types produced by the Hunter (gap detection) and Builder (Kolmogorov
//! compression) faculties. These classify the Tower's dark matter and
//! structural efficiency.

use serde::{Deserialize, Serialize};

// ============================================================================
// Hunter Faculty Types
// ============================================================================

/// A Lambda that exists in the master registry but has no directory on disk.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct MissingLambda {
    pub id: u32,
    pub name: String,
    pub tier: u32,
    /// The synthesized prompt Pontius Pilate would send to the Omega Machine.
    pub synthesis_prompt: String,
}

/// A Lambda directory on disk with no entry in the master registry.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct OrphanLambda {
    pub id: String,
    pub loc: usize,
}

// ============================================================================
// Builder Faculty Types (Kolmogorov Compression)
// ============================================================================

/// Kolmogorov compression metrics for the Tower.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct KolmogorovMetrics {
    /// Total LOC across all Lambdas
    pub total_loc: usize,
    /// Number of Lambdas on disk
    pub lambda_count: usize,
    /// Average LOC per Lambda — lower is more compressed
    pub avg_loc_per_lambda: f64,
    /// Ratio of shared trait implementations to total functions
    pub structural_reuse_ratio: f64,
    /// Count of `impl` blocks detected (shared structure)
    pub impl_block_count: usize,
    /// Count of unique trait implementations (`impl Trait for Type`)
    pub trait_impl_count: usize,
    /// Estimated Kolmogorov proxy: LOC / (trait_impls + 1)
    /// Lower = more compressed. A tower that reuses categorical
    /// primitives (Functor, Monad, Adjunction) will score low.
    pub compression_ratio: f64,
}

// ============================================================================
// Registry Drift
// ============================================================================

/// A change detected between disk state and master registry.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum RegistryDrift {
    /// Lambda exists on disk but NOT in master_registry.yaml (Abadonna added it)
    Addition { id: u32, dir_name: String },
    /// Lambda exists in master_registry.yaml but NOT on disk (someone deleted it)
    Deletion { id: u32, name: String, tier: u32 },
}


// ── ENC Analyzers (Epistemic Natural Coding dimensions) ──
pub mod enc1_structural;
pub mod enc2_complexity;
pub mod enc2_representational;
pub mod enc3_transformational;
pub mod enc4_dynamical;
pub mod enc6_pedagogical;
pub mod enc7_linguistic;

// ── CODEX Analyzers (Analyst / Cartographer role tools) ──
pub mod codex1_hypergraph;
pub mod codex3_higher_arity;
pub mod codex4_information_flow;
pub mod codex5_creativity;
pub mod codex6_scaffolding;
pub mod codex7_modality;

// ── Substrate Analysis ──
pub mod expressibility;
// L300 (Silence Operator) is classified as ontology — it implements the
// Tarski/Gödel expressibility boundary (classifies/analyzes, does not compute).
// Source remains at ascent/algebra/lambdas/l300/ ; see lambdas.yaml for metadata.

// ── Infrastructure & Governance ──
pub mod core_types;
pub mod dependency_graph;
pub mod lambda_health_guard;
pub mod lambda_hunter;
pub mod sovereign_rules;
pub mod topological_constraints;

// ── Reasoning Structure (Ontology of the reasoning category) ──
pub mod reasoning_category;

// ── Tower Diagnostic Structure (relocated from l079 by audit) ──
pub mod tier_presheaf;
pub mod violation_presheaf;

// ── Self-Audit Presheaf (relocated from oe_application/autopoietic/ by Phase 1 Location Repair) ──
pub mod self_audit_presheaf;

// ── Quantum Execution Guard (L090 ontological types) ──
pub mod quantum_execution_guard;

// ── Chain Complex Types (consolidated from l028, l031) ──
pub mod chain_complex_types;

// ── Born Deviation Types (consolidated from l028 bell_tsirelson, falsification) ──
pub mod born_deviation_types;

// ── Simplicial Complex Types (consolidated from l023_3, l028) ──
pub mod simplicial_complex_types;

// ── Game Theory Types (consolidated from l033, l040, l250) ──
pub mod game_theory_types;

// ── Double Slit Types (consolidated from l028, l058) ──
pub mod double_slit_types;


// --- yaml
// title: quantum_execution_guard
// file_name: quantum_execution_guard.rs
// file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/theory/ontology/quantum_execution_guard.rs
// status: Coal
// invariance_level: Tier 15
// rule_001: present
// content_hash: PENDING
// lambda: L088
// tower_address: ascent/theory/ontology/quantum_execution_guard.rs
// ---

//! # Quantum Execution Guard — Channel Presheaf over Execution Traces
//!
//! Implements quantum-secure execution trace verification via CPTP channel presheaves.
//! Maps classical execution traces into quantum probability spaces and enforces
//! security constraints through coboundary analysis.
//!
//! ## Mathematical Framework
//!
//! An execution trace Γ = (γ₀ → γ₁ → ⋯ → γₙ) is lifted to a quantum channel presheaf:
//!
//! ```text
//! Q: ExecutionGraph^op → CPTP
//!     (γᵢ → γᵢ₊₁) ↦ Φᵢ
//! ```
//!
//! where each Φᵢ : D(ℋ) → D(ℋ) is a Completely Positive Trace-Preserving (CPTP) map.
//!
//! ## Security Constraints
//!
//! | Constraint           | Formula                         | Violation Signature         |
//! |----------------------|---------------------------------|-----------------------------|
//! | Unitarity Bound      | ‖Φᵢ − U(·)U†‖ < ε               | Irreversible state corruption |
//! | Entropy Non-Decrease | S(ρᵢ₊₁) ≥ S(ρᵢ) − δ             | Information leakage          |
//! | Purity Degradation   | Tr(ρᵢ²) − Tr(ρᵢ₊₁²) < τ          | Decoherence attack           |
//! | Trace Preservation   | Tr(Φᵢ(ρ)) = 1                   | State annihilation           |
//! | Complete Positivity  | (I ⊗ Φᵢ)(ρ) ≥ 0                 | Entanglement exploitation    |
//!
//! ## Coboundary Diagnostic
//!
//! The security coboundary measures channel composition failures:
//!
//! ```text
//! (δQ)(γᵢ → γⱼ → γₖ) = Φⱼ ∘ Φᵢ − Φ_{i→k}
//! ||δQ||₁ = Σ ||Φⱼ ∘ Φᵢ − Φ_{i→k}||_diamond
//! ```
//!
//! **Theorem (Security Invariant):** An execution trace is secure iff ||δQ||₁ = 0.
//!
//! ## Integration with Pontius Pilate
//!
//! This module provides the "Quantum Inquisitor" faculty to Pontius Pilate:
//! - Pre-compilation: Verify execution paths maintain CPTP structure
//! - Post-execution: Audit runtime traces for decoherence signatures
//! - H¹ Extension: ||δQ||₁ added to Tower Health metrics

use crate::ascent::theory::ontology::tier_presheaf::PresheafVerdict;
use nalgebra::DMatrix;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;

// ============================================================================
// STEP 1: EXECUTION STATE — Quantum Lift of Classical State
// ============================================================================

/// A classical execution state fingerprint.
///
/// This is the raw classical data that gets lifted into quantum probability space.
/// The fingerprint allows correlation between classical and quantum representations.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ExecutionFingerprint {
    /// Blake3 hash of the classical state
    pub hash: u64,
    /// Human-readable label for debugging
    pub label: String,
    /// Timestamp (monotonic counter or epoch millis)
    pub timestamp: u64,
}

/// Execution state lifted to quantum probability space.
///
/// Maps a classical execution point to a density matrix representation.
/// The density matrix captures the "superposition" of possible semantic
/// interpretations of the execution state.
#[derive(Debug, Clone)]
pub struct QuantumExecutionState {
    /// The density matrix ρ ∈ D(ℋ)
    pub density_matrix: DMatrix<f64>,
    /// Classical fingerprint for correlation
    pub fingerprint: ExecutionFingerprint,
    /// Cached purity: Tr(ρ²) ∈ [1/d, 1]
    pub purity: f64,
    /// Cached von Neumann entropy: S = -Tr(ρ log ρ) in nats
    pub entropy: f64,
    /// Hilbert space dimension
    pub dimension: usize,
}

impl QuantumExecutionState {
    /// Construct from a density matrix, computing cached metrics.
    pub fn from_density_matrix(rho: DMatrix<f64>, fingerprint: ExecutionFingerprint) -> Self {
        let dimension = rho.nrows();
        let purity = rho.iter().map(|x| x * x).sum();
        let entropy = Self::compute_entropy(&rho);
        Self {
            density_matrix: rho,
            fingerprint,
            purity,
            entropy,
            dimension,
        }
    }

    /// Construct a pure state |ψ⟩⟨ψ| from a state vector.
    pub fn from_pure_state(psi: &[f64], fingerprint: ExecutionFingerprint) -> Option<Self> {
        if psi.is_empty() {
            return None;
        }
        let n = psi.len();
        let mut rho = DMatrix::zeros(n, n);
        for i in 0..n {
            for j in 0..n {
                rho[(i, j)] = psi[i] * psi[j];
            }
        }
        Some(Self::from_density_matrix(rho, fingerprint))
    }

    /// Construct the maximally mixed state I/d.
    pub fn maximally_mixed(dim: usize, fingerprint: ExecutionFingerprint) -> Self {
        let rho = DMatrix::identity(dim, dim) / dim as f64;
        Self::from_density_matrix(rho, fingerprint)
    }

    /// Von Neumann entropy via eigendecomposition.
    fn compute_entropy(rho: &DMatrix<f64>) -> f64 {
        use nalgebra::SymmetricEigen;
        let eig = SymmetricEigen::new(rho.clone());
        let mut entropy = 0.0;
        for lambda in eig.eigenvalues.iter() {
            let lam = lambda.max(0.0);
            if lam > 1e-12 {
                entropy -= lam * lam.ln();
            }
        }
        entropy
    }

    /// Check if the state is valid (Hermitian, unit trace, PSD).
    pub fn is_valid(&self) -> bool {
        let tol = 1e-10;
        let n = self.density_matrix.nrows();

        // Hermiticity (symmetry for real matrices)
        for i in 0..n {
            for j in (i + 1)..n {
                if (self.density_matrix[(i, j)] - self.density_matrix[(j, i)]).abs() > tol {
                    return false;
                }
            }
        }

        // Unit trace
        let trace: f64 = (0..n).map(|i| self.density_matrix[(i, i)]).sum();
        if (trace - 1.0).abs() > tol {
            return false;
        }

        // Positive semi-definite (all eigenvalues >= -tol)
        use nalgebra::SymmetricEigen;
        let eig = SymmetricEigen::new(self.density_matrix.clone());
        eig.eigenvalues.iter().all(|&lambda| lambda > -tol)
    }
}

// ============================================================================
// STEP 2: QUANTUM CHANNEL — CPTP Maps Between States
// ============================================================================

/// A Kraus operator Aₖ in the Kraus decomposition Φ(ρ) = Σₖ Aₖ ρ Aₖ†.
#[derive(Debug, Clone)]
pub struct KrausOperator {
    pub matrix: DMatrix<f64>,
}

/// A quantum channel Φ: D(ℋ) → D(ℋ) represented via Kraus decomposition.
///
/// A channel is CPTP (Completely Positive, Trace-Preserving) iff:
/// - Kraus operators satisfy: Σₖ Aₖ† Aₖ = I (trace preservation)
/// - The map (I ⊗ Φ)(ρ) ≥ 0 for any extension (complete positivity)
///
/// The Kraus representation automatically satisfies complete positivity.
#[derive(Debug, Clone)]
pub struct QuantumChannel {
    /// Kraus operators defining the channel
    pub kraus_operators: Vec<KrausOperator>,
    /// Input/output Hilbert space dimension
    pub dimension: usize,
    /// Cached diamond norm (operator norm for channels)
    pub diamond_norm: Option<f64>,
    /// Edge label (source → target state indices)
    pub edge: (usize, usize),
}

impl QuantumChannel {
    /// Construct a channel from Kraus operators.
    ///
    /// Verifies the trace-preservation condition: Σ Aₖ† Aₖ ≈ I.
    pub fn from_kraus(
        operators: Vec<DMatrix<f64>>,
        edge: (usize, usize),
    ) -> Result<Self, ChannelError> {
        if operators.is_empty() {
            return Err(ChannelError::EmptyKraus);
        }

        let dim = operators[0].nrows();
        if operators
            .iter()
            .any(|a| a.nrows() != dim || a.ncols() != dim)
        {
            return Err(ChannelError::DimensionMismatch);
        }

        // Verify trace preservation: Σ Aₖ† Aₖ = I
        let mut sum_adag_a = DMatrix::zeros(dim, dim);
        for a in &operators {
            sum_adag_a += a.transpose() * a;
        }

        let identity = DMatrix::identity(dim, dim);
        let diff: f64 = (sum_adag_a - identity)
            .iter()
            .map(|x| x * x)
            .sum::<f64>()
            .sqrt();

        if diff > 1e-6 {
            return Err(ChannelError::NotTracePreserving { deviation: diff });
        }

        let kraus_operators = operators
            .into_iter()
            .map(|m| KrausOperator { matrix: m })
            .collect();

        Ok(Self {
            kraus_operators,
            dimension: dim,
            diamond_norm: None,
            edge,
        })
    }

    /// Construct the identity channel (no evolution).
    pub fn identity(dim: usize, edge: (usize, usize)) -> Self {
        Self {
            kraus_operators: vec![KrausOperator {
                matrix: DMatrix::identity(dim, dim),
            }],
            dimension: dim,
            diamond_norm: Some(1.0),
            edge,
        }
    }

    /// Construct a unitary channel Φ(ρ) = U ρ U†.
    pub fn unitary(u: DMatrix<f64>, edge: (usize, usize)) -> Result<Self, ChannelError> {
        let dim = u.nrows();
        if u.nrows() != u.ncols() {
            return Err(ChannelError::DimensionMismatch);
        }

        // Verify unitarity: U† U = I
        let udag_u = u.transpose() * &u;
        let identity = DMatrix::identity(dim, dim);
        let diff: f64 = (udag_u - identity)
            .iter()
            .map(|x| x * x)
            .sum::<f64>()
            .sqrt();

        if diff > 1e-6 {
            return Err(ChannelError::NotUnitary { deviation: diff });
        }

        Ok(Self {
            kraus_operators: vec![KrausOperator { matrix: u }],
            dimension: dim,
            diamond_norm: Some(1.0),
            edge,
        })
    }

    /// Apply the channel to a density matrix: Φ(ρ) = Σₖ Aₖ ρ Aₖ†.
    pub fn apply(&self, rho: &DMatrix<f64>) -> Result<DMatrix<f64>, ChannelError> {
        if rho.nrows() != self.dimension || rho.ncols() != self.dimension {
            return Err(ChannelError::DimensionMismatch);
        }

        let mut result = DMatrix::zeros(self.dimension, self.dimension);
        for kraus in &self.kraus_operators {
            let a_rho = &kraus.matrix * rho;
            result += &a_rho * kraus.matrix.transpose();
        }
        Ok(result)
    }

    /// Compose two channels: (Φ₂ ∘ Φ₁)(ρ) = Φ₂(Φ₁(ρ)).
    ///
    /// The composed channel has Kraus operators {A_i ⊗ B_j} where
    /// Φ₁ = {Aᵢ} and Φ₂ = {Bⱼ}.
    pub fn compose(&self, other: &QuantumChannel) -> Result<QuantumChannel, ChannelError> {
        if self.dimension != other.dimension {
            return Err(ChannelError::DimensionMismatch);
        }

        // Compose Kraus operators: C_{ij} = B_j A_i
        let mut composed_kraus = Vec::new();
        for a in &self.kraus_operators {
            for b in &other.kraus_operators {
                composed_kraus.push(&b.matrix * &a.matrix);
            }
        }

        QuantumChannel::from_kraus(composed_kraus, (self.edge.0, other.edge.1))
    }

    /// Compute the channel difference norm: ||Φ₁ - Φ₂||.
    ///
    /// Uses the Frobenius norm of the Choi matrix difference as a proxy.
    pub fn difference_norm(&self, other: &QuantumChannel) -> f64 {
        if self.dimension != other.dimension {
            return f64::INFINITY;
        }

        // Compute Choi matrices and take Frobenius norm of difference
        let choi_self = self.choi_matrix();
        let choi_other = other.choi_matrix();

        let diff = choi_self - choi_other;
        diff.iter().map(|x| x * x).sum::<f64>().sqrt()
    }

    /// Compute the Choi matrix (Choi-Jamiołkowski isomorphism).
    ///
    /// For channel Φ: J(Φ) = (I ⊗ Φ)(|Ω⟩⟨Ω|) where |Ω⟩ = Σᵢ |i⟩|i⟩/√d.
    fn choi_matrix(&self) -> DMatrix<f64> {
        let d = self.dimension;
        let d2 = d * d;
        let mut choi = DMatrix::zeros(d2, d2);

        // |Ω⟩⟨Ω| = Σᵢⱼ |i⟩⟨j| ⊗ |i⟩⟨j| / d
        // J(Φ) = Σᵢⱼ |i⟩⟨j| ⊗ Φ(|i⟩⟨j|) / d
        for i in 0..d {
            for j in 0..d {
                // |i⟩⟨j|
                let mut ket_bra = DMatrix::zeros(d, d);
                ket_bra[(i, j)] = 1.0;

                // Φ(|i⟩⟨j|)
                let phi_ket_bra = self
                    .apply(&ket_bra)
                    .unwrap_or_else(|_| DMatrix::zeros(d, d));

                // Insert into Choi matrix block
                for k in 0..d {
                    for l in 0..d {
                        choi[(i * d + k, j * d + l)] = phi_ket_bra[(k, l)] / d as f64;
                    }
                }
            }
        }
        choi
    }
}

/// Errors that can occur during channel construction or application.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum ChannelError {
    /// No Kraus operators provided
    EmptyKraus,
    /// Operator dimensions don't match
    DimensionMismatch,
    /// Σ Aₖ† Aₖ ≠ I (not trace-preserving)
    NotTracePreserving { deviation: f64 },
    /// U† U ≠ I (not unitary)
    NotUnitary { deviation: f64 },
}

// ============================================================================
// STEP 3: CHANNEL PRESHEAF — Presheaf over Execution Graph
// ============================================================================

/// An edge in the execution graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ExecutionEdge {
    pub source: usize,
    pub target: usize,
}

/// The channel presheaf Q: ExecutionGraph^op → CPTP.
///
/// Assigns a quantum channel to each transition in the execution trace.
#[derive(Debug, Clone)]
pub struct ChannelPresheaf {
    /// Quantum states at each execution point
    pub states: Vec<QuantumExecutionState>,
    /// Channels between adjacent states
    pub channels: HashMap<ExecutionEdge, QuantumChannel>,
    /// Cached total coboundary norm
    pub coboundary_norm: f64,
    /// Whether the presheaf is computed
    pub is_computed: bool,
}

impl ChannelPresheaf {
    /// Create an empty presheaf.
    pub fn empty() -> Self {
        Self {
            states: Vec::new(),
            channels: HashMap::new(),
            coboundary_norm: 0.0,
            is_computed: false,
        }
    }

    /// Add a state to the presheaf.
    pub fn add_state(&mut self, state: QuantumExecutionState) {
        self.states.push(state);
        self.is_computed = false;
    }

    /// Add a channel between two states.
    pub fn add_channel(&mut self, channel: QuantumChannel) {
        let edge = ExecutionEdge {
            source: channel.edge.0,
            target: channel.edge.1,
        };
        self.channels.insert(edge, channel);
        self.is_computed = false;
    }

    /// Compute the coboundary norm ||δQ||₁.
    ///
    /// For each composition triangle (i → j → k), compute:
    /// δ_{ijk} = ||Φⱼₖ ∘ Φᵢⱼ - Φᵢₖ||
    ///
    /// Total coboundary: ||δQ||₁ = Σ δ_{ijk}
    pub fn compute_coboundary(&mut self) -> f64 {
        if self.is_computed {
            return self.coboundary_norm;
        }

        let mut total_norm = 0.0;
        let n = self.states.len();

        // Check all triangles (i → j → k)
        for i in 0..n {
            for j in (i + 1)..n {
                for k in (j + 1)..n {
                    let edge_ij = ExecutionEdge {
                        source: i,
                        target: j,
                    };
                    let edge_jk = ExecutionEdge {
                        source: j,
                        target: k,
                    };
                    let edge_ik = ExecutionEdge {
                        source: i,
                        target: k,
                    };

                    // Get channels if they exist
                    let phi_ij = self.channels.get(&edge_ij);
                    let phi_jk = self.channels.get(&edge_jk);
                    let phi_ik = self.channels.get(&edge_ik);

                    // If we have a triangle, check composition consistency
                    if let (Some(c_ij), Some(c_jk), Some(c_ik)) = (phi_ij, phi_jk, phi_ik) {
                        // Compose Φⱼₖ ∘ Φᵢⱼ
                        if let Ok(composed) = c_ij.compose(c_jk) {
                            // Compute ||composed - Φᵢₖ||
                            let diff = composed.difference_norm(c_ik);
                            total_norm += diff;
                        }
                    }
                }
            }
        }

        self.coboundary_norm = total_norm;
        self.is_computed = true;
        total_norm
    }
}

// ============================================================================
// STEP 4: SECURITY METRICS — Quantum Security Diagnostics
// ============================================================================

/// Individual security metric violation.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SecurityViolation {
    /// Type of violation
    pub violation_type: ViolationType,
    /// Execution edge where violation occurred
    pub edge: ExecutionEdge,
    /// Magnitude of the violation
    pub magnitude: f64,
    /// Human-readable description
    pub description: String,
}

/// Types of security violations.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum ViolationType {
    /// Channel is not sufficiently unitary
    UnitarityBreach { deviation: f64 },
    /// Entropy decreased too much (information leakage)
    EntropyLeakage { delta_s: f64 },
    /// Purity dropped too fast (decoherence attack)
    PurityDegradation { delta_purity: f64 },
    /// Trace not preserved (state annihilation)
    TraceViolation { trace: f64 },
    /// Coboundary non-zero (composition failure)
    CoboundaryDefect { norm: f64 },
}

/// Thresholds for security constraint enforcement.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct SecurityThresholds {
    /// Maximum unitarity deviation: ||Φ - U(·)U†|| < ε
    pub unitarity_epsilon: f64,
    /// Maximum entropy decrease: ΔS > -δ
    pub entropy_delta: f64,
    /// Maximum purity drop per step
    pub purity_tau: f64,
    /// Coboundary tolerance for Diamond verdict
    pub coboundary_diamond: f64,
    /// Coboundary tolerance for Gold verdict
    pub coboundary_gold: f64,
    /// Coboundary tolerance for Silver verdict
    pub coboundary_silver: f64,
}

impl Default for SecurityThresholds {
    fn default() -> Self {
        Self {
            unitarity_epsilon: 0.1,
            entropy_delta: 0.5,
            purity_tau: 0.2,
            coboundary_diamond: 1e-10,
            coboundary_gold: 0.1,
            coboundary_silver: 1.0,
        }
    }
}

/// Complete security verdict for an execution trace.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct QuantumSecurityVerdict {
    /// Overall verdict (reuses tier_presheaf's enum)
    pub verdict: PresheafVerdict,
    /// List of security violations
    pub violations: Vec<SecurityViolation>,
    /// Maximum purity drop observed
    pub max_purity_drop: f64,
    /// Entropy gradient across trace (positive = increasing)
    pub entropy_gradient: f64,
    /// Maximum unitarity deviation
    pub max_unitarity_deviation: f64,
    /// Total coboundary norm
    pub coboundary_norm: f64,
    /// Number of states analyzed
    pub n_states: usize,
    /// Number of channels analyzed
    pub n_channels: usize,
}

impl QuantumSecurityVerdict {
    /// Compute verdict from metrics and thresholds.
    pub fn from_metrics(presheaf: &ChannelPresheaf, thresholds: &SecurityThresholds) -> Self {
        let mut violations = Vec::new();
        let mut max_purity_drop = 0.0f64;
        let max_unitarity_deviation = 0.0f64;
        let mut entropy_sum = 0.0f64;
        let n_states = presheaf.states.len();
        let n_channels = presheaf.channels.len();

        // Analyze purity and entropy gradients
        for i in 0..n_states.saturating_sub(1) {
            let s_i = &presheaf.states[i];
            let s_j = &presheaf.states[i + 1];

            // Purity degradation
            let purity_drop = s_i.purity - s_j.purity;
            max_purity_drop = max_purity_drop.max(purity_drop);
            if purity_drop > thresholds.purity_tau {
                violations.push(SecurityViolation {
                    violation_type: ViolationType::PurityDegradation {
                        delta_purity: purity_drop,
                    },
                    edge: ExecutionEdge {
                        source: i,
                        target: i + 1,
                    },
                    magnitude: purity_drop,
                    description: format!(
                        "Purity dropped by {:.4} (threshold: {:.4})",
                        purity_drop, thresholds.purity_tau
                    ),
                });
            }

            // Entropy leakage (entropy should not decrease much)
            let entropy_delta = s_j.entropy - s_i.entropy;
            entropy_sum += entropy_delta;
            if entropy_delta < -thresholds.entropy_delta {
                violations.push(SecurityViolation {
                    violation_type: ViolationType::EntropyLeakage {
                        delta_s: entropy_delta,
                    },
                    edge: ExecutionEdge {
                        source: i,
                        target: i + 1,
                    },
                    magnitude: -entropy_delta,
                    description: format!(
                        "Entropy decreased by {:.4} nats (threshold: {:.4})",
                        -entropy_delta, thresholds.entropy_delta
                    ),
                });
            }
        }

        let entropy_gradient = if n_states > 1 {
            entropy_sum / (n_states - 1) as f64
        } else {
            0.0
        };

        // Check coboundary
        let coboundary_norm = presheaf.coboundary_norm;
        if coboundary_norm > thresholds.coboundary_diamond {
            violations.push(SecurityViolation {
                violation_type: ViolationType::CoboundaryDefect {
                    norm: coboundary_norm,
                },
                edge: ExecutionEdge {
                    source: 0,
                    target: n_states.saturating_sub(1),
                },
                magnitude: coboundary_norm,
                description: format!(
                    "Coboundary norm {:.6} exceeds Diamond threshold {:.6}",
                    coboundary_norm, thresholds.coboundary_diamond
                ),
            });
        }

        // Determine verdict
        let verdict = if coboundary_norm < thresholds.coboundary_diamond && violations.is_empty() {
            PresheafVerdict::Diamond
        } else if coboundary_norm < thresholds.coboundary_gold {
            PresheafVerdict::Gold {
                curvature: coboundary_norm,
            }
        } else if coboundary_norm < thresholds.coboundary_silver {
            PresheafVerdict::Silver {
                curvature: coboundary_norm,
                n_tears: violations.len(),
            }
        } else {
            PresheafVerdict::Coal {
                curvature: coboundary_norm,
                n_tears: violations.len(),
            }
        };

        Self {
            verdict,
            violations,
            max_purity_drop,
            entropy_gradient,
            max_unitarity_deviation,
            coboundary_norm,
            n_states,
            n_channels,
        }
    }

    /// Render as markdown report.
    pub fn render_markdown(&self) -> String {
        let mut md = String::new();
        md.push_str("### Quantum Execution Security Audit\n\n");

        let verdict_str = match &self.verdict {
            PresheafVerdict::Diamond => "🔷 DIAMOND — Zero coboundary, secure".to_string(),
            PresheafVerdict::Gold { curvature } => {
                format!("🥇 GOLD — Curvature {:.6} (repairable)", curvature)
            }
            PresheafVerdict::Silver { curvature, n_tears } => {
                format!("🥈 SILVER — Curvature {:.6}, {} tears", curvature, n_tears)
            }
            PresheafVerdict::Coal { curvature, n_tears } => {
                format!(
                    "⚫ COAL — Curvature {:.6}, {} tears (INSECURE)",
                    curvature, n_tears
                )
            }
        };
        md.push_str(&format!("**Verdict:** {}\n\n", verdict_str));

        md.push_str("| Metric | Value |\n");
        md.push_str("|--------|-------|\n");
        md.push_str(&format!("| States analyzed | {} |\n", self.n_states));
        md.push_str(&format!("| Channels analyzed | {} |\n", self.n_channels));
        md.push_str(&format!(
            "| Max purity drop | {:.6} |\n",
            self.max_purity_drop
        ));
        md.push_str(&format!(
            "| Entropy gradient | {:.6} nats/step |\n",
            self.entropy_gradient
        ));
        md.push_str(&format!(
            "| Coboundary norm | {:.6} |\n",
            self.coboundary_norm
        ));

        if !self.violations.is_empty() {
            md.push_str("\n#### Violations\n\n");
            md.push_str("| Edge | Type | Magnitude |\n");
            md.push_str("|------|------|----------|\n");
            for v in &self.violations {
                let type_str = match &v.violation_type {
                    ViolationType::UnitarityBreach { .. } => "Unitarity",
                    ViolationType::EntropyLeakage { .. } => "Entropy Leak",
                    ViolationType::PurityDegradation { .. } => "Purity Drop",
                    ViolationType::TraceViolation { .. } => "Trace",
                    ViolationType::CoboundaryDefect { .. } => "Coboundary",
                };
                md.push_str(&format!(
                    "| {}→{} | {} | {:.6} |\n",
                    v.edge.source, v.edge.target, type_str, v.magnitude
                ));
            }
        }

        md
    }
}

// ============================================================================
// STEP 5: TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn make_fingerprint(label: &str) -> ExecutionFingerprint {
        ExecutionFingerprint {
            hash: 0,
            label: label.to_string(),
            timestamp: 0,
        }
    }

    #[test]
    fn test_pure_state_construction() {
        let psi = vec![1.0, 0.0];
        let state = QuantumExecutionState::from_pure_state(&psi, make_fingerprint("test"))
            .expect("Should construct pure state");
        assert!(state.is_valid(), "Pure state should be valid");
        assert!(
            (state.purity - 1.0).abs() < 1e-10,
            "Pure state purity should be 1.0"
        );
        assert!(
            state.entropy.abs() < 1e-10,
            "Pure state entropy should be 0"
        );
    }

    #[test]
    fn test_maximally_mixed_state() {
        let state = QuantumExecutionState::maximally_mixed(4, make_fingerprint("mixed"));
        assert!(state.is_valid(), "Maximally mixed state should be valid");
        assert!(
            (state.purity - 0.25).abs() < 1e-10,
            "Maximally mixed dim=4 purity should be 0.25"
        );
    }

    #[test]
    fn test_identity_channel() {
        let channel = QuantumChannel::identity(2, (0, 1));
        let rho = DMatrix::from_row_slice(2, 2, &[0.5, 0.0, 0.0, 0.5]);
        let result = channel.apply(&rho).expect("Identity should apply");
        let diff: f64 = (result - &rho).iter().map(|x| x * x).sum::<f64>().sqrt();
        assert!(diff < 1e-10, "Identity channel should preserve state");
    }

    #[test]
    fn test_unitary_channel() {
        // Hadamard: H = [[1,1],[1,-1]] / sqrt(2)
        let h = 1.0 / 2.0f64.sqrt();
        let u = DMatrix::from_row_slice(2, 2, &[h, h, h, -h]);
        let channel =
            QuantumChannel::unitary(u.clone(), (0, 1)).expect("Hadamard should be unitary");

        // Apply to |0⟩⟨0|
        let rho = DMatrix::from_row_slice(2, 2, &[1.0, 0.0, 0.0, 0.0]);
        let result = channel.apply(&rho).expect("Should apply");

        // Result should be |+⟩⟨+| = [[0.5, 0.5], [0.5, 0.5]]
        assert!(
            (result[(0, 0)] - 0.5).abs() < 1e-10,
            "Hadamard|0⟩ should give |+⟩"
        );
    }

    #[test]
    fn test_channel_composition() {
        // Two identity channels compose to identity
        let c1 = QuantumChannel::identity(2, (0, 1));
        let c2 = QuantumChannel::identity(2, (1, 2));
        let composed = c1.compose(&c2).expect("Identities should compose");
        assert_eq!(composed.edge, (0, 2), "Composed edge should span both");
    }

    #[test]
    fn test_presheaf_coboundary_zero_for_consistent_channels() {
        // Create a consistent triangle: all identity channels
        let mut presheaf = ChannelPresheaf::empty();

        // Add three states
        for i in 0..3 {
            presheaf.add_state(QuantumExecutionState::maximally_mixed(
                2,
                make_fingerprint(&format!("state_{}", i)),
            ));
        }

        // Add identity channels for all edges
        presheaf.add_channel(QuantumChannel::identity(2, (0, 1)));
        presheaf.add_channel(QuantumChannel::identity(2, (1, 2)));
        presheaf.add_channel(QuantumChannel::identity(2, (0, 2)));

        let coboundary = presheaf.compute_coboundary();
        assert!(
            coboundary < 1e-10,
            "Consistent channels should have zero coboundary, got {}",
            coboundary
        );
    }

    #[test]
    fn test_security_verdict_diamond() {
        let mut presheaf = ChannelPresheaf::empty();

        // Add two identical pure states
        let psi = vec![1.0, 0.0];
        presheaf.add_state(
            QuantumExecutionState::from_pure_state(&psi, make_fingerprint("s0")).unwrap(),
        );
        presheaf.add_state(
            QuantumExecutionState::from_pure_state(&psi, make_fingerprint("s1")).unwrap(),
        );

        // Add identity channel
        presheaf.add_channel(QuantumChannel::identity(2, (0, 1)));

        let verdict =
            QuantumSecurityVerdict::from_metrics(&presheaf, &SecurityThresholds::default());

        assert!(
            matches!(verdict.verdict, PresheafVerdict::Diamond),
            "Identical states with identity channel should be Diamond"
        );
        assert!(verdict.violations.is_empty(), "Should have no violations");
    }

    #[test]
    fn test_security_verdict_detects_purity_drop() {
        let mut presheaf = ChannelPresheaf::empty();

        // Start with pure state
        let psi = vec![1.0, 0.0];
        presheaf.add_state(
            QuantumExecutionState::from_pure_state(&psi, make_fingerprint("s0")).unwrap(),
        );

        // End with maximally mixed (large purity drop)
        presheaf.add_state(QuantumExecutionState::maximally_mixed(
            2,
            make_fingerprint("s1"),
        ));

        // Set low threshold to trigger violation
        let thresholds = SecurityThresholds {
            purity_tau: 0.1,
            ..Default::default()
        };

        let verdict = QuantumSecurityVerdict::from_metrics(&presheaf, &thresholds);

        assert!(
            verdict.max_purity_drop > 0.4,
            "Should detect large purity drop"
        );
        assert!(
            !verdict.violations.is_empty(),
            "Should have violations for purity drop"
        );
    }

    #[test]
    fn test_channel_not_trace_preserving_fails() {
        // Non-trace-preserving operator
        let bad_kraus = DMatrix::from_row_slice(2, 2, &[2.0, 0.0, 0.0, 2.0]);
        let result = QuantumChannel::from_kraus(vec![bad_kraus], (0, 1));
        assert!(
            matches!(result, Err(ChannelError::NotTracePreserving { .. })),
            "Non-trace-preserving should fail"
        );
    }

    #[test]
    fn test_choi_matrix_identity() {
        let channel = QuantumChannel::identity(2, (0, 1));
        let choi = channel.choi_matrix();
        // Choi matrix of identity is |Ω⟩⟨Ω| = maximally entangled state / d
        // For dim=2: trace should be 1
        let trace: f64 = (0..4).map(|i| choi[(i, i)]).sum();
        assert!(
            (trace - 1.0).abs() < 1e-10,
            "Choi matrix trace should be 1, got {}",
            trace
        );
    }

    #[test]
    fn test_markdown_rendering() {
        let mut presheaf = ChannelPresheaf::empty();
        presheaf.add_state(QuantumExecutionState::maximally_mixed(
            2,
            make_fingerprint("s0"),
        ));
        presheaf.add_state(QuantumExecutionState::maximally_mixed(
            2,
            make_fingerprint("s1"),
        ));

        let verdict =
            QuantumSecurityVerdict::from_metrics(&presheaf, &SecurityThresholds::default());
        let md = verdict.render_markdown();

        assert!(md.contains("Quantum Execution Security Audit"));
        assert!(md.contains("Verdict"));
    }
}


//! --- yaml
//! title: reasoning_category
//! file_name: reasoning_category.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l029/reasoning_category.rs
//! lambda: L029
//! tower_address: ascent/lambdas/l029/reasoning_category.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Category of Reasoning
//! substrate: Rust
//! content_hash: 7059db2bbdc580eccf8576b073efa55bc103095bc8f03e74443f3f26e595c159
//! version: 2
//! ---
//!
//! # Reasoning Category (Cat_reason)
//!
//! Formalizes the architecture into a mathematically crisp category, directly
//! responding to Single Obstruction Theory referee recommendations.
//!
//! - **Objects**: Reasoning states (e.g., intermediate theorem data, contexts)
//! - **Morphisms**: Inference steps (Lambdas transitioning state A -> state B)
//! - **Functors**: Domain translations (e.g., Geometry -> Algebra)
//! - **Natural Transformations**: Abstraction bridges (connecting structurally equivalent inference paths)
//! - **Hallucination**: Defined precisely as a morphism that cannot embed in the Ascent Tower (non-dilatability).

use crate::ascent::lambdas::l161::structcat::MorphismKind;

/// A state of reasoning within the agent.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct ReasoningState {
    pub context_id: String,
    pub domain: String,
    pub entropy_bits: usize,
}

/// An inference step transforming one reasoning state to another.
#[derive(Debug, Clone)]
pub struct InferenceStep {
    pub lambda_id: String,
    pub source: ReasoningState,
    pub target: ReasoningState,
    pub morphism_kind: MorphismKind,
}

/// A Domain Translation (Functor) moving reasoning from one domain to another.
#[derive(Debug, Clone)]
pub struct DomainTranslation {
    pub source_domain: String,
    pub target_domain: String,
    /// Maps objects
    pub object_map_name: String,
    /// Maps arrows
    pub morphism_map_name: String,
}

/// Abstraction Bridge (Natural Transformation) between two functors.
#[derive(Debug, Clone)]
pub struct AbstractionBridge {
    pub source_functor: DomainTranslation,
    pub target_functor: DomainTranslation,
    pub components: Vec<String>, // Family of morphisms for each object
}

#[derive(Debug)]
pub enum EmbeddingResult {
    /// The inference step smoothly validly routes through the tower.
    ValidEmbed,
    /// The inference step cannot embed, formally defining a Hallucination.
    Hallucination(String),
}

/// The Reasoning Category itself.
pub struct ReasoningCategory {
    pub states: Vec<ReasoningState>,
    pub inferences: Vec<InferenceStep>,
}

impl Default for ReasoningCategory {
    fn default() -> Self {
        Self::new()
    }
}

impl ReasoningCategory {
    pub fn new() -> Self {
        Self {
            states: Vec::new(),
            inferences: Vec::new(),
        }
    }

    /// Add an object to the category.
    pub fn add_state(&mut self, state: ReasoningState) {
        self.states.push(state);
    }

    /// Add a morphism to the category.
    pub fn add_inference(&mut self, step: InferenceStep) {
        self.inferences.push(step);
    }

    /// Determines if a proposed inference step is mathematically valid (can embed in the tower).
    /// Hallucinations are categorized as morphisms with no valid tower section.
    pub fn check_embedding(
        &self,
        step: &InferenceStep,
        verified_tower_lambdas: &[String],
    ) -> EmbeddingResult {
        // A simple topological check: does the lambda exist in the validated tower registry?
        if verified_tower_lambdas.contains(&step.lambda_id) {
            EmbeddingResult::ValidEmbed
        } else {
            EmbeddingResult::Hallucination(format!(
                "Morphism {} from {} to {} failed to embed in the Ascent Tower. This is a formal computation hallucination.",
                step.lambda_id, step.source.context_id, step.target.context_id
            ))
        }
    }
}


//! --- yaml
//! title: self_audit_presheaf
//! file_name: self_audit_presheaf.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/self_audit_presheaf.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 1d2edb96f40cf76147c5e5eef9a4be2a2b3da12516793c22d60184815b83c489
//! version: 2
//! ---

//! # Self-Audit Presheaf: F: AscentPoset^op → Ω
//!
//! Constructs a presheaf over the Omniversal Ascent poset (Meta-11 through Meta-26)
//! from the system's `EpistemicTrace`. The presheaf assigns an `OmegaVerdict` section
//! to each meta-level, and restriction maps propagate verdicts downward using the
//! existing `forget` functors (higher → lower = verdict meets).
//!
//! ## Coherence Criterion
//!
//! The system's self-reflection is globally consistent iff:
//!
//! ```text
//!   ||δσ||₁ = 0   ⟺   H¹(AscentPoset; Ω) = 0
//! ```
//!
//! where δσ is the coboundary of the section σ (verdict assignment).
//!
//! ## Architecture
//!
//! ```text
//! EpistemicTrace ──lift──→ SelfAuditPresheaf ──audit──→ AuditResult
//!                              │                            │
//!                              │  sections: Meta → Ω        │  norm, tears, H¹
//!                              │  restriction: n+1 → n      │
//!                              └────────────────────────────-┘
//! ```

use std::collections::BTreeMap;
use std::fmt;

use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;
use crate::omega_engine::agent_functor::EpistemicTrace;

// ============================================================================
// Ascent Poset: the base category
// ============================================================================

/// The minimal meta-level in the Omniversal Ascent (Affine types).
pub const META_MIN: u8 = 11;
/// The maximal meta-level in the Omniversal Ascent (The Continuum).
pub const META_MAX: u8 = 26;

/// Covering relations in the Ascent Poset.
/// Each tuple (lower, higher) represents a morphism lower → higher in the poset,
/// which induces a restriction map higher → lower in the presheaf (contravariance).
///
/// The levels correspond to:
///   11: Affine (Azazel)       12: Cohomological (Ariadne)
///   13: Conformal (Srinivasa) 14: Kolmogorov (Kolmogorov)
///   15: HoTT (Grothendieck)   16: Topos Boundary (Boole)
///   17: Autopoietic (the Forge's self-modification endofunctor)
///   18: Orbit Reduction       19: Rewrite Engine
///   20: Symmetry Break (Giordano)
///   21-26: Extended Ascent (Magic Gap, Proof Types, through The Continuum)
pub fn covering_edges() -> Vec<(u8, u8)> {
    (META_MIN..META_MAX).map(|n| (n, n + 1)).collect()
}

// ============================================================================
// MetaSection: a section of the presheaf at one meta-level
// ============================================================================

/// A section of the self-audit presheaf at a single meta-level.
///
/// Carries the OmegaVerdict (the truth value in the Heyting algebra Ω)
/// plus optional diagnostic metadata.
#[derive(Clone, Debug, PartialEq)]
pub struct MetaSection {
    /// The meta-level this section is assigned to.
    pub level: u8,
    /// The OmegaVerdict at this level.
    pub verdict: OmegaVerdict,
    /// Coherence score: 1.0 = fully coherent, 0.0 = fully torn.
    pub coherence: f64,
    /// Optional Betti certificate hash (from boundary check at this level).
    pub betti_hash: Option<u64>,
}

impl MetaSection {
    /// Create a section from a verdict.
    pub fn new(level: u8, verdict: OmegaVerdict) -> Self {
        let coherence = match verdict {
            OmegaVerdict::Diamond | OmegaVerdict::SovereignMirror => 1.0,
            OmegaVerdict::SovereignParadox => 0.8,
            OmegaVerdict::Goo => 0.5,
            OmegaVerdict::Coal => 0.2,
            OmegaVerdict::Void => 0.0,
        };
        Self {
            level,
            verdict,
            coherence,
            betti_hash: None,
        }
    }

    /// Attach a Betti certificate hash.
    pub fn with_betti_hash(mut self, hash: u64) -> Self {
        self.betti_hash = Some(hash);
        self
    }

    /// The numeric rank of this verdict in the Heyting lattice (0..5).
    pub fn verdict_rank(&self) -> u8 {
        match self.verdict {
            OmegaVerdict::Void => 0,
            OmegaVerdict::Coal => 1,
            OmegaVerdict::Goo => 2,
            OmegaVerdict::SovereignParadox => 3,
            OmegaVerdict::SovereignMirror => 4,
            OmegaVerdict::Diamond => 5,
        }
    }
}

// ============================================================================
// Coboundary defect: δσ at a single covering edge
// ============================================================================

/// A single coboundary defect at a covering edge (lower → higher).
#[derive(Clone, Debug)]
pub struct CoboundaryDefect {
    /// The lower meta-level.
    pub lower: u8,
    /// The higher meta-level.
    pub higher: u8,
    /// The verdict at the lower level.
    pub lower_verdict: OmegaVerdict,
    /// The verdict at the higher level.
    pub higher_verdict: OmegaVerdict,
    /// The restriction of the higher verdict to the lower level.
    /// For the presheaf: F(lower → higher) : F(higher) → F(lower).
    pub restricted_verdict: OmegaVerdict,
    /// The defect magnitude: |rank(restricted) - rank(actual)|.
    pub defect: u32,
}

// ============================================================================
// AuditResult: the full audit output
// ============================================================================

/// The result of a self-audit computation.
#[derive(Clone, Debug)]
pub struct AuditResult {
    /// The L₁ coboundary norm: ||δσ||₁ = Σ |defect(e)| over all covering edges.
    /// Zero means the presheaf is globally consistent (fixed point).
    pub coboundary_norm: u32,
    /// Number of meta-levels with sections.
    pub n_sections: usize,
    /// Number of covering edges with non-zero defect (tears).
    pub n_tears: usize,
    /// The individual defects at each covering edge.
    pub defects: Vec<CoboundaryDefect>,
    /// The global verdict: meet of all section verdicts.
    pub global_verdict: OmegaVerdict,
    /// Is the presheaf globally consistent? (||δσ||₁ == 0)
    pub is_consistent: bool,
}

impl AuditResult {
    /// Human-readable summary.
    pub fn summary(&self) -> String {
        if self.is_consistent {
            format!(
                "✅ Self-audit CONSISTENT: ||δσ||₁ = 0, {} sections, global = {}",
                self.n_sections, self.global_verdict
            )
        } else {
            format!(
                "⚠️  Self-audit TORN: ||δσ||₁ = {}, {} tears across {} sections, global = {}",
                self.coboundary_norm, self.n_tears, self.n_sections, self.global_verdict
            )
        }
    }
}

impl fmt::Display for AuditResult {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.summary())
    }
}

// ============================================================================
// SelfAuditPresheaf: F: AscentPoset^op → Ω
// ============================================================================

/// The Self-Audit Presheaf: a contravariant functor from the Ascent Poset
/// to the Heyting algebra Ω (OmegaVerdict).
///
/// For each meta-level n, F(n) is a `MetaSection`.
/// For each covering relation n → n+1 in the poset, the restriction map
/// F(n → n+1) : F(n+1) → F(n) is the `meet` of the higher verdict with
/// the lower verdict's expected coherence level.
#[derive(Clone, Debug)]
pub struct SelfAuditPresheaf {
    /// Sections indexed by meta-level (sorted by BTreeMap).
    pub sections: BTreeMap<u8, MetaSection>,
}

impl SelfAuditPresheaf {
    /// Create an empty presheaf.
    pub fn new() -> Self {
        Self {
            sections: BTreeMap::new(),
        }
    }

    /// Lift an `EpistemicTrace` into the presheaf.
    ///
    /// Each tier verdict in the trace is mapped to the corresponding meta-level.
    /// Tiers outside [META_MIN, META_MAX] are clamped.
    /// Missing levels receive `OmegaVerdict::Goo` (ambiguous / unobserved).
    pub fn from_epistemic_trace(trace: &EpistemicTrace) -> Self {
        let mut sections = BTreeMap::new();

        // First, populate from the trace
        for (&tier, &verdict) in &trace.tier_verdicts {
            if (META_MIN..=META_MAX).contains(&tier) {
                sections.insert(tier, MetaSection::new(tier, verdict));
            }
        }

        // Fill missing levels with Goo (unobserved)
        for level in META_MIN..=META_MAX {
            sections
                .entry(level)
                .or_insert_with(|| MetaSection::new(level, OmegaVerdict::Goo));
        }

        Self { sections }
    }

    /// Set the section at a specific meta-level.
    pub fn set_section(&mut self, level: u8, verdict: OmegaVerdict) {
        self.sections
            .insert(level, MetaSection::new(level, verdict));
    }

    /// Get the section at a specific meta-level.
    pub fn get_section(&self, level: u8) -> Option<&MetaSection> {
        self.sections.get(&level)
    }

    /// Restriction map: restrict the section at `higher` to the level `lower`.
    ///
    /// In the presheaf, for a covering relation lower → higher:
    ///   F(lower → higher) : F(higher) → F(lower)
    ///
    /// The restriction is the `meet` (greatest lower bound) because moving
    /// down the tower can only lose or preserve information, never gain it.
    /// This mirrors the forgetful functors: `forget(ChainComplex) = AffineResource`,
    /// `forget(HomSpace) = betti_1`, etc.
    pub fn restrict(&self, higher: u8, lower: u8) -> Option<OmegaVerdict> {
        if higher <= lower {
            return None; // Wrong direction
        }
        let higher_section = self.sections.get(&higher)?;
        let lower_section = self.sections.get(&lower)?;

        // The restriction is the meet: the higher verdict can't exceed
        // what the lower level supports.
        Some(higher_section.verdict.meet(&lower_section.verdict))
    }

    /// Compute the coboundary δσ at each covering edge.
    ///
    /// For each covering relation (n, n+1):
    ///   δσ(n, n+1) = |rank(restrict(F(n+1), n)) - rank(F(n))|
    ///
    /// If restrict(F(n+1)) == F(n), the section is compatible and the defect is 0.
    pub fn compute_coboundary(&self) -> Vec<CoboundaryDefect> {
        let mut defects = Vec::new();

        for (lower, higher) in covering_edges() {
            let lower_section = match self.sections.get(&lower) {
                Some(s) => s,
                None => continue,
            };
            let higher_section = match self.sections.get(&higher) {
                Some(s) => s,
                None => continue,
            };

            // The restricted verdict: what the higher level "looks like" when
            // projected down to the lower level.
            let restricted = higher_section.verdict.meet(&lower_section.verdict);

            // The defect is the absolute rank difference between
            // the actual lower verdict and what the higher level restricts to.
            let rank_actual = lower_section.verdict_rank() as i32;
            let rank_restricted = MetaSection::new(lower, restricted).verdict_rank() as i32;
            let defect = (rank_actual - rank_restricted).unsigned_abs();

            defects.push(CoboundaryDefect {
                lower,
                higher,
                lower_verdict: lower_section.verdict,
                higher_verdict: higher_section.verdict,
                restricted_verdict: restricted,
                defect,
            });
        }

        defects
    }

    /// Full self-audit: compute the presheaf's coboundary norm and coherence.
    pub fn audit(&self) -> AuditResult {
        let defects = self.compute_coboundary();
        let coboundary_norm: u32 = defects.iter().map(|d| d.defect).sum();
        let n_tears = defects.iter().filter(|d| d.defect > 0).count();
        let n_sections = self.sections.len();

        // Global verdict: meet of ALL section verdicts
        let global_verdict = self
            .sections
            .values()
            .map(|s| s.verdict)
            .fold(OmegaVerdict::Diamond, |acc, v| acc.meet(&v));

        AuditResult {
            coboundary_norm,
            n_sections,
            n_tears,
            defects,
            global_verdict,
            is_consistent: coboundary_norm == 0,
        }
    }

    /// Is the presheaf globally consistent?
    /// Equivalent to ||δσ||₁ == 0.
    pub fn is_globally_consistent(&self) -> bool {
        self.audit().is_consistent
    }
}

impl Default for SelfAuditPresheaf {
    fn default() -> Self {
        Self::new()
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Helper: build an EpistemicTrace with the given tier→verdict pairs.
    fn trace_from(pairs: &[(u8, OmegaVerdict)]) -> EpistemicTrace {
        let mut trace = EpistemicTrace::new();
        for &(tier, verdict) in pairs {
            trace.add_verdict(tier, verdict);
        }
        trace
    }

    #[test]
    fn test_consistent_trace_all_diamond() {
        // All levels Diamond → coboundary norm = 0
        let pairs: Vec<(u8, OmegaVerdict)> = (META_MIN..=META_MAX)
            .map(|n| (n, OmegaVerdict::Diamond))
            .collect();
        let trace = trace_from(&pairs);
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);
        let result = presheaf.audit();

        assert_eq!(result.coboundary_norm, 0);
        assert!(result.is_consistent);
        assert_eq!(result.n_tears, 0);
        assert_eq!(result.global_verdict, OmegaVerdict::Diamond);
    }

    #[test]
    fn test_consistent_trace_all_coal() {
        // All levels Coal → still consistent (all agree)
        let pairs: Vec<(u8, OmegaVerdict)> = (META_MIN..=META_MAX)
            .map(|n| (n, OmegaVerdict::Coal))
            .collect();
        let trace = trace_from(&pairs);
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);
        let result = presheaf.audit();

        assert_eq!(result.coboundary_norm, 0);
        assert!(result.is_consistent);
        assert_eq!(result.global_verdict, OmegaVerdict::Coal);
    }

    #[test]
    fn test_single_tear_detected() {
        // All Diamond except one Coal → at least one tear
        let mut pairs: Vec<(u8, OmegaVerdict)> = (META_MIN..=META_MAX)
            .map(|n| (n, OmegaVerdict::Diamond))
            .collect();
        // Insert a Coal at Meta-15
        pairs.iter_mut().find(|(n, _)| *n == 15).unwrap().1 = OmegaVerdict::Coal;

        let trace = trace_from(&pairs);
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);
        let result = presheaf.audit();

        assert!(
            result.coboundary_norm > 0,
            "Should detect non-zero coboundary norm"
        );
        assert!(result.n_tears > 0, "Should have at least one tear");
        assert!(!result.is_consistent);
        // Global verdict should be Coal (meet of all)
        assert_eq!(result.global_verdict, OmegaVerdict::Coal);
    }

    #[test]
    fn test_multi_tear() {
        // Alternating Diamond/Coal → many tears
        let pairs: Vec<(u8, OmegaVerdict)> = (META_MIN..=META_MAX)
            .map(|n| {
                if n % 2 == 0 {
                    (n, OmegaVerdict::Diamond)
                } else {
                    (n, OmegaVerdict::Coal)
                }
            })
            .collect();

        let trace = trace_from(&pairs);
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);
        let result = presheaf.audit();

        assert!(result.coboundary_norm > 0);
        assert!(
            result.n_tears > 1,
            "Alternating should produce multiple tears"
        );
    }

    #[test]
    fn test_restriction_semantics() {
        // Higher = Diamond, Lower = Diamond → restriction = Diamond
        let mut presheaf = SelfAuditPresheaf::new();
        presheaf.set_section(14, OmegaVerdict::Diamond);
        presheaf.set_section(15, OmegaVerdict::Diamond);

        let restricted = presheaf.restrict(15, 14);
        assert_eq!(restricted, Some(OmegaVerdict::Diamond));
    }

    #[test]
    fn test_restriction_meet_semantics() {
        // Higher = Diamond, Lower = Coal → restriction = meet(Diamond, Coal) = Coal
        let mut presheaf = SelfAuditPresheaf::new();
        presheaf.set_section(14, OmegaVerdict::Coal);
        presheaf.set_section(15, OmegaVerdict::Diamond);

        let restricted = presheaf.restrict(15, 14);
        assert_eq!(restricted, Some(OmegaVerdict::Coal));
    }

    #[test]
    fn test_restriction_wrong_direction() {
        let mut presheaf = SelfAuditPresheaf::new();
        presheaf.set_section(14, OmegaVerdict::Diamond);
        presheaf.set_section(15, OmegaVerdict::Diamond);

        // lower → higher is invalid for restriction
        assert_eq!(presheaf.restrict(14, 15), None);
        // same level is invalid
        assert_eq!(presheaf.restrict(14, 14), None);
    }

    #[test]
    fn test_empty_trace_goo_fill() {
        // Empty trace → all levels filled with Goo → consistent
        let trace = EpistemicTrace::new();
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);

        assert_eq!(presheaf.sections.len(), (META_MAX - META_MIN + 1) as usize);
        for section in presheaf.sections.values() {
            assert_eq!(section.verdict, OmegaVerdict::Goo);
        }

        let result = presheaf.audit();
        assert!(result.is_consistent, "All-Goo should be consistent");
        assert_eq!(result.global_verdict, OmegaVerdict::Goo);
    }

    #[test]
    fn test_partial_trace_fills_gaps() {
        // Only Meta-11 and Meta-20 set; rest should be Goo
        let trace = trace_from(&[(11, OmegaVerdict::Diamond), (20, OmegaVerdict::Diamond)]);
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);

        assert_eq!(
            presheaf.get_section(11).unwrap().verdict,
            OmegaVerdict::Diamond
        );
        assert_eq!(presheaf.get_section(15).unwrap().verdict, OmegaVerdict::Goo);
        assert_eq!(
            presheaf.get_section(20).unwrap().verdict,
            OmegaVerdict::Diamond
        );
    }

    #[test]
    fn test_audit_result_display() {
        let pairs: Vec<(u8, OmegaVerdict)> = (META_MIN..=META_MAX)
            .map(|n| (n, OmegaVerdict::Diamond))
            .collect();
        let trace = trace_from(&pairs);
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);
        let result = presheaf.audit();

        let summary = format!("{}", result);
        assert!(summary.contains("CONSISTENT"));
        assert!(summary.contains("||δσ||₁ = 0"));
    }

    #[test]
    fn test_coboundary_defect_details() {
        // Diamond everywhere except Meta-13 = Void
        let mut pairs: Vec<(u8, OmegaVerdict)> = (META_MIN..=META_MAX)
            .map(|n| (n, OmegaVerdict::Diamond))
            .collect();
        pairs.iter_mut().find(|(n, _)| *n == 13).unwrap().1 = OmegaVerdict::Void;

        let trace = trace_from(&pairs);
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);
        let defects = presheaf.compute_coboundary();

        // Edge 12→13: Diamond → Void should have large defect
        let edge_12_13 = defects.iter().find(|d| d.lower == 12 && d.higher == 13);
        assert!(edge_12_13.is_some());
        let defect = edge_12_13.unwrap();
        assert!(
            defect.defect > 0,
            "Diamond→Void boundary should have nonzero defect"
        );
        assert_eq!(defect.lower_verdict, OmegaVerdict::Diamond);
        assert_eq!(defect.higher_verdict, OmegaVerdict::Void);
    }

    #[test]
    fn test_monotone_verdicts_consistent() {
        // Monotone increasing: Void, Coal, Goo, ..., Diamond
        // This should be consistent because restriction(higher) = meet(higher, lower) = lower
        // and that equals the actual lower verdict.
        let levels: Vec<OmegaVerdict> = vec![
            OmegaVerdict::Void,             // 11
            OmegaVerdict::Coal,             // 12
            OmegaVerdict::Goo,              // 13
            OmegaVerdict::SovereignParadox, // 14
            OmegaVerdict::SovereignMirror,  // 15
            OmegaVerdict::Diamond,          // 16
        ];
        let mut pairs = Vec::new();
        for (i, &v) in levels.iter().enumerate() {
            pairs.push((META_MIN + i as u8, v));
        }
        // Fill rest with Diamond
        for n in (META_MIN + levels.len() as u8)..=META_MAX {
            pairs.push((n, OmegaVerdict::Diamond));
        }

        let trace = trace_from(&pairs);
        let presheaf = SelfAuditPresheaf::from_epistemic_trace(&trace);
        let result = presheaf.audit();

        // Monotone increasing IS consistent: restriction(higher) = meet(higher, lower) = lower = actual
        assert!(
            result.is_consistent,
            "Monotone increasing verdicts should be consistent: norm = {}",
            result.coboundary_norm
        );
    }

    #[test]
    fn test_betti_hash_attachment() {
        let section = MetaSection::new(12, OmegaVerdict::Diamond).with_betti_hash(0xDEAD_BEEF);
        assert_eq!(section.betti_hash, Some(0xDEAD_BEEF));
        assert_eq!(section.level, 12);
    }

    #[test]
    fn test_covering_edges() {
        let edges = covering_edges();
        assert_eq!(edges.len(), (META_MAX - META_MIN) as usize);
        assert_eq!(edges[0], (META_MIN, META_MIN + 1));
        assert_eq!(*edges.last().unwrap(), (META_MAX - 1, META_MAX));
    }
}


//! # Simplicial Complex Types — Ontology Layer
//!
//! This module consolidates simplicial complex representations used across the
//! Ascent Tower. Each variant represents a different vertex labeling scheme.
//!
//! ## Variant Summary
//!
//! | Type | Vertex Type | Cell Names | Use Case |
//! |------|-------------|------------|----------|
//! | `SimplicialComplex` | `usize` | faces | Algebraic topology, Betti numbers |
//! | `NamedSimplicialComplex` | `String` | triangles | Type-safe chain complexes |
//!
//! ## Source Lambdas
//!
//! - `SimplicialComplex`: Originally in `l023_3/algtopo.rs`
//! - `NamedSimplicialComplex`: Originally `SimplicialComplex` in `l028/chain_complex_typed.rs`

use std::collections::HashSet;

// ============================================================================
// 1. SimplicialComplex — Numeric Vertices (Algebraic Topology)
// ============================================================================

/// Simplicial complex with numeric vertex labels.
///
/// Standard representation for algebraic topology computations:
/// Betti numbers, Euler characteristic, homology groups.
///
/// Originally in `l023_3/algtopo.rs`.
#[derive(Debug, Clone)]
pub struct SimplicialComplex {
    /// 0-simplices (vertices) as numeric indices.
    pub vertices: Vec<usize>,
    /// 1-simplices (edges) as pairs of vertex indices.
    pub edges: Vec<(usize, usize)>,
    /// 2-simplices (faces/triangles) as triples of vertex indices.
    pub faces: Vec<(usize, usize, usize)>,
}

impl SimplicialComplex {
    /// Euler characteristic: V - E + F.
    pub fn euler_char(&self) -> i64 {
        self.vertices.len() as i64 - self.edges.len() as i64 + self.faces.len() as i64
    }

    /// Betti number beta_0 = number of connected components.
    pub fn beta0(&self) -> usize {
        if self.vertices.is_empty() {
            return 0;
        }
        // Union-find
        let n = *self.vertices.iter().max().unwrap() + 1;
        let mut parent: Vec<usize> = (0..n).collect();
        fn find(p: &mut [usize], x: usize) -> usize {
            if p[x] != x {
                p[x] = find(p, p[x]);
            }
            p[x]
        }
        for &(u, v) in &self.edges {
            let pu = find(&mut parent, u);
            let pv = find(&mut parent, v);
            if pu != pv {
                parent[pu] = pv;
            }
        }
        let mut roots: HashSet<usize> = HashSet::new();
        for &v in &self.vertices {
            roots.insert(find(&mut parent, v));
        }
        roots.len()
    }

    /// beta_1 = E - V + beta_0 (from Euler: chi = beta_0 - beta_1 + beta_2 for surfaces).
    pub fn beta1_estimate(&self) -> i64 {
        self.edges.len() as i64 - self.vertices.len() as i64 + self.beta0() as i64
    }
}

// ============================================================================
// 2. NamedSimplicialComplex — String Vertices (Type-Safe Chain Complexes)
// ============================================================================

/// Simplicial complex with named (String) vertex labels.
///
/// Used for type-safe chain complex construction where vertices
/// have semantic meaning (e.g., "A", "B", "C" for a triangle).
///
/// Originally `SimplicialComplex` in `l028/chain_complex_typed.rs`.
#[derive(Debug, Clone)]
pub struct NamedSimplicialComplex {
    /// 0-simplices (vertices) as named strings.
    pub vertices: Vec<String>,
    /// 1-simplices (edges) as pairs of vertex indices (v0 < v1).
    pub edges: Vec<(usize, usize)>,
    /// 2-simplices (triangles) as triples of vertex indices (v0 < v1 < v2).
    pub triangles: Vec<(usize, usize, usize)>,
}

impl NamedSimplicialComplex {
    /// Find the index of an edge (v0, v1) with v0 < v1.
    pub fn find_edge(&self, v0: usize, v1: usize) -> Option<usize> {
        let (a, b) = if v0 < v1 { (v0, v1) } else { (v1, v0) };
        self.edges.iter().position(|&(x, y)| x == a && y == b)
    }

    /// Euler characteristic: V - E + T.
    pub fn euler_char(&self) -> i64 {
        self.vertices.len() as i64 - self.edges.len() as i64 + self.triangles.len() as i64
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_simplicial_complex_euler() {
        // Filled triangle: V=3, E=3, F=1 -> chi=1
        let c = SimplicialComplex {
            vertices: vec![0, 1, 2],
            edges: vec![(0, 1), (1, 2), (0, 2)],
            faces: vec![(0, 1, 2)],
        };
        assert_eq!(c.euler_char(), 1);
    }

    #[test]
    fn test_simplicial_complex_beta0() {
        // Two disconnected vertices
        let c = SimplicialComplex {
            vertices: vec![0, 1],
            edges: vec![],
            faces: vec![],
        };
        assert_eq!(c.beta0(), 2);
    }

    #[test]
    fn test_named_simplicial_complex() {
        let c = NamedSimplicialComplex {
            vertices: vec!["A".to_string(), "B".to_string(), "C".to_string()],
            edges: vec![(0, 1), (1, 2), (0, 2)],
            triangles: vec![(0, 1, 2)],
        };
        assert_eq!(c.euler_char(), 1);
        assert_eq!(c.find_edge(0, 1), Some(0));
        assert_eq!(c.find_edge(1, 0), Some(0)); // Order-independent
    }
}


// --- yaml
// title: sovereign_rules
// file_name: sovereign_rules.rs
// file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/kernel/sovereign_rules.rs
// status: Goo
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

//! # Sovereign Rules — Compile-Time Governance Infrastructure
//!
//! This module provides the types backing the `#[sovereign_rule]` proc_macro.
//! Rules are registered at compile time and discoverable at link time via
//! the `.sovereign_rules` section.
//!
//! Replaces Python governance layer:
//!   - `domain/rules/meta9_rules.py`
//!   - `domain/rules/meta10_axioms.py`
//!   - `domain/rules/governance_checker.py`
//!
//! ## Usage
//!
//! ```rust,ignore
//! use omega_macros::sovereign_rule;
//!
//! #[sovereign_rule(id = 901, tier = 17, enforcement = "OMEGA_DECREE")]
//! pub fn constitution_check(ctx: &RulesContext) -> Result<Verdict, SovereignViolation> {
//!     // Compile-time verified, exhaustive pattern matching
//! }
//! ```

/// Compile-time rule metadata generated by `#[sovereign_rule]`.
///
/// Each `RuleMeta` is placed in the `.sovereign_rules` linker section,
/// enabling zero-cost discovery of all registered rules at startup.
#[derive(Debug, Clone, Copy)]
pub struct RuleMeta {
    /// Unique rule identifier (e.g., 901 for Λ_constitution).
    pub id: u32,
    /// Governance tier (e.g., 17 for System-of-Systems).
    pub tier: u32,
    /// Enforcement level as a static string (e.g., "OMEGA_DECREE").
    pub enforcement: &'static str,
    /// Name of the function implementing the rule check.
    pub fn_name: &'static str,
}

/// Enforcement levels — mirrors the rules_registry.md vocabulary.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Enforcement {
    /// Self-evident axiom — cannot be violated by construction.
    SelfEvident,
    /// Hard-coded enforcement — compiled into the binary.
    HardCoded,
    /// Omega Decree — sovereign-level enforcement.
    OmegaDecree,
    /// Thermodynamic error — violation creates entropy.
    ThermodynamicError,
    /// Code review gate — advisory enforcement.
    CodeReview,
    /// Morphism check — categorical integrity.
    MorphismCheck,
}

/// Result of a sovereign rule check.
#[derive(Debug, Clone)]
pub enum Verdict {
    /// Rule satisfied — computation may proceed.
    Pass,
    /// Rule conditionally satisfied with advisory notes.
    PassWithNotes(Vec<String>),
    /// Rule violated — computation must halt.
    Violation(SovereignViolation),
}

/// A sovereign rule violation.
#[derive(Debug, Clone)]
pub struct SovereignViolation {
    /// The rule that was violated.
    pub rule_id: u32,
    /// Human-readable description of the violation.
    pub description: String,
    /// The enforcement level of the violated rule.
    pub enforcement: &'static str,
    /// The tier of the violated rule.
    pub tier: u32,
}

impl std::fmt::Display for SovereignViolation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "SOVEREIGN VIOLATION [Rule {:03} | Tier {} | {}]: {}",
            self.rule_id, self.tier, self.enforcement, self.description
        )
    }
}

impl std::error::Error for SovereignViolation {}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_rule_meta_creation() {
        let meta = RuleMeta {
            id: 901,
            tier: 17,
            enforcement: "OMEGA_DECREE",
            fn_name: "constitution_check",
        };
        assert_eq!(meta.id, 901);
        assert_eq!(meta.tier, 17);
        assert_eq!(meta.enforcement, "OMEGA_DECREE");
        assert_eq!(meta.fn_name, "constitution_check");
    }

    #[test]
    fn test_sovereign_violation_display() {
        let v = SovereignViolation {
            rule_id: 901,
            description: "Constitution drift detected".into(),
            enforcement: "OMEGA_DECREE",
            tier: 17,
        };
        let s = format!("{}", v);
        assert!(s.contains("Rule 901"));
        assert!(s.contains("Tier 17"));
        assert!(s.contains("OMEGA_DECREE"));
        assert!(s.contains("Constitution drift detected"));
    }

    #[test]
    fn test_verdict_variants() {
        let pass = Verdict::Pass;
        assert!(matches!(pass, Verdict::Pass));

        let notes = Verdict::PassWithNotes(vec!["advisory note".into()]);
        assert!(matches!(notes, Verdict::PassWithNotes(_)));

        let v = Verdict::Violation(SovereignViolation {
            rule_id: 1,
            description: "test".into(),
            enforcement: "HardCoded",
            tier: 0,
        });
        assert!(matches!(v, Verdict::Violation(_)));
    }
}


// --- yaml
// title: tier_presheaf
// file_name: tier_presheaf.rs
// file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l079/tier_presheaf.rs
// status: Diamond (Sovereign)
// invariance_level: Tier 15
// rule_001: present
// content_hash: PENDING
// lambda: L079
// tower_address: ascent/lambdas/l079/tier_presheaf.rs
// ---

//! # Tier Presheaf — Poset Presheaf over the Ascent Tower
//!
//! Implements the formal presheaf structure from Single Obstruction Theory
//! (Carroll, 2026; DOI: 10.5281/zenodo.18896777) applied to the Omega Engine.
//!
//! ## Architecture
//!
//! The engine's execution tiers form a finite poset P = {0, 1, ..., 15}.
//! A Banach presheaf F assigns:
//!   - **Stalks** F(i): the space of assertions/claims at tier i
//!   - **Restriction maps** ρ_{j,i}: F(j) → F(i) for i ≤ j
//!
//! The coboundary operator δ measures gluing failure:
//!   δ_{i,j}(σ) = σ(i) - ρ_{j,i}(σ(j))
//!
//! The ℓ¹ coboundary norm ||δσ||₁ = Σ ||δ_e(σ)|| provides the unique
//! faithful diagnostic (Theorem 4.2, ℓ¹ Rigidity).
//!
//! If ||δσ||₁ = 0 → global section exists → Diamond.
//! If ||δσ||₁ > 0 → H¹ tear → Coal/Goo.

use serde::{Deserialize, Serialize};
use std::collections::HashMap;

// ============================================================================
// STEP 1: THE BASE POSET — Tier Ordering
// ============================================================================

/// A node in the tier poset. Each tier has a unique ID and covering relations.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct TierId(pub u8);

/// Covering relation in the poset: tier_lo < tier_hi (direct dependency).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct CoveringEdge {
    pub lo: TierId,
    pub hi: TierId,
}

/// The base poset of the Ascent Tower.
///
/// P = {0, 1, ..., max_tier} with covering edges defining the Hasse diagram.
/// The partial order is: tier i ≤ tier j if there is a path from i to j
/// through covering edges.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TierPoset {
    pub max_tier: u8,
    pub covering_edges: Vec<CoveringEdge>,
}

impl TierPoset {
    /// Build the standard linear tower poset: 0 < 1 < 2 < ... < max_tier.
    pub fn linear_tower(max_tier: u8) -> Self {
        let covering_edges = (0..max_tier)
            .map(|i| CoveringEdge {
                lo: TierId(i),
                hi: TierId(i + 1),
            })
            .collect();
        Self {
            max_tier,
            covering_edges,
        }
    }

    /// Add a non-linear covering relation (cross-tier dependency).
    pub fn add_edge(&mut self, lo: u8, hi: u8) {
        assert!(lo < hi, "Covering edge must go from lower to higher tier");
        let edge = CoveringEdge {
            lo: TierId(lo),
            hi: TierId(hi),
        };
        if !self.covering_edges.contains(&edge) {
            self.covering_edges.push(edge);
        }
    }

    /// Number of nodes in the poset.
    pub fn n_nodes(&self) -> usize {
        (self.max_tier as usize) + 1
    }

    /// Number of covering edges.
    pub fn n_edges(&self) -> usize {
        self.covering_edges.len()
    }

    /// Check if i ≤ j in the poset (transitive closure via BFS).
    pub fn leq(&self, i: TierId, j: TierId) -> bool {
        if i.0 > self.max_tier || j.0 > self.max_tier {
            return false;
        }
        if i == j {
            return true;
        }
        // BFS from i upward through covering edges
        let mut visited = vec![false; self.n_nodes()];
        let mut queue = std::collections::VecDeque::new();
        queue.push_back(i);
        visited[i.0 as usize] = true;
        while let Some(current) = queue.pop_front() {
            for edge in &self.covering_edges {
                if edge.lo == current && !visited[edge.hi.0 as usize] {
                    if edge.hi == j {
                        return true;
                    }
                    visited[edge.hi.0 as usize] = true;
                    queue.push_back(edge.hi);
                }
            }
        }
        false
    }
}

// ============================================================================
// STEP 2: STALKS AND RESTRICTION MAPS
// ============================================================================

/// A stalk value: the claim/assertion at a particular tier.
///
/// In the full Banach space, this would be a vector in F(i).
/// For the discrete engine, we represent it as a named vector of f64 values,
/// each dimension corresponding to a measurable property of the output.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct StalkValue {
    /// Which tier this stalk belongs to.
    pub tier: TierId,
    /// Named dimensions of the claim vector.
    /// e.g., {"correctness": 0.95, "completeness": 0.8, "coherence": 0.9}
    pub dimensions: HashMap<String, f64>,
}

impl StalkValue {
    /// Create a new stalk value at a tier.
    pub fn new(tier: u8, dimensions: HashMap<String, f64>) -> Self {
        Self {
            tier: TierId(tier),
            dimensions,
        }
    }

    /// ℓ¹ norm of the stalk value: Σ |v_i|
    pub fn l1_norm(&self) -> f64 {
        self.dimensions.values().map(|v| v.abs()).sum()
    }

    /// Compute the difference between two stalk values (same dimensions).
    /// Returns the defect vector: self - other.
    pub fn defect(&self, other: &StalkValue) -> HashMap<String, f64> {
        let mut result = HashMap::new();
        for (key, &val) in &self.dimensions {
            let other_val = other.dimensions.get(key).copied().unwrap_or(0.0);
            let diff = val - other_val;
            if diff.abs() > 1e-12 {
                result.insert(key.clone(), diff);
            }
        }
        // Dimensions present in other but not in self
        for (key, &val) in &other.dimensions {
            if !self.dimensions.contains_key(key) && val.abs() > 1e-12 {
                result.insert(key.clone(), -val);
            }
        }
        result
    }
}

/// A restriction map ρ_{j,i}: F(j) → F(i).
///
/// Projects high-tier claims down to the domain of a lower tier.
/// Must be contractive: ||ρ(v)|| ≤ ||v||.
///
/// In the engine, this is implemented as a dimension filter:
/// higher tiers may have MORE dimensions, and the restriction map
/// projects down to the dimensions relevant at the lower tier.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RestrictionMap {
    pub edge: CoveringEdge,
    /// Which dimensions of F(hi) project into F(lo).
    /// Missing dimensions are dropped (projection).
    /// Dimensions can also be scaled (contraction).
    pub projections: HashMap<String, f64>, // dimension_name → scale_factor (≤ 1.0)
}

impl RestrictionMap {
    /// Apply the restriction map: ρ_{j,i}(stalk_j) → stalk_i.
    pub fn restrict(&self, stalk_hi: &StalkValue) -> StalkValue {
        let mut restricted = HashMap::new();
        for (dim, &scale) in &self.projections {
            if let Some(&val) = stalk_hi.dimensions.get(dim) {
                restricted.insert(dim.clone(), val * scale);
            }
        }
        StalkValue {
            tier: TierId(self.edge.lo.0),
            dimensions: restricted,
        }
    }

    /// Identity restriction (keeps all shared dimensions, scale = 1.0).
    pub fn identity(edge: CoveringEdge, dimensions: &[&str]) -> Self {
        let projections = dimensions.iter().map(|&d| (d.to_string(), 1.0)).collect();
        Self { edge, projections }
    }
}

// ============================================================================
// STEP 3: THE COBOUNDARY OPERATOR
// ============================================================================

/// A single coboundary defect: δ_{e}(σ) = σ(lo) - ρ_{hi,lo}(σ(hi))
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoboundaryDefect {
    pub edge: CoveringEdge,
    /// The defect vector: σ(lo) - ρ(σ(hi))
    pub defect: HashMap<String, f64>,
    /// ℓ¹ norm of the defect: ||δ_e(σ)||₁
    pub l1_norm: f64,
}

/// A global section attempt: assignment of a stalk value to each tier.
#[derive(Debug, Clone)]
pub struct SectionAttempt {
    pub stalks: HashMap<TierId, StalkValue>,
}

/// Result of the coboundary computation over the entire poset.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PresheafAudit {
    /// Individual edge defects.
    pub defects: Vec<CoboundaryDefect>,
    /// Total ℓ¹ curvature energy: ||δσ||₁ = Σ_e ||δ_e(σ)||₁
    pub total_curvature: f64,
    /// Number of edges with non-zero defect.
    pub n_tears: usize,
    /// Whether a global section exists (total_curvature ≈ 0).
    pub is_global_section: bool,
    /// Verdict based on curvature.
    pub verdict: PresheafVerdict,
}

/// Verdict from presheaf analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum PresheafVerdict {
    /// ||δσ||₁ = 0 → global section → Diamond candidate.
    Diamond,
    /// ||δσ||₁ small → minor inconsistencies → Gold (repairable).
    Gold { curvature: f64 },
    /// ||δσ||₁ moderate → significant tears → Silver (needs work).
    Silver { curvature: f64, n_tears: usize },
    /// ||δσ||₁ large → irreconcilable → Coal.
    Coal { curvature: f64, n_tears: usize },
}

/// The Tier Presheaf: the complete computational structure.
///
/// Combines the base poset, restriction maps, and coboundary operator
/// into a single auditable object.
pub struct TierPresheaf {
    pub poset: TierPoset,
    pub restriction_maps: Vec<RestrictionMap>,
}

impl TierPresheaf {
    /// Create a new presheaf over the standard linear tower.
    pub fn new(max_tier: u8) -> Self {
        let poset = TierPoset::linear_tower(max_tier);
        Self {
            poset,
            restriction_maps: Vec::new(),
        }
    }

    /// Register a restriction map for a covering edge.
    pub fn add_restriction(&mut self, rmap: RestrictionMap) {
        // Verify the edge exists in the poset
        assert!(
            self.poset.covering_edges.contains(&rmap.edge),
            "Restriction map edge {:?} not in poset",
            rmap.edge
        );
        // Verify contractivity: all scales ≤ 1.0
        for (_dim, &scale) in &rmap.projections {
            assert!(
                scale.abs() <= 1.0 + 1e-10,
                "Restriction map must be contractive (scale ≤ 1.0)"
            );
        }
        self.restriction_maps.push(rmap);
    }

    /// Compute the coboundary: δ_{e}(σ) = σ(lo) - ρ_{hi,lo}(σ(hi))
    ///
    /// This is the core of Step 3: the self-audit coboundary engine.
    /// Executes on every evaluation.
    pub fn compute_coboundary(&self, section: &SectionAttempt) -> PresheafAudit {
        let mut defects = Vec::new();
        let mut total_curvature = 0.0;

        for rmap in &self.restriction_maps {
            let lo_tier = rmap.edge.lo;
            let hi_tier = rmap.edge.hi;

            // Get σ(lo) — the claim at the lower tier
            let stalk_lo = match section.stalks.get(&lo_tier) {
                Some(s) => s,
                None => continue, // No claim at this tier — skip
            };

            // Get σ(hi) — the claim at the higher tier
            let stalk_hi = match section.stalks.get(&hi_tier) {
                Some(s) => s,
                None => continue, // No claim at this tier — skip
            };

            // Compute ρ_{hi,lo}(σ(hi)) — restriction of high claim to low domain
            let restricted = rmap.restrict(stalk_hi);

            // Compute δ = σ(lo) - ρ(σ(hi))
            let defect_vec = stalk_lo.defect(&restricted);
            let l1: f64 = defect_vec.values().map(|v| v.abs()).sum();

            total_curvature += l1;

            defects.push(CoboundaryDefect {
                edge: rmap.edge,
                defect: defect_vec,
                l1_norm: l1,
            });
        }

        let n_tears = defects.iter().filter(|d| d.l1_norm > 1e-10).count();
        let is_global_section = total_curvature < 1e-10;

        // Determine verdict based on curvature thresholds
        let verdict = if is_global_section {
            PresheafVerdict::Diamond
        } else if total_curvature < 0.1 {
            PresheafVerdict::Gold {
                curvature: total_curvature,
            }
        } else if total_curvature < 1.0 {
            PresheafVerdict::Silver {
                curvature: total_curvature,
                n_tears,
            }
        } else {
            PresheafVerdict::Coal {
                curvature: total_curvature,
                n_tears,
            }
        };

        PresheafAudit {
            defects,
            total_curvature,
            n_tears,
            is_global_section,
            verdict,
        }
    }

    /// Render the presheaf audit as a markdown report section.
    pub fn render_markdown(audit: &PresheafAudit) -> String {
        let mut md = String::new();
        md.push_str("### Presheaf Coboundary Audit\n\n");
        md.push_str(&format!(
            "**Total l1 Curvature:** {:.6}\n",
            audit.total_curvature
        ));
        md.push_str(&format!("**H1 Tears:** {}\n", audit.n_tears));
        md.push_str(&format!(
            "**Global Section:** {}\n",
            if audit.is_global_section {
                "EXISTS"
            } else {
                "OBSTRUCTED"
            }
        ));

        let verdict_str = match &audit.verdict {
            PresheafVerdict::Diamond => "DIAMOND - zero curvature".to_string(),
            PresheafVerdict::Gold { curvature } => {
                format!("GOLD - curvature {:.4} (repairable)", curvature)
            }
            PresheafVerdict::Silver { curvature, n_tears } => {
                format!("SILVER - curvature {:.4}, {} tears", curvature, n_tears)
            }
            PresheafVerdict::Coal { curvature, n_tears } => {
                format!(
                    "COAL - curvature {:.4}, {} tears (irreconcilable)",
                    curvature, n_tears
                )
            }
        };
        md.push_str(&format!("**Verdict:** {}\n\n", verdict_str));

        if !audit.defects.is_empty() {
            md.push_str("| Edge | ||d||_1 | Dimensions |\n");
            md.push_str("|------|--------|------------|\n");
            for d in &audit.defects {
                if d.l1_norm > 1e-10 {
                    let dims: Vec<String> = d
                        .defect
                        .iter()
                        .map(|(k, v)| format!("{}={:.3}", k, v))
                        .collect();
                    md.push_str(&format!(
                        "| T{} -> T{} | {:.4} | {} |\n",
                        d.edge.lo.0,
                        d.edge.hi.0,
                        d.l1_norm,
                        dims.join(", ")
                    ));
                }
            }
        }

        md
    }
}

// ============================================================================
// STEP 5: BOOTSTRAP FIXED-POINT TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_linear_poset_construction() {
        let poset = TierPoset::linear_tower(15);
        assert_eq!(poset.n_nodes(), 16); // tiers 0..=15
        assert_eq!(poset.n_edges(), 15); // 15 covering edges
        assert!(poset.leq(TierId(0), TierId(15)));
        assert!(poset.leq(TierId(3), TierId(7)));
        assert!(!poset.leq(TierId(7), TierId(3)));
        assert!(poset.leq(TierId(5), TierId(5)));
    }

    #[test]
    fn test_global_section_exists_diamond() {
        // Two tiers, identical claims, identity restriction → δ = 0 → Diamond
        let mut presheaf = TierPresheaf::new(1);
        let edge = presheaf.poset.covering_edges[0];
        presheaf.add_restriction(RestrictionMap::identity(edge, &["correctness"]));

        let mut stalks = HashMap::new();
        let mut dims = HashMap::new();
        dims.insert("correctness".to_string(), 1.0);
        stalks.insert(TierId(0), StalkValue::new(0, dims.clone()));
        stalks.insert(TierId(1), StalkValue::new(1, dims));

        let section = SectionAttempt { stalks };
        let audit = presheaf.compute_coboundary(&section);

        assert!(audit.is_global_section);
        assert!(audit.total_curvature < 1e-10);
        assert_eq!(audit.n_tears, 0);
        assert!(matches!(audit.verdict, PresheafVerdict::Diamond));
    }

    #[test]
    fn test_h1_tear_detected_coal() {
        // Two tiers, CONTRADICTORY claims → δ ≠ 0 → Coal
        let mut presheaf = TierPresheaf::new(1);
        let edge = presheaf.poset.covering_edges[0];
        presheaf.add_restriction(RestrictionMap::identity(edge, &["correctness"]));

        let mut stalks = HashMap::new();
        let mut dims_lo = HashMap::new();
        dims_lo.insert("correctness".to_string(), 1.0);
        let mut dims_hi = HashMap::new();
        dims_hi.insert("correctness".to_string(), 0.0); // contradiction!

        stalks.insert(TierId(0), StalkValue::new(0, dims_lo));
        stalks.insert(TierId(1), StalkValue::new(1, dims_hi));

        let section = SectionAttempt { stalks };
        let audit = presheaf.compute_coboundary(&section);

        assert!(!audit.is_global_section);
        assert!(audit.total_curvature > 0.5);
        assert_eq!(audit.n_tears, 1);
        assert!(matches!(audit.verdict, PresheafVerdict::Coal { .. }));
    }

    #[test]
    fn test_contractive_restriction() {
        // Restriction map with scale 0.5 → contractive
        let edge = CoveringEdge {
            lo: TierId(0),
            hi: TierId(1),
        };
        let mut projections = HashMap::new();
        projections.insert("signal".to_string(), 0.5);
        let rmap = RestrictionMap { edge, projections };

        let mut dims = HashMap::new();
        dims.insert("signal".to_string(), 2.0);
        let stalk = StalkValue::new(1, dims);

        let restricted = rmap.restrict(&stalk);
        assert_eq!(restricted.dimensions["signal"], 1.0); // 2.0 * 0.5
        assert!(restricted.l1_norm() <= stalk.l1_norm()); // contractive
    }

    #[test]
    fn test_multi_tier_curvature_propagation() {
        // 3 tiers: claims agree at T0-T1 but tear at T1-T2
        let mut presheaf = TierPresheaf::new(2);
        let dims = &["x"];
        for edge in presheaf.poset.covering_edges.clone() {
            presheaf.add_restriction(RestrictionMap::identity(edge, dims));
        }

        let mut stalks = HashMap::new();
        let mut d0 = HashMap::new();
        d0.insert("x".to_string(), 1.0);
        let mut d1 = HashMap::new();
        d1.insert("x".to_string(), 1.0);
        let mut d2 = HashMap::new();
        d2.insert("x".to_string(), 0.5); // tear here

        stalks.insert(TierId(0), StalkValue::new(0, d0));
        stalks.insert(TierId(1), StalkValue::new(1, d1));
        stalks.insert(TierId(2), StalkValue::new(2, d2));

        let section = SectionAttempt { stalks };
        let audit = presheaf.compute_coboundary(&section);

        // Edge T0-T1: δ = 1.0 - 1.0 = 0 ✓
        // Edge T1-T2: δ = 1.0 - 0.5 = 0.5 ✗
        assert_eq!(audit.n_tears, 1);
        assert!((audit.total_curvature - 0.5).abs() < 1e-10);
        assert!(!audit.is_global_section);
    }

    #[test]
    fn test_cross_tier_dependency() {
        // Non-linear poset: T0 < T1, T0 < T2, T1 < T3, T2 < T3
        // This is a diamond poset, not a linear chain
        let poset = TierPoset {
            max_tier: 3,
            covering_edges: vec![
                CoveringEdge {
                    lo: TierId(0),
                    hi: TierId(1),
                },
                CoveringEdge {
                    lo: TierId(0),
                    hi: TierId(2),
                },
                CoveringEdge {
                    lo: TierId(1),
                    hi: TierId(3),
                },
                CoveringEdge {
                    lo: TierId(2),
                    hi: TierId(3),
                },
            ],
        };

        assert!(poset.leq(TierId(0), TierId(3)));
        assert!(!poset.leq(TierId(1), TierId(2)));
        assert!(!poset.leq(TierId(2), TierId(1)));
    }

    #[test]
    fn test_markdown_rendering() {
        let audit = PresheafAudit {
            defects: vec![CoboundaryDefect {
                edge: CoveringEdge {
                    lo: TierId(2),
                    hi: TierId(3),
                },
                defect: {
                    let mut d = HashMap::new();
                    d.insert("coherence".to_string(), 0.3);
                    d
                },
                l1_norm: 0.3,
            }],
            total_curvature: 0.3,
            n_tears: 1,
            is_global_section: false,
            verdict: PresheafVerdict::Silver {
                curvature: 0.3,
                n_tears: 1,
            },
        };

        let md = TierPresheaf::render_markdown(&audit);
        assert!(md.contains("l1 Curvature"));
        assert!(md.contains("OBSTRUCTED"));
        assert!(md.contains("T2 -> T3"));
    }

    /// STEP 5: The bootstrap fixed-point test.
    /// The presheaf must be able to audit itself.
    /// If the audit methodology is consistent, auditing the audit produces δ = 0.
    #[test]
    fn test_bootstrap_fixed_point() {
        // The audit system's own claims must form a global section.
        // Tier 0: "I produce a curvature number"    (claim: deterministic = 1.0)
        // Tier 1: "I use l1 norm"                   (claim: deterministic = 1.0)
        // Tier 2: "I report correctly"               (claim: deterministic = 1.0)
        //
        // If the system is consistent with itself: δ = 0.
        let mut presheaf = TierPresheaf::new(2);
        let dims = &["deterministic", "faithful", "contractive"];
        for edge in presheaf.poset.covering_edges.clone() {
            presheaf.add_restriction(RestrictionMap::identity(edge, dims));
        }

        let mut stalks = HashMap::new();
        let audit_claim = |tier: u8| {
            let mut d = HashMap::new();
            d.insert("deterministic".to_string(), 1.0);
            d.insert("faithful".to_string(), 1.0);
            d.insert("contractive".to_string(), 1.0);
            StalkValue::new(tier, d)
        };

        stalks.insert(TierId(0), audit_claim(0));
        stalks.insert(TierId(1), audit_claim(1));
        stalks.insert(TierId(2), audit_claim(2));

        let section = SectionAttempt { stalks };
        let audit = presheaf.compute_coboundary(&section);

        // The bootstrap condition: auditing the audit yields zero curvature.
        // This IS the fixed point. The system comes fully into being.
        assert!(
            audit.is_global_section,
            "BOOTSTRAP FAILURE: audit methodology has H1 tear! curvature = {}",
            audit.total_curvature
        );
        assert!(
            matches!(audit.verdict, PresheafVerdict::Diamond),
            "BOOTSTRAP FAILURE: audit methodology is not Diamond"
        );
    }
}


// --- yaml
// title: l000_tcl
// file_name: tcl.rs
// file_location: ~/anomalon_kernel/omega_core/src/ascent/lambdas/l000/tcl.rs
// status: Coal
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

//! # L000 — Topological Constraint Language (TCL) Types
//!
//! RCC-8 spatial relations and topological constraints.
//! Used by the Guard faculty to enforce boundaries between
//! Lambda execution regions.
//!
//! L_c satisfiability is NEXPTIME-complete but fundamentally computable.

use serde::{Deserialize, Serialize};

// ============================================================================
// RCC-8 Spatial Relations
// ============================================================================

/// RCC-8 spatial relations between logical regions.
/// Used by the Guard to enforce boundaries between Lambda execution regions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SpatialRelation {
    /// Disconnected — no shared boundary or interior
    DC,
    /// Externally connected — share boundary but not interior
    EC,
    /// Partial overlap — share some interior
    PO,
    /// Tangential proper part — x ⊂ y, touches boundary
    TPP,
    /// Non-tangential proper part — x ⊂ y, fully interior
    NTPP,
    /// Inverse of TPP
    TPPi,
    /// Inverse of NTPP
    NTPPi,
    /// Equal regions
    EQ,
}

/// A topological constraint on a Lambda region.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TopologicalConstraint {
    /// Source region (Lambda or module name)
    pub region_a: String,
    /// Target region
    pub region_b: String,
    /// Required spatial relation
    pub relation: SpatialRelation,
    /// Component count bound: c(region_a) ≤ max_components
    /// If 1, the region must be connected (single piece of logic).
    pub max_components: Option<usize>,
}

/// Result of pre-compilation TCL satisfiability check.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum TclVerdict {
    /// The constraint formula φ is satisfiable — Lambda may be built.
    Satisfiable,
    /// Unsatisfiable — impossible geometry or logical paradox detected.
    Unsatisfiable { reason: String },
    /// Connectivity violation — region has too many components.
    FragmentationDetected {
        components: usize,
        max_allowed: usize,
    },
}

impl TopologicalConstraint {
    /// Shorthand: require region_a to be fully contained in region_b (sandboxed).
    pub fn sandbox(region_a: &str, region_b: &str) -> Self {
        Self {
            region_a: region_a.to_string(),
            region_b: region_b.to_string(),
            relation: SpatialRelation::NTPP,
            max_components: Some(1),
        }
    }

    /// Shorthand: require region_a to be completely isolated from region_b.
    pub fn isolate(region_a: &str, region_b: &str) -> Self {
        Self {
            region_a: region_a.to_string(),
            region_b: region_b.to_string(),
            relation: SpatialRelation::DC,
            max_components: None,
        }
    }

    /// Shorthand: require a region to be connected (single component).
    pub fn connected(region: &str) -> Self {
        Self {
            region_a: region.to_string(),
            region_b: region.to_string(),
            relation: SpatialRelation::EQ,
            max_components: Some(1),
        }
    }
}


//! --- yaml
//! title: Code Quality Violation Presheaf
//! lambda: L079
//! tower_address: ascent/lambdas/l079/violation_presheaf.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! content_hash: 39be487b6b814788b7513f4f29373ed60ec81b5cd40d0e1e9e914fcf9686a8b5
//! version: 2
//! ---

//! Implementation of the True Presheaf Structure in Sieve.
//!
//! Transforms flat code violation lists into F: P^op -> Vect,
//! where the Poset is the module dependency graph (import-induced),
//! and restriction maps define defect propagation.

use std::collections::{HashMap, HashSet};

/// Tracks quantities of logic/physics violations as vectors across modules.
#[derive(Debug, Clone, Default)]
pub struct DefectVector {
    pub violation_counts: HashMap<String, u32>,
}

impl DefectVector {
    pub fn new() -> Self {
        Self {
            violation_counts: HashMap::new(),
        }
    }

    pub fn add(&mut self, rule_id: &str, count: u32) {
        *self
            .violation_counts
            .entry(rule_id.to_string())
            .or_insert(0) += count;
    }

    /// L1 Norm for the defect vector.
    pub fn l1_norm(&self) -> u32 {
        self.violation_counts.values().sum()
    }
}

/// The base space (Poset) for the Code Category.
/// Edges represent module imports (A <- B implies A imports B).
#[derive(Debug, Clone)]
pub struct ModuleDependencyGraph {
    pub modules: HashSet<String>,
    /// Covering edges. (Importer, Imported)
    pub imports: Vec<(String, String)>,
}

impl Default for ModuleDependencyGraph {
    fn default() -> Self {
        Self::new()
    }
}

impl ModuleDependencyGraph {
    pub fn new() -> Self {
        Self {
            modules: HashSet::new(),
            imports: Vec::new(),
        }
    }

    pub fn add_module(&mut self, name: &str) {
        self.modules.insert(name.to_string());
    }

    pub fn add_import(&mut self, importer: &str, imported: &str) {
        self.modules.insert(importer.to_string());
        self.modules.insert(imported.to_string());
        self.imports
            .push((importer.to_string(), imported.to_string()));
    }
}

/// Computes the presheaf topology over the dependency graph.
/// F: P^op -> Vect
pub struct ViolationPresheaf {
    pub graph: ModuleDependencyGraph,
    /// Local sections: maps module name to its isolated DefectVector.
    pub sections: HashMap<String, DefectVector>,
}

impl ViolationPresheaf {
    pub fn new(graph: ModuleDependencyGraph) -> Self {
        Self {
            graph,
            sections: HashMap::new(),
        }
    }

    pub fn set_local_section(&mut self, module: &str, vector: DefectVector) {
        self.sections.insert(module.to_string(), vector);
    }

    /// The import-induced restriction map r_{B,A}: F(B) -> F(A).
    /// Projects violations of the imported module into the importing module's vector space.
    pub fn restriction_map(&self, imported_vector: &DefectVector, _weight: f64) -> DefectVector {
        let mut projected = DefectVector::new();
        // Standard geometric constraint: defects flow upstream identically through imports.
        for (rule, count) in &imported_vector.violation_counts {
            projected.add(rule, *count);
        }
        projected
    }

    /// Evaluates the gluing condition across the module sheaf.
    /// Uses the formally defined L1 Coboundary Norm to calculate system-wide coherence limits.
    pub fn compute_coboundary_norm(&self) -> u32 {
        let mut total_defect = 0;

        for (importer, imported) in &self.graph.imports {
            let empty_vec = DefectVector::new();
            let val_importer = self.sections.get(importer).unwrap_or(&empty_vec);
            let val_imported = self.sections.get(imported).unwrap_or(&empty_vec);

            let restricted = self.restriction_map(val_imported, 1.0);

            // delta(s) = r_{imported, importer}(s(imported)) - s(importer)
            for (rule, r_count) in &restricted.violation_counts {
                // How much does the importer absorb vs original intent?
                let i_count = val_importer.violation_counts.get(rule).unwrap_or(&0);

                let delta = r_count.abs_diff(*i_count);

                total_defect += delta;
            }
        }

        total_defect
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    // --- DefectVector Tests ---

    #[test]
    fn test_defect_vector_new_is_empty() {
        let dv = DefectVector::new();
        assert!(dv.violation_counts.is_empty());
        assert_eq!(dv.l1_norm(), 0);
    }

    #[test]
    fn test_defect_vector_add_accumulates() {
        let mut dv = DefectVector::new();
        dv.add("rule-001", 3);
        dv.add("rule-001", 2);
        dv.add("rule-002", 5);

        assert_eq!(dv.violation_counts.get("rule-001"), Some(&5));
        assert_eq!(dv.violation_counts.get("rule-002"), Some(&5));
        assert_eq!(dv.l1_norm(), 10);
    }

    #[test]
    fn test_defect_vector_l1_norm() {
        let mut dv = DefectVector::new();
        dv.add("a", 1);
        dv.add("b", 2);
        dv.add("c", 3);
        assert_eq!(dv.l1_norm(), 6);
    }

    // --- ModuleDependencyGraph Tests ---

    #[test]
    fn test_module_dependency_graph_new_is_empty() {
        let graph = ModuleDependencyGraph::new();
        assert!(graph.modules.is_empty());
        assert!(graph.imports.is_empty());
    }

    #[test]
    fn test_module_dependency_graph_add_module() {
        let mut graph = ModuleDependencyGraph::new();
        graph.add_module("core");
        graph.add_module("utils");

        assert!(graph.modules.contains("core"));
        assert!(graph.modules.contains("utils"));
        assert_eq!(graph.modules.len(), 2);
    }

    #[test]
    fn test_module_dependency_graph_add_import_creates_modules() {
        let mut graph = ModuleDependencyGraph::new();
        graph.add_import("main", "lib");

        // Both modules should be auto-added
        assert!(graph.modules.contains("main"));
        assert!(graph.modules.contains("lib"));
        assert_eq!(graph.imports.len(), 1);
        assert_eq!(graph.imports[0], ("main".to_string(), "lib".to_string()));
    }

    // --- ViolationPresheaf Tests ---

    #[test]
    fn test_presheaf_new_empty() {
        let graph = ModuleDependencyGraph::new();
        let presheaf = ViolationPresheaf::new(graph);
        assert!(presheaf.sections.is_empty());
    }

    #[test]
    fn test_presheaf_set_local_section() {
        let graph = ModuleDependencyGraph::new();
        let mut presheaf = ViolationPresheaf::new(graph);

        let mut dv = DefectVector::new();
        dv.add("lint-error", 5);
        presheaf.set_local_section("module_a", dv);

        assert!(presheaf.sections.contains_key("module_a"));
        assert_eq!(
            presheaf
                .sections
                .get("module_a")
                .unwrap()
                .violation_counts
                .get("lint-error"),
            Some(&5)
        );
    }

    #[test]
    fn test_restriction_map_preserves_defects() {
        let graph = ModuleDependencyGraph::new();
        let presheaf = ViolationPresheaf::new(graph);

        let mut imported_defects = DefectVector::new();
        imported_defects.add("error-A", 10);
        imported_defects.add("error-B", 20);

        // Restriction should flow defects upstream identically
        let restricted = presheaf.restriction_map(&imported_defects, 1.0);

        assert_eq!(restricted.violation_counts.get("error-A"), Some(&10));
        assert_eq!(restricted.violation_counts.get("error-B"), Some(&20));
        assert_eq!(restricted.l1_norm(), 30);
    }

    #[test]
    fn test_coboundary_norm_zero_when_consistent() {
        // Create a consistent presheaf: importer has same defects as imported
        let mut graph = ModuleDependencyGraph::new();
        graph.add_import("app", "lib");

        let mut presheaf = ViolationPresheaf::new(graph);

        let mut lib_defects = DefectVector::new();
        lib_defects.add("error-X", 5);
        presheaf.set_local_section("lib", lib_defects);

        let mut app_defects = DefectVector::new();
        app_defects.add("error-X", 5);
        presheaf.set_local_section("app", app_defects);

        // When importer matches imported, delta = 0
        assert_eq!(presheaf.compute_coboundary_norm(), 0);
    }

    #[test]
    fn test_coboundary_norm_nonzero_when_inconsistent() {
        let mut graph = ModuleDependencyGraph::new();
        graph.add_import("app", "lib");

        let mut presheaf = ViolationPresheaf::new(graph);

        let mut lib_defects = DefectVector::new();
        lib_defects.add("error-X", 10);
        presheaf.set_local_section("lib", lib_defects);

        let mut app_defects = DefectVector::new();
        app_defects.add("error-X", 3);
        presheaf.set_local_section("app", app_defects);

        // Delta = |10 - 3| = 7
        assert_eq!(presheaf.compute_coboundary_norm(), 7);
    }

    #[test]
    fn test_coboundary_norm_multiple_imports() {
        let mut graph = ModuleDependencyGraph::new();
        graph.add_import("main", "utils");
        graph.add_import("main", "core");

        let mut presheaf = ViolationPresheaf::new(graph);

        let mut utils_defects = DefectVector::new();
        utils_defects.add("err", 5);
        presheaf.set_local_section("utils", utils_defects);

        let mut core_defects = DefectVector::new();
        core_defects.add("err", 8);
        presheaf.set_local_section("core", core_defects);

        let mut main_defects = DefectVector::new();
        main_defects.add("err", 4);
        presheaf.set_local_section("main", main_defects);

        // Delta from utils: |5 - 4| = 1
        // Delta from core: |8 - 4| = 4
        // Total: 5
        assert_eq!(presheaf.compute_coboundary_norm(), 5);
    }

    #[test]
    fn test_coboundary_norm_missing_sections_treated_as_empty() {
        let mut graph = ModuleDependencyGraph::new();
        graph.add_import("app", "lib");

        let presheaf = ViolationPresheaf::new(graph);
        // No sections set — both default to empty

        assert_eq!(presheaf.compute_coboundary_norm(), 0);
    }

    #[test]
    fn test_single_module_no_imports() {
        let mut graph = ModuleDependencyGraph::new();
        graph.add_module("standalone");

        let mut presheaf = ViolationPresheaf::new(graph);
        let mut dv = DefectVector::new();
        dv.add("warning", 100);
        presheaf.set_local_section("standalone", dv);

        // No imports means no coboundary computation
        assert_eq!(presheaf.compute_coboundary_norm(), 0);
    }

    #[test]
    fn test_presheaf_with_chain_of_imports() {
        // A -> B -> C (chain)
        let mut graph = ModuleDependencyGraph::new();
        graph.add_import("A", "B");
        graph.add_import("B", "C");

        let mut presheaf = ViolationPresheaf::new(graph);

        let mut c_defects = DefectVector::new();
        c_defects.add("bug", 10);
        presheaf.set_local_section("C", c_defects);

        let mut b_defects = DefectVector::new();
        b_defects.add("bug", 8);
        presheaf.set_local_section("B", b_defects);

        let mut a_defects = DefectVector::new();
        a_defects.add("bug", 5);
        presheaf.set_local_section("A", a_defects);

        // A imports B: delta = |8 - 5| = 3
        // B imports C: delta = |10 - 8| = 2
        // Total: 5
        assert_eq!(presheaf.compute_coboundary_norm(), 5);
    }
}


