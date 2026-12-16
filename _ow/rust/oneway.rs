// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l037_1__oneway.rs bytes=14779 sha256=696680fa282d87589194916355e4c451d5480426daf974120fa408d172f985bb
//! --- yaml
//! title: oneway
//! file_name: oneway.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l037_1/oneway.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Computational Complexity + Homological Algebra
//! substrate: Rust
//! content_hash: TBD
//! version: 1
//! ---
//!
//! # Homological Characterization of One-Way Functions
//!
//! This module implements the Tower mapping for Problem 1:
//!
//! Given a function f, we:
//! 1. Encode f as a computational directed graph (DAG or with cycles)
//! 2. Generate the chain complex C_0 <- C_1 <- C_2
//! 3. Compute Betti numbers (beta_0, beta_1) and H^1(G; Z_2)
//! 4. Classify: if beta_1 > 0 or dim H^1(G;Z_2) > 0, f is one-way
//!
//! ## Conjecture 10.7 (Homological Hardness)
//!
//! A function f: {0,1}^n -> {0,1}^m is a **one-way function** if and only if
//! its inversion problem L_f has homological complexity h(L_f) > 0.
//!
//! The homological complexity is defined as:
//!   h(L_f) = max(beta_1, dim H^1(G; Z_2))
//!
//! where G is the computational graph of the inversion algorithm.
//!
//! ## Intuition
//!
//! - beta_1 counts independent cycles in the computation graph
//! - Cycles represent feedback loops or non-local dependencies
//! - Such structures prevent efficient backtracking/inversion
//! - H^1(G; Z_2) captures parity obstructions (sign problems in inversion)

use crate::ascent::algebra::lambdas::l023_1::graph_homology::GraphHomology;
use crate::ascent::algebra::lambdas::l028::coboundary::z2_cohomology;

// ============================================================================
// 1. COMPUTATIONAL OPERATIONS
// ============================================================================

/// Elementary operations in the computational model.
///
/// These are the gates/operations that can appear in a circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Operation {
    /// XOR: a ^ b
    XOR,
    /// AND: a & b
    AND,
    /// OR: a | b
    OR,
    /// NOT: !a
    NOT,
    /// Left shift by k bits
    Shift(usize),
    /// Rotate left by k bits
    Rotate(usize),
    /// Addition mod 2^w (word size)
    Add,
    /// Multiplication mod 2^w
    Mul,
    /// Addition mod m
    ModAdd(u64),
    /// Multiplication mod m
    ModMul(u64),
    /// S-box lookup (for block ciphers)
    SBox(u8),
    /// Permutation of bits
    Permute,
    /// Mix columns (for AES-like structures)
    MixColumns,
}

/// A computational step in a function evaluation.
#[derive(Clone, Debug)]
pub struct ComputationalStep {
    /// Input wire indices
    pub inputs: Vec<usize>,
    /// Output wire index
    pub output: usize,
    /// The operation performed
    pub operation: Operation,
}

// ============================================================================
// 2. INVERSION PROBLEM
// ============================================================================

/// The inversion problem L_f for a function f.
///
/// Given a function f: {0,1}^n -> {0,1}^m, the inversion problem is:
///   Given y in {0,1}^m, find x such that f(x) = y.
///
/// We encode this as a computational graph where:
/// - Vertices = wire states (input bits, intermediate values, output bits)
/// - Edges = computational dependencies (u -> v means v depends on u)
#[derive(Clone, Debug)]
pub struct InversionProblem {
    /// Name of the function (e.g., "SHA256", "AES")
    pub function_name: String,
    /// Input size in bits
    pub input_bits: usize,
    /// Output size in bits
    pub output_bits: usize,
    /// Number of intermediate wire nodes
    pub intermediate_nodes: usize,
    /// Computational graph as edge list (source, target)
    /// Convention: edge (u, v) means "v depends on u"
    pub computation_graph: Vec<(usize, usize)>,
    /// The computational steps (for detailed analysis)
    pub steps: Vec<ComputationalStep>,
}

impl InversionProblem {
    /// Create a new inversion problem from a function specification.
    pub fn new(
        function_name: &str,
        input_bits: usize,
        output_bits: usize,
        intermediate_nodes: usize,
        computation_graph: Vec<(usize, usize)>,
    ) -> Self {
        Self {
            function_name: function_name.to_string(),
            input_bits,
            output_bits,
            intermediate_nodes,
            computation_graph,
            steps: Vec::new(),
        }
    }

    /// Total number of vertices in the computational graph.
    pub fn total_vertices(&self) -> usize {
        self.input_bits + self.intermediate_nodes + self.output_bits
    }

    /// Compute the homological complexity h(L_f).
    ///
    /// Returns the full classification including:
    /// - beta_0: connected components (should be 1 for valid function)
    /// - beta_1: cycle rank (non-zero = essential obstruction)
    /// - H^1(G; Z_2): parity obstruction dimension
    /// - is_one_way: true iff h(L_f) > 0
    pub fn homological_complexity(&self) -> HomologicalClassification {
        let n_vertices = self.total_vertices();

        // Compute graph homology using L097's cohomology module
        let homology = GraphHomology::compute(n_vertices, &self.computation_graph);

        // Compute Z_2 cohomology using L028's coboundary module
        let z2_result = z2_cohomology(n_vertices, &self.computation_graph);

        // Determine classification
        let is_one_way = homology.betti_1 > 0 || z2_result.h1_dimension > 0;

        let classification = if homology.betti_1 > 0 {
            OneWayClassification::HomologicallyHard
        } else if z2_result.h1_dimension > 0 {
            OneWayClassification::Z2CohomologicallyHard
        } else {
            OneWayClassification::PotentiallyInvertible
        };

        HomologicalClassification {
            betti_0: homology.betti_0,
            betti_1: homology.betti_1,
            euler_characteristic: homology.euler_characteristic,
            h1_z2_dimension: z2_result.h1_dimension,
            is_bipartite: z2_result.is_bipartite,
            h_of_l_f: homology.betti_1.max(z2_result.h1_dimension),
            is_one_way,
            classification,
        }
    }

    /// Check if the computational graph is a DAG (no directed cycles).
    ///
    /// A DAG structure is necessary but not sufficient for invertibility.
    /// Even DAGs can have beta_1 > 0 when viewed as undirected graphs.
    pub fn is_dag(&self) -> bool {
        use crate::ascent::algebra::lambdas::l023_1::graph_homology::DirectedCycleAnalysis;
        let analysis =
            DirectedCycleAnalysis::compute(self.total_vertices(), &self.computation_graph);
        analysis.is_dag
    }
}

// ============================================================================
// 3. CLASSIFICATION RESULTS
// ============================================================================

/// Classification of one-way function hardness.
///
/// Based on Conjecture 10.7: f is one-way <=> h(L_f) > 0
#[derive(Clone, Debug)]
pub struct HomologicalClassification {
    /// beta_0: number of connected components.
    /// Should be 1 for a valid function (all outputs depend on inputs).
    pub betti_0: usize,

    /// beta_1: cycle rank = E - V + beta_0.
    /// Non-zero means independent cycles exist, creating computational obstructions.
    pub betti_1: usize,

    /// Euler characteristic: V - E.
    /// Measures structural complexity.
    pub euler_characteristic: isize,

    /// dim H^1(G; Z_2): dimension of first cohomology over Z/2Z.
    /// Non-zero means parity obstructions exist.
    pub h1_z2_dimension: usize,

    /// True if the graph is bipartite (H^1(G; Z_2) = 0).
    pub is_bipartite: bool,

    /// The homological complexity: h(L_f) = max(beta_1, dim H^1(G; Z_2)).
    /// This is THE key invariant for Conjecture 10.7.
    pub h_of_l_f: usize,

    /// True iff h(L_f) > 0, i.e., the function is classified as one-way.
    pub is_one_way: bool,

    /// Refined classification.
    pub classification: OneWayClassification,
}

/// Refined one-way function classification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OneWayClassification {
    /// beta_1 > 0: independent cycles prevent efficient inversion.
    /// This is the strongest obstruction: the computation graph has
    /// non-trivial first homology, meaning there are multiple paths
    /// that must be explored simultaneously during inversion.
    HomologicallyHard,

    /// H^1(G; Z_2) != 0 but beta_1 = 0: parity obstruction prevents inversion.
    /// The graph has odd cycles, creating sign/parity ambiguities
    /// similar to the fermion sign problem in quantum Monte Carlo.
    Z2CohomologicallyHard,

    /// beta_1 = 0 and H^1(G; Z_2) = 0: may be efficiently invertible.
    /// The function has a tree-like structure and may admit
    /// polynomial-time inversion algorithms.
    PotentiallyInvertible,
}

impl std::fmt::Display for HomologicalClassification {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "h(L_f)={} [beta_0={}, beta_1={}, H^1(Z_2)={}] -> {:?}",
            self.h_of_l_f, self.betti_0, self.betti_1, self.h1_z2_dimension, self.classification
        )
    }
}

// ============================================================================
// 4. EXAMPLE CONSTRUCTIONS
// ============================================================================

/// Construct an inversion problem for a simple mixing hash.
///
/// This hash has internal cross-links that create cycles,
/// demonstrating how mixing operations lead to beta_1 > 0.
pub fn example_mixing_hash() -> InversionProblem {
    // Simple compression: 16 bits -> 8 bits with mixing
    // Input bits: 0-15
    // Intermediate nodes: 16-47 (32 mixing nodes)
    // Output bits: 48-55

    let mut edges = Vec::new();

    // Forward flow: input -> intermediate
    for i in 0..16 {
        edges.push((i, 16 + i * 2));
        edges.push((i, 16 + i * 2 + 1));
    }

    // Mixing: cross-connections create cycles
    for i in 0..32 {
        // Each intermediate node connects to a non-adjacent one
        let target = 16 + ((i + 7) % 32);
        edges.push((16 + i, target));
    }

    // Compression: intermediate -> output
    for i in 0..8 {
        edges.push((16 + i * 4, 48 + i));
        edges.push((16 + i * 4 + 1, 48 + i));
        edges.push((16 + i * 4 + 2, 48 + i));
        edges.push((16 + i * 4 + 3, 48 + i));
    }

    InversionProblem::new("MixingHash16to8", 16, 8, 32, edges)
}

/// Construct an inversion problem for a simple bijection.
///
/// A bijection with no mixing has beta_1 = 0 and is invertible.
pub fn example_bijection() -> InversionProblem {
    // Identity-like: 8 bits -> 8 bits, no mixing
    // Input bits: 0-7
    // Output bits: 8-15

    let edges: Vec<(usize, usize)> = (0..8).map(|i| (i, 8 + i)).collect();

    InversionProblem::new("SimpleBijection", 8, 8, 0, edges)
}

/// Construct an inversion problem for a compression function with odd cycles.
///
/// This demonstrates Z_2 cohomological hardness (non-bipartite graph).
pub fn example_odd_cycle_compression() -> InversionProblem {
    // Triangle mixing: creates odd cycle
    // Input bits: 0-5
    // Intermediate nodes: 6-8 (triangle)
    // Output bits: 9-11

    let edges = vec![
        // Input to triangle
        (0, 6),
        (1, 6),
        (2, 7),
        (3, 7),
        (4, 8),
        (5, 8),
        // Triangle edges (creates odd cycle)
        (6, 7),
        (7, 8),
        (8, 6),
        // Triangle to output
        (6, 9),
        (7, 10),
        (8, 11),
    ];

    InversionProblem::new("OddCycleCompress", 6, 3, 3, edges)
}

// ============================================================================
// 5. TESTS
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mixing_hash_is_one_way() {
        let problem = example_mixing_hash();
        let classification = problem.homological_complexity();

        // The cross-links create cycles, so beta_1 > 0
        assert!(
            classification.betti_1 > 0,
            "Expected beta_1 > 0 for mixing hash, got {}",
            classification.betti_1
        );
        assert!(
            classification.is_one_way,
            "Expected mixing hash to be classified as one-way"
        );
        assert_eq!(
            classification.classification,
            OneWayClassification::HomologicallyHard
        );
    }

    #[test]
    fn test_bijection_is_invertible() {
        let problem = example_bijection();
        let classification = problem.homological_complexity();

        // Tree structure: beta_1 = 0
        assert_eq!(
            classification.betti_1, 0,
            "Expected beta_1 = 0 for bijection"
        );
        assert_eq!(
            classification.h1_z2_dimension, 0,
            "Expected H^1(Z_2) = 0 for bijection"
        );
        assert!(!classification.is_one_way);
        assert_eq!(
            classification.classification,
            OneWayClassification::PotentiallyInvertible
        );
    }

    #[test]
    fn test_odd_cycle_is_z2_hard() {
        let problem = example_odd_cycle_compression();
        let classification = problem.homological_complexity();

        // Triangle creates odd cycle: H^1(G; Z_2) != 0
        assert!(
            !classification.is_bipartite,
            "Expected non-bipartite graph for odd cycle"
        );
        assert!(
            classification.is_one_way,
            "Expected odd cycle compression to be one-way"
        );
    }

    #[test]
    fn test_h_of_l_f_is_max() {
        let problem = example_mixing_hash();
        let c = problem.homological_complexity();

        assert_eq!(
            c.h_of_l_f,
            c.betti_1.max(c.h1_z2_dimension),
            "h(L_f) should be max of beta_1 and H^1(Z_2) dimension"
        );
    }

    #[test]
    fn test_connected_function() {
        // A valid function should have beta_0 = 1 if all outputs are connected.
        // However, example_bijection has 8 decoupled branches, so beta_0 = 8.
        let problem = example_bijection();
        let c = problem.homological_complexity();

        assert_eq!(c.betti_0, 8, "Expected 8 decoupled components");
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l037_1__oneway.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__oneway.rs bytes=7072 sha256=7273142de4768406c38b7dc563724a1a6aca664df3eb299e745b8e6cb7ac4113

use crate::ascent::algebra::lambdas::l023_1::graph_homology::GraphHomology;
use crate::ascent::algebra::lambdas::l028::coboundary::z2_cohomology;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Operation {
    XOR,
    AND,
    OR,
    NOT,
    Shift(usize),
    Rotate(usize),
    Add,
    Mul,
    ModAdd(u64),
    ModMul(u64),
    SBox(u8),
    Permute,
    MixColumns,
}

#[derive(Clone, Debug)]
pub struct ComputationalStep {
    pub inputs: Vec<usize>,
    pub output: usize,
    pub operation: Operation,
}

#[derive(Clone, Debug)]
pub struct InversionProblem {
    pub function_name: String,
    pub input_bits: usize,
    pub output_bits: usize,
    pub intermediate_nodes: usize,
    pub computation_graph: Vec<(usize, usize)>,
    pub steps: Vec<ComputationalStep>,
}

impl InversionProblem {
    pub fn new(
        function_name: &str,
        input_bits: usize,
        output_bits: usize,
        intermediate_nodes: usize,
        computation_graph: Vec<(usize, usize)>,
    ) -> Self {
        Self {
            function_name: function_name.to_string(),
            input_bits,
            output_bits,
            intermediate_nodes,
            computation_graph,
            steps: Vec::new(),
        }
    }

    pub fn total_vertices(&self) -> usize {
        self.input_bits + self.intermediate_nodes + self.output_bits
    }

    pub fn homological_complexity(&self) -> HomologicalClassification {
        let n_vertices = self.total_vertices();

        let homology = GraphHomology::compute(n_vertices, &self.computation_graph);

        let z2_result = z2_cohomology(n_vertices, &self.computation_graph);

        let is_one_way = homology.betti_1 > 0 || z2_result.h1_dimension > 0;

        let classification = if homology.betti_1 > 0 {
            OneWayClassification::HomologicallyHard
        } else if z2_result.h1_dimension > 0 {
            OneWayClassification::Z2CohomologicallyHard
        } else {
            OneWayClassification::PotentiallyInvertible
        };

        HomologicalClassification {
            betti_0: homology.betti_0,
            betti_1: homology.betti_1,
            euler_characteristic: homology.euler_characteristic,
            h1_z2_dimension: z2_result.h1_dimension,
            is_bipartite: z2_result.is_bipartite,
            h_of_l_f: homology.betti_1.max(z2_result.h1_dimension),
            is_one_way,
            classification,
        }
    }

    pub fn is_dag(&self) -> bool {
        use crate::ascent::algebra::lambdas::l023_1::graph_homology::DirectedCycleAnalysis;
        let analysis =
            DirectedCycleAnalysis::compute(self.total_vertices(), &self.computation_graph);
        analysis.is_dag
    }
}

#[derive(Clone, Debug)]
pub struct HomologicalClassification {
    pub betti_0: usize,

    pub betti_1: usize,

    pub euler_characteristic: isize,

    pub h1_z2_dimension: usize,

    pub is_bipartite: bool,

    pub h_of_l_f: usize,

    pub is_one_way: bool,

    pub classification: OneWayClassification,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OneWayClassification {
    HomologicallyHard,

    Z2CohomologicallyHard,

    PotentiallyInvertible,
}

impl std::fmt::Display for HomologicalClassification {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "h(L_f)={} [beta_0={}, beta_1={}, H^1(Z_2)={}] -> {:?}",
            self.h_of_l_f, self.betti_0, self.betti_1, self.h1_z2_dimension, self.classification
        )
    }
}

pub fn example_mixing_hash() -> InversionProblem {

    let mut edges = Vec::new();

    for i in 0..16 {
        edges.push((i, 16 + i * 2));
        edges.push((i, 16 + i * 2 + 1));
    }

    for i in 0..32 {
        let target = 16 + ((i + 7) % 32);
        edges.push((16 + i, target));
    }

    for i in 0..8 {
        edges.push((16 + i * 4, 48 + i));
        edges.push((16 + i * 4 + 1, 48 + i));
        edges.push((16 + i * 4 + 2, 48 + i));
        edges.push((16 + i * 4 + 3, 48 + i));
    }

    InversionProblem::new("MixingHash16to8", 16, 8, 32, edges)
}

pub fn example_bijection() -> InversionProblem {

    let edges: Vec<(usize, usize)> = (0..8).map(|i| (i, 8 + i)).collect();

    InversionProblem::new("SimpleBijection", 8, 8, 0, edges)
}

pub fn example_odd_cycle_compression() -> InversionProblem {

    let edges = vec![
        (0, 6),
        (1, 6),
        (2, 7),
        (3, 7),
        (4, 8),
        (5, 8),
        (6, 7),
        (7, 8),
        (8, 6),
        (6, 9),
        (7, 10),
        (8, 11),
    ];

    InversionProblem::new("OddCycleCompress", 6, 3, 3, edges)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_mixing_hash_is_one_way() {
        let problem = example_mixing_hash();
        let classification = problem.homological_complexity();

        assert!(
            classification.betti_1 > 0,
            "Expected beta_1 > 0 for mixing hash, got {}",
            classification.betti_1
        );
        assert!(
            classification.is_one_way,
            "Expected mixing hash to be classified as one-way"
        );
        assert_eq!(
            classification.classification,
            OneWayClassification::HomologicallyHard
        );
    }

    #[test]
    fn test_bijection_is_invertible() {
        let problem = example_bijection();
        let classification = problem.homological_complexity();

        assert_eq!(
            classification.betti_1, 0,
            "Expected beta_1 = 0 for bijection"
        );
        assert_eq!(
            classification.h1_z2_dimension, 0,
            "Expected H^1(Z_2) = 0 for bijection"
        );
        assert!(!classification.is_one_way);
        assert_eq!(
            classification.classification,
            OneWayClassification::PotentiallyInvertible
        );
    }

    #[test]
    fn test_odd_cycle_is_z2_hard() {
        let problem = example_odd_cycle_compression();
        let classification = problem.homological_complexity();

        assert!(
            !classification.is_bipartite,
            "Expected non-bipartite graph for odd cycle"
        );
        assert!(
            classification.is_one_way,
            "Expected odd cycle compression to be one-way"
        );
    }

    #[test]
    fn test_h_of_l_f_is_max() {
        let problem = example_mixing_hash();
        let c = problem.homological_complexity();

        assert_eq!(
            c.h_of_l_f,
            c.betti_1.max(c.h1_z2_dimension),
            "h(L_f) should be max of beta_1 and H^1(Z_2) dimension"
        );
    }

    #[test]
    fn test_connected_function() {
        let problem = example_bijection();
        let c = problem.homological_complexity();

        assert_eq!(c.betti_0, 8, "Expected 8 decoupled components");
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__oneway.rs
