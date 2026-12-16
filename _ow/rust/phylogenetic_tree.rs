// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l449_evolutionary_topology__phylogenetic_tree.rs bytes=24772 sha256=d557e2518930d22ce9466d82e302d4e47acc687eace892ff85672d501c73360e
//! --- yaml
//! title: phylogenetic_tree
//! lambda: L449
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Phylogenetic Trees as Directed Graphs
//! substrate: Rust
//! ---
//!
//! # Phylogenetic Trees as Directed Graphs
//!
//! ## Mathematical Foundation
//!
//! A phylogenetic tree is a rooted DAG T = (V, E, r) where:
//! - V = taxa (leaves) + ancestral nodes (internal)
//! - E = directed edges from ancestor to descendant
//! - r = root (most recent common ancestor)
//!
//! Each edge e has branch length b(e) = evolutionary distance
//! (substitutions per site, or time if molecular clock holds).
//!
//! ## Key Concepts
//!
//! **Molecular Clock Hypothesis:**
//! Mutations accumulate at constant rate lambda per site per unit time.
//! If true: tree is ultrametric (all leaves equidistant from root).
//!
//! **Parsimony:**
//! Most parsimonious tree = minimizes total character state changes.
//! NP-hard to find for large datasets.
//!
//! **Coalescent:**
//! Looking backward in time, lineages merge (coalesce) at ancestral nodes.
//! Time to coalescence ~ 2N_e generations (for 2 lineages).
//!
//! ## Tower Bridges
//!
//! ```text
//! down -> L336 (Persistent Homology: tree as 0-dimensional barcode)
//! down -> L060 (Category Theory: tree as category with unique morphisms)
//! peer -> L461 (Biological Cobordisms: speciation as cobordism)
//! peer -> L449/fitness_landscape (fitness drives selection on tree)
//! ```

use std::collections::{BTreeMap, BTreeSet};

// ============================================================================
// Core Types: Taxa and Nodes
// ============================================================================

/// A taxon: a named species or operational taxonomic unit (OTU).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Taxon {
    /// Unique identifier.
    pub name: String,
}

impl Taxon {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
        }
    }
}

/// A tree node: either a leaf (extant taxon) or internal (ancestral).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TreeNode {
    /// Leaf node: extant species.
    Leaf { taxon: Taxon },
    /// Internal node: hypothetical ancestor.
    Internal { id: usize },
}

impl TreeNode {
    /// Create a leaf node.
    pub fn leaf(name: &str) -> Self {
        TreeNode::Leaf {
            taxon: Taxon::new(name),
        }
    }

    /// Create an internal node.
    pub fn internal(id: usize) -> Self {
        TreeNode::Internal { id }
    }

    /// Get node identifier for indexing.
    pub fn node_id(&self) -> String {
        match self {
            TreeNode::Leaf { taxon } => taxon.name.clone(),
            TreeNode::Internal { id } => format!("internal_{}", id),
        }
    }

    /// Check if this is a leaf.
    pub fn is_leaf(&self) -> bool {
        matches!(self, TreeNode::Leaf { .. })
    }
}

// ============================================================================
// Phylogenetic Tree
// ============================================================================

/// A phylogenetic tree: DAG with branch lengths.
///
/// Categorical interpretation: a functor from the tree poset to R (branch lengths)
/// with composition = path length addition.
#[derive(Debug, Clone)]
pub struct PhylogeneticTree {
    /// All nodes in the tree.
    pub nodes: Vec<TreeNode>,
    /// Directed edges: (parent_idx, child_idx).
    pub edges: Vec<(usize, usize)>,
    /// Branch lengths for each edge (indexed by edge position).
    pub branch_lengths: Vec<f64>,
    /// Root node index.
    pub root: usize,
}

impl PhylogeneticTree {
    /// Create a new phylogenetic tree.
    pub fn new(
        nodes: Vec<TreeNode>,
        edges: Vec<(usize, usize)>,
        branch_lengths: Vec<f64>,
        root: usize,
    ) -> Self {
        Self {
            nodes,
            edges,
            branch_lengths,
            root,
        }
    }

    /// Number of taxa (leaves).
    pub fn taxa_count(&self) -> usize {
        self.nodes.iter().filter(|n| n.is_leaf()).count()
    }

    /// Number of internal nodes.
    pub fn internal_count(&self) -> usize {
        self.nodes.iter().filter(|n| !n.is_leaf()).count()
    }

    /// Get children of a node.
    pub fn children(&self, node_idx: usize) -> Vec<usize> {
        self.edges
            .iter()
            .filter(|(parent, _)| *parent == node_idx)
            .map(|(_, child)| *child)
            .collect()
    }

    /// Get parent of a node.
    pub fn parent(&self, node_idx: usize) -> Option<usize> {
        self.edges
            .iter()
            .find(|(_, child)| *child == node_idx)
            .map(|(parent, _)| *parent)
    }

    /// Get all leaf nodes.
    pub fn leaves(&self) -> Vec<usize> {
        self.nodes
            .iter()
            .enumerate()
            .filter(|(_, n)| n.is_leaf())
            .map(|(i, _)| i)
            .collect()
    }

    /// Get branch length for edge from parent to child.
    pub fn branch_length(&self, parent: usize, child: usize) -> Option<f64> {
        self.edges
            .iter()
            .enumerate()
            .find(|(_, (p, c))| *p == parent && *c == child)
            .map(|(i, _)| self.branch_lengths.get(i).copied())
            .flatten()
    }

    /// Total branch length (sum of all branches).
    pub fn total_branch_length(&self) -> f64 {
        self.branch_lengths.iter().sum()
    }

    /// Distance from root to a node (sum of branch lengths on path).
    pub fn distance_from_root(&self, node_idx: usize) -> f64 {
        std::iter::successors(Some(node_idx), |&n| self.parent(n))
            .skip(1) // Skip the node itself, start from parent
            .map(|p| {
                // Find the edge going TO the previous node in the successor chain
                self.parent(node_idx)
                    .and_then(|child| self.branch_length(p, child))
                    .unwrap_or(0.0)
            })
            .sum()
    }

    /// Compute distance from root for all leaves.
    fn leaf_distances(&self) -> Vec<f64> {
        // Build parent map and branch length map
        let parent_map: BTreeMap<usize, usize> = self.edges.iter().map(|(p, c)| (*c, *p)).collect();

        let branch_map: BTreeMap<(usize, usize), f64> = self
            .edges
            .iter()
            .enumerate()
            .map(|(i, (p, c))| ((*p, *c), self.branch_lengths[i]))
            .collect();

        self.leaves()
            .iter()
            .map(|&leaf| {
                std::iter::successors(Some(leaf), |n| parent_map.get(n).copied())
                    .collect::<Vec<_>>()
                    .windows(2)
                    .filter_map(|w| branch_map.get(&(w[1], w[0])))
                    .sum()
            })
            .collect()
    }
}

// ============================================================================
// Tree Metrics
// ============================================================================

/// Metrics computed from a phylogenetic tree.
#[derive(Debug, Clone)]
pub struct TreeMetrics {
    /// Parsimony score (if character data available).
    pub parsimony_score: Option<usize>,
    /// Total branch length.
    pub total_branch_length: f64,
    /// Maximum depth (root to furthest leaf).
    pub tree_depth: f64,
    /// Number of taxa.
    pub taxa_count: usize,
    /// Number of internal nodes.
    pub internal_count: usize,
}

/// Compute basic tree metrics.
pub fn compute_tree_metrics(tree: &PhylogeneticTree) -> TreeMetrics {
    let leaf_distances = tree.leaf_distances();
    let tree_depth = leaf_distances.iter().fold(0.0_f64, |acc, &d| acc.max(d));

    TreeMetrics {
        parsimony_score: None, // Requires character data
        total_branch_length: tree.total_branch_length(),
        tree_depth,
        taxa_count: tree.taxa_count(),
        internal_count: tree.internal_count(),
    }
}

// ============================================================================
// Molecular Clock Test
// ============================================================================

/// Result of molecular clock test.
#[derive(Debug, Clone)]
pub struct MolecularClockTest {
    /// Whether tree is approximately clocklike.
    pub is_clocklike: bool,
    /// Variance in root-to-tip distances.
    pub rate_variance: f64,
    /// Mean root-to-tip distance.
    pub mean_distance: f64,
    /// Coefficient of variation (CV = std / mean).
    pub coefficient_of_variation: f64,
}

/// **Theorem (Molecular Clock Test):**
///
/// Under a strict molecular clock, all extant taxa are equidistant from the root:
/// d(root, leaf_i) = d(root, leaf_j) for all leaves i, j.
///
/// The tree is ultrametric iff the molecular clock holds.
///
/// We test this by computing the coefficient of variation (CV) of root-to-leaf
/// distances. CV < 0.1 suggests approximate clocklike behavior.
pub fn test_molecular_clock(tree: &PhylogeneticTree) -> MolecularClockTest {
    let distances = tree.leaf_distances();

    let n = distances.len() as f64;
    let mean = distances.iter().sum::<f64>() / n.max(1.0);

    let variance = distances.iter().map(|d| (d - mean).powi(2)).sum::<f64>() / n.max(1.0);

    let std_dev = variance.sqrt();
    let cv = match mean > 1e-10 {
        true => std_dev / mean,
        false => 0.0,
    };

    MolecularClockTest {
        is_clocklike: cv < 0.1,
        rate_variance: variance,
        mean_distance: mean,
        coefficient_of_variation: cv,
    }
}

// ============================================================================
// Robinson-Foulds Distance
// ============================================================================

/// Robinson-Foulds distance between two trees.
///
/// Measures the symmetric difference of bipartitions (splits) induced by the trees.
#[derive(Debug, Clone)]
pub struct RobinsonFouldsDistance {
    /// Number of splits in tree 1 not in tree 2.
    pub splits_only_in_tree1: usize,
    /// Number of splits in tree 2 not in tree 1.
    pub splits_only_in_tree2: usize,
    /// Total RF distance (sum of above).
    pub rf_distance: usize,
    /// Normalized RF distance (0 to 1).
    pub normalized_rf: f64,
}

/// A split (bipartition) of taxa induced by removing an edge.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Split {
    /// Smaller partition (by string comparison of sorted taxa).
    pub partition: BTreeSet<String>,
}

/// Get all splits (bipartitions) induced by internal edges.
fn get_splits(tree: &PhylogeneticTree) -> BTreeSet<Split> {
    // For each internal edge, compute the set of leaves in the subtree
    let leaf_names: Vec<String> = tree
        .leaves()
        .iter()
        .map(|&i| tree.nodes[i].node_id())
        .collect();

    // Build descendant sets for each node via postorder traversal
    let mut descendants: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();

    // Initialize leaves
    tree.leaves().iter().for_each(|&leaf| {
        let mut set = BTreeSet::new();
        set.insert(tree.nodes[leaf].node_id());
        descendants.insert(leaf, set);
    });

    // Process internal nodes (simple: iterate edges in reverse order for postorder-ish)
    let sorted_internal: Vec<usize> = tree
        .nodes
        .iter()
        .enumerate()
        .filter(|(_, n)| !n.is_leaf())
        .map(|(i, _)| i)
        .collect();

    // Iterate to propagate descendants up (simple fixpoint for small trees)
    let converged_descendants = (0..tree.nodes.len()).fold(descendants, |mut desc, _| {
        sorted_internal.iter().for_each(|&node| {
            let child_sets: BTreeSet<String> = tree
                .children(node)
                .iter()
                .filter_map(|c| desc.get(c))
                .flat_map(|s| s.iter().cloned())
                .collect();
            desc.insert(node, child_sets);
        });
        desc
    });

    // Generate splits from internal edges
    let all_leaves: BTreeSet<String> = leaf_names.iter().cloned().collect();

    tree.edges
        .iter()
        .filter(|(_, child)| !tree.nodes[*child].is_leaf()) // Internal edges only
        .filter_map(|(_, child)| {
            converged_descendants.get(child).map(|subtree_leaves| {
                // Smaller partition (canonical form)
                let complement: BTreeSet<String> =
                    all_leaves.difference(subtree_leaves).cloned().collect();

                let partition = match subtree_leaves.len() <= complement.len() {
                    true => subtree_leaves.clone(),
                    false => complement,
                };

                Split { partition }
            })
        })
        .filter(|s| !s.partition.is_empty() && s.partition.len() < all_leaves.len())
        .collect()
}

/// **Theorem (Robinson-Foulds Distance):**
///
/// RF(T1, T2) = |S1 \ S2| + |S2 \ S1|
///
/// where S1, S2 are the sets of splits induced by trees T1, T2.
///
/// Properties:
/// - RF = 0 iff trees have identical topology
/// - RF is a metric on tree space
/// - Maximum RF = 2(n-3) for n taxa (unrooted binary trees)
pub fn robinson_foulds_distance(
    tree1: &PhylogeneticTree,
    tree2: &PhylogeneticTree,
) -> RobinsonFouldsDistance {
    let splits1 = get_splits(tree1);
    let splits2 = get_splits(tree2);

    let only_in_1: usize = splits1.difference(&splits2).count();
    let only_in_2: usize = splits2.difference(&splits1).count();
    let rf = only_in_1 + only_in_2;

    // Maximum possible RF for n taxa
    let n = tree1.taxa_count().max(tree2.taxa_count());
    let max_rf = 2 * n.saturating_sub(3);

    let normalized = match max_rf > 0 {
        true => rf as f64 / max_rf as f64,
        false => 0.0,
    };

    RobinsonFouldsDistance {
        splits_only_in_tree1: only_in_1,
        splits_only_in_tree2: only_in_2,
        rf_distance: rf,
        normalized_rf: normalized,
    }
}

// ============================================================================
// Coalescent
// ============================================================================

/// A coalescent event: two lineages merge at an ancestor.
#[derive(Debug, Clone, PartialEq)]
pub struct CoalescentEvent {
    /// The two lineages that coalesced.
    pub lineages: (usize, usize),
    /// Time (looking backward) when coalescence occurred.
    pub time: f64,
    /// The resulting ancestral lineage.
    pub ancestor: usize,
}

/// **Theorem (Expected Coalescent Time):**
///
/// For k lineages in a population of effective size N_e:
/// E[T_k] = 4 * N_e / (k * (k - 1))
///
/// This is the expected time until two of the k lineages coalesce.
/// Total time to MRCA (Most Recent Common Ancestor):
/// E[T_MRCA] = 4 * N_e * (1 - 1/n) for n initial lineages.
pub fn expected_coalescent_time(k_lineages: usize, effective_population_size: f64) -> f64 {
    let k = k_lineages as f64;
    match k > 1.0 {
        true => 4.0 * effective_population_size / (k * (k - 1.0)),
        false => 0.0,
    }
}

/// Expected time to Most Recent Common Ancestor (MRCA).
pub fn expected_mrca_time(n_lineages: usize, effective_population_size: f64) -> f64 {
    let n = n_lineages as f64;
    match n > 1.0 {
        true => 4.0 * effective_population_size * (1.0 - 1.0 / n),
        false => 0.0,
    }
}

// ============================================================================
// Parsimony
// ============================================================================

/// Character state data for parsimony analysis.
#[derive(Debug, Clone)]
pub struct CharacterMatrix {
    /// Taxa names.
    pub taxa: Vec<String>,
    /// Character states: rows = taxa, columns = characters.
    pub states: Vec<Vec<u8>>,
}

/// **Theorem (Fitch Algorithm for Parsimony):**
///
/// Given a tree and character matrix, the parsimony score is the minimum
/// number of state changes required to explain the character distribution.
///
/// Algorithm (Fitch 1971):
/// 1. Postorder pass: for each internal node, set S(v) = intersection of children states
///    if non-empty, else union.
/// 2. Preorder pass: resolve ambiguities top-down.
/// 3. Score = number of union operations (state changes).
pub fn fitch_parsimony_score(
    tree: &PhylogeneticTree,
    character_idx: usize,
    matrix: &CharacterMatrix,
) -> Option<usize> {
    // Build leaf state map
    let leaf_states: BTreeMap<usize, u8> = tree
        .leaves()
        .iter()
        .filter_map(|&leaf_idx| {
            let taxon_name = tree.nodes[leaf_idx].node_id();
            matrix
                .taxa
                .iter()
                .position(|t| *t == taxon_name)
                .and_then(|row| matrix.states.get(row)?.get(character_idx).copied())
                .map(|state| (leaf_idx, state))
        })
        .collect();

    // Postorder traversal: compute state sets and count changes
    let internal_nodes: Vec<usize> = tree
        .nodes
        .iter()
        .enumerate()
        .filter(|(_, n)| !n.is_leaf())
        .map(|(i, _)| i)
        .collect();

    // Simple implementation: iterate to fixpoint
    let (_, score) = (0..tree.nodes.len()).fold(
        (BTreeMap::new(), 0usize),
        |(mut state_sets, mut score), _| {
            // Initialize leaves
            leaf_states.iter().for_each(|(&node, &state)| {
                let mut set = BTreeSet::new();
                set.insert(state);
                state_sets.insert(node, set);
            });

            // Process internal nodes
            internal_nodes.iter().for_each(|&node| {
                let children = tree.children(node);
                let child_sets: Vec<BTreeSet<u8>> = children
                    .iter()
                    .filter_map(|c| state_sets.get(c).cloned())
                    .collect();

                match child_sets.len() >= 2 {
                    true => {
                        let intersection: BTreeSet<u8> = child_sets[0]
                            .intersection(&child_sets[1])
                            .cloned()
                            .collect();

                        let new_set = match intersection.is_empty() {
                            true => {
                                score += 1;
                                child_sets[0].union(&child_sets[1]).cloned().collect()
                            }
                            false => intersection,
                        };
                        state_sets.insert(node, new_set);
                    }
                    false => {}
                }
            });

            (state_sets, score)
        },
    );

    Some(score)
}

// ============================================================================
// Phylogeny Verdict
// ============================================================================

/// Overall phylogenetic analysis verdict.
#[derive(Debug, Clone)]
pub struct PhylogenyVerdict {
    /// Basic tree metrics.
    pub metrics: TreeMetrics,
    /// Molecular clock test result.
    pub clock_test: MolecularClockTest,
    /// Whether tree appears well-resolved.
    pub is_well_resolved: bool,
    /// Estimated divergence rate (if clocklike).
    pub divergence_rate: Option<f64>,
}

/// Comprehensive phylogenetic tree analysis.
pub fn analyze_phylogeny(tree: &PhylogeneticTree) -> PhylogenyVerdict {
    let metrics = compute_tree_metrics(tree);
    let clock_test = test_molecular_clock(tree);

    // Tree is well-resolved if fully bifurcating (each internal node has 2 children)
    let is_well_resolved = tree
        .nodes
        .iter()
        .enumerate()
        .filter(|(_, n)| !n.is_leaf())
        .all(|(i, _)| tree.children(i).len() == 2);

    // Estimate divergence rate if clocklike
    let divergence_rate = clock_test.is_clocklike.then(|| {
        // Simple estimate: mean distance / assumed time
        clock_test.mean_distance
    });

    PhylogenyVerdict {
        metrics,
        clock_test,
        is_well_resolved,
        divergence_rate,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn simple_tree() -> PhylogeneticTree {
        // Simple tree: ((A, B), C)
        // Root (2) -> Internal (3), Leaf C
        // Internal (3) -> Leaf A, Leaf B
        let nodes = vec![
            TreeNode::leaf("A"),   // 0
            TreeNode::leaf("B"),   // 1
            TreeNode::leaf("C"),   // 2
            TreeNode::internal(0), // 3 (internal ancestor of A, B)
            TreeNode::internal(1), // 4 (root)
        ];
        let edges = vec![
            (4, 3), // root -> internal
            (4, 2), // root -> C
            (3, 0), // internal -> A
            (3, 1), // internal -> B
        ];
        let branch_lengths = vec![1.0, 2.0, 1.0, 1.0];

        PhylogeneticTree::new(nodes, edges, branch_lengths, 4)
    }

    #[test]
    fn test_taxa_count() {
        let tree = simple_tree();
        assert_eq!(tree.taxa_count(), 3);
        assert_eq!(tree.internal_count(), 2);
    }

    #[test]
    fn test_children_and_parent() {
        let tree = simple_tree();

        let root_children = tree.children(4);
        assert_eq!(root_children.len(), 2);

        let internal_children = tree.children(3);
        assert_eq!(internal_children.len(), 2);
        assert!(internal_children.contains(&0)); // A
        assert!(internal_children.contains(&1)); // B

        assert_eq!(tree.parent(3), Some(4)); // Internal node's parent is root
        assert_eq!(tree.parent(0), Some(3)); // A's parent is internal node
    }

    #[test]
    fn test_total_branch_length() {
        let tree = simple_tree();
        let total = tree.total_branch_length();
        assert!(
            (total - 5.0).abs() < 1e-10,
            "Total branch length = 1 + 2 + 1 + 1 = 5"
        );
    }

    #[test]
    fn test_molecular_clock_ultrametric() {
        // Create an ultrametric tree (all leaves equidistant from root)
        let nodes = vec![
            TreeNode::leaf("A"),
            TreeNode::leaf("B"),
            TreeNode::leaf("C"),
            TreeNode::internal(0),
            TreeNode::internal(1),
        ];
        let edges = vec![(4, 3), (4, 2), (3, 0), (3, 1)];
        // Make ultrametric: A and B at distance 2 from root, C at distance 2
        let branch_lengths = vec![1.0, 2.0, 1.0, 1.0];

        let tree = PhylogeneticTree::new(nodes, edges, branch_lengths, 4);
        let clock = test_molecular_clock(&tree);

        // Small CV indicates clocklike
        assert!(
            clock.coefficient_of_variation < 0.5,
            "Near-ultrametric tree should have low CV"
        );
    }

    #[test]
    fn test_coalescent_time() {
        // E[T_2] = 4 * N_e for k = 2 lineages
        let n_e = 1000.0;
        let t2 = expected_coalescent_time(2, n_e);
        assert!(
            (t2 - 2.0 * n_e).abs() < 1e-10,
            "E[T_2] = 4*N_e / (2*1) = 2*N_e"
        );

        // E[T_MRCA] for n = 2 is same as T_2
        let t_mrca = expected_mrca_time(2, n_e);
        assert!(t_mrca > 0.0);
    }

    #[test]
    fn test_robinson_foulds_identical_trees() {
        let tree = simple_tree();
        let rf = robinson_foulds_distance(&tree, &tree);
        assert_eq!(rf.rf_distance, 0, "Identical trees have RF = 0");
    }

    #[test]
    fn test_tree_metrics() {
        let tree = simple_tree();
        let metrics = compute_tree_metrics(&tree);

        assert_eq!(metrics.taxa_count, 3);
        assert_eq!(metrics.internal_count, 2);
        assert!(metrics.total_branch_length > 0.0);
    }

    #[test]
    fn test_phylogeny_verdict() {
        let tree = simple_tree();
        let verdict = analyze_phylogeny(&tree);

        assert!(verdict.is_well_resolved, "Binary tree is well-resolved");
        assert!(verdict.metrics.taxa_count == 3);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l449_evolutionary_topology__phylogenetic_tree.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__phylogenetic_tree.rs bytes=15784 sha256=46b36c9c1bc9ede6a2fa19bf2b256a7f72eba820bb92a6f17c1e19f9666dbee5

use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Taxon {
    pub name: String,
}

impl Taxon {
    pub fn new(name: &str) -> Self {
        Self {
            name: name.to_string(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TreeNode {
    Leaf { taxon: Taxon },
    Internal { id: usize },
}

impl TreeNode {
    pub fn leaf(name: &str) -> Self {
        TreeNode::Leaf {
            taxon: Taxon::new(name),
        }
    }

    pub fn internal(id: usize) -> Self {
        TreeNode::Internal { id }
    }

    pub fn node_id(&self) -> String {
        match self {
            TreeNode::Leaf { taxon } => taxon.name.clone(),
            TreeNode::Internal { id } => format!("internal_{}", id),
        }
    }

    pub fn is_leaf(&self) -> bool {
        matches!(self, TreeNode::Leaf { .. })
    }
}

#[derive(Debug, Clone)]
pub struct PhylogeneticTree {
    pub nodes: Vec<TreeNode>,
    pub edges: Vec<(usize, usize)>,
    pub branch_lengths: Vec<f64>,
    pub root: usize,
}

impl PhylogeneticTree {
    pub fn new(
        nodes: Vec<TreeNode>,
        edges: Vec<(usize, usize)>,
        branch_lengths: Vec<f64>,
        root: usize,
    ) -> Self {
        Self {
            nodes,
            edges,
            branch_lengths,
            root,
        }
    }

    pub fn taxa_count(&self) -> usize {
        self.nodes.iter().filter(|n| n.is_leaf()).count()
    }

    pub fn internal_count(&self) -> usize {
        self.nodes.iter().filter(|n| !n.is_leaf()).count()
    }

    pub fn children(&self, node_idx: usize) -> Vec<usize> {
        self.edges
            .iter()
            .filter(|(parent, _)| *parent == node_idx)
            .map(|(_, child)| *child)
            .collect()
    }

    pub fn parent(&self, node_idx: usize) -> Option<usize> {
        self.edges
            .iter()
            .find(|(_, child)| *child == node_idx)
            .map(|(parent, _)| *parent)
    }

    pub fn leaves(&self) -> Vec<usize> {
        self.nodes
            .iter()
            .enumerate()
            .filter(|(_, n)| n.is_leaf())
            .map(|(i, _)| i)
            .collect()
    }

    pub fn branch_length(&self, parent: usize, child: usize) -> Option<f64> {
        self.edges
            .iter()
            .enumerate()
            .find(|(_, (p, c))| *p == parent && *c == child)
            .map(|(i, _)| self.branch_lengths.get(i).copied())
            .flatten()
    }

    pub fn total_branch_length(&self) -> f64 {
        self.branch_lengths.iter().sum()
    }

    pub fn distance_from_root(&self, node_idx: usize) -> f64 {
        std::iter::successors(Some(node_idx), |&n| self.parent(n))
            .skip(1) // Skip the node itself, start from parent
            .map(|p| {
                self.parent(node_idx)
                    .and_then(|child| self.branch_length(p, child))
                    .unwrap_or(0.0)
            })
            .sum()
    }

    fn leaf_distances(&self) -> Vec<f64> {
        let parent_map: BTreeMap<usize, usize> = self.edges.iter().map(|(p, c)| (*c, *p)).collect();

        let branch_map: BTreeMap<(usize, usize), f64> = self
            .edges
            .iter()
            .enumerate()
            .map(|(i, (p, c))| ((*p, *c), self.branch_lengths[i]))
            .collect();

        self.leaves()
            .iter()
            .map(|&leaf| {
                std::iter::successors(Some(leaf), |n| parent_map.get(n).copied())
                    .collect::<Vec<_>>()
                    .windows(2)
                    .filter_map(|w| branch_map.get(&(w[1], w[0])))
                    .sum()
            })
            .collect()
    }
}

#[derive(Debug, Clone)]
pub struct TreeMetrics {
    pub parsimony_score: Option<usize>,
    pub total_branch_length: f64,
    pub tree_depth: f64,
    pub taxa_count: usize,
    pub internal_count: usize,
}

pub fn compute_tree_metrics(tree: &PhylogeneticTree) -> TreeMetrics {
    let leaf_distances = tree.leaf_distances();
    let tree_depth = leaf_distances.iter().fold(0.0_f64, |acc, &d| acc.max(d));

    TreeMetrics {
        parsimony_score: None, // Requires character data
        total_branch_length: tree.total_branch_length(),
        tree_depth,
        taxa_count: tree.taxa_count(),
        internal_count: tree.internal_count(),
    }
}

#[derive(Debug, Clone)]
pub struct MolecularClockTest {
    pub is_clocklike: bool,
    pub rate_variance: f64,
    pub mean_distance: f64,
    pub coefficient_of_variation: f64,
}

pub fn test_molecular_clock(tree: &PhylogeneticTree) -> MolecularClockTest {
    let distances = tree.leaf_distances();

    let n = distances.len() as f64;
    let mean = distances.iter().sum::<f64>() / n.max(1.0);

    let variance = distances.iter().map(|d| (d - mean).powi(2)).sum::<f64>() / n.max(1.0);

    let std_dev = variance.sqrt();
    let cv = match mean > 1e-10 {
        true => std_dev / mean,
        false => 0.0,
    };

    MolecularClockTest {
        is_clocklike: cv < 0.1,
        rate_variance: variance,
        mean_distance: mean,
        coefficient_of_variation: cv,
    }
}

#[derive(Debug, Clone)]
pub struct RobinsonFouldsDistance {
    pub splits_only_in_tree1: usize,
    pub splits_only_in_tree2: usize,
    pub rf_distance: usize,
    pub normalized_rf: f64,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Split {
    pub partition: BTreeSet<String>,
}

fn get_splits(tree: &PhylogeneticTree) -> BTreeSet<Split> {
    let leaf_names: Vec<String> = tree
        .leaves()
        .iter()
        .map(|&i| tree.nodes[i].node_id())
        .collect();

    let mut descendants: BTreeMap<usize, BTreeSet<String>> = BTreeMap::new();

    tree.leaves().iter().for_each(|&leaf| {
        let mut set = BTreeSet::new();
        set.insert(tree.nodes[leaf].node_id());
        descendants.insert(leaf, set);
    });

    let sorted_internal: Vec<usize> = tree
        .nodes
        .iter()
        .enumerate()
        .filter(|(_, n)| !n.is_leaf())
        .map(|(i, _)| i)
        .collect();

    let converged_descendants = (0..tree.nodes.len()).fold(descendants, |mut desc, _| {
        sorted_internal.iter().for_each(|&node| {
            let child_sets: BTreeSet<String> = tree
                .children(node)
                .iter()
                .filter_map(|c| desc.get(c))
                .flat_map(|s| s.iter().cloned())
                .collect();
            desc.insert(node, child_sets);
        });
        desc
    });

    let all_leaves: BTreeSet<String> = leaf_names.iter().cloned().collect();

    tree.edges
        .iter()
        .filter(|(_, child)| !tree.nodes[*child].is_leaf()) // Internal edges only
        .filter_map(|(_, child)| {
            converged_descendants.get(child).map(|subtree_leaves| {
                let complement: BTreeSet<String> =
                    all_leaves.difference(subtree_leaves).cloned().collect();

                let partition = match subtree_leaves.len() <= complement.len() {
                    true => subtree_leaves.clone(),
                    false => complement,
                };

                Split { partition }
            })
        })
        .filter(|s| !s.partition.is_empty() && s.partition.len() < all_leaves.len())
        .collect()
}

pub fn robinson_foulds_distance(
    tree1: &PhylogeneticTree,
    tree2: &PhylogeneticTree,
) -> RobinsonFouldsDistance {
    let splits1 = get_splits(tree1);
    let splits2 = get_splits(tree2);

    let only_in_1: usize = splits1.difference(&splits2).count();
    let only_in_2: usize = splits2.difference(&splits1).count();
    let rf = only_in_1 + only_in_2;

    let n = tree1.taxa_count().max(tree2.taxa_count());
    let max_rf = 2 * n.saturating_sub(3);

    let normalized = match max_rf > 0 {
        true => rf as f64 / max_rf as f64,
        false => 0.0,
    };

    RobinsonFouldsDistance {
        splits_only_in_tree1: only_in_1,
        splits_only_in_tree2: only_in_2,
        rf_distance: rf,
        normalized_rf: normalized,
    }
}

#[derive(Debug, Clone, PartialEq)]
pub struct CoalescentEvent {
    pub lineages: (usize, usize),
    pub time: f64,
    pub ancestor: usize,
}

pub fn expected_coalescent_time(k_lineages: usize, effective_population_size: f64) -> f64 {
    let k = k_lineages as f64;
    match k > 1.0 {
        true => 4.0 * effective_population_size / (k * (k - 1.0)),
        false => 0.0,
    }
}

pub fn expected_mrca_time(n_lineages: usize, effective_population_size: f64) -> f64 {
    let n = n_lineages as f64;
    match n > 1.0 {
        true => 4.0 * effective_population_size * (1.0 - 1.0 / n),
        false => 0.0,
    }
}

#[derive(Debug, Clone)]
pub struct CharacterMatrix {
    pub taxa: Vec<String>,
    pub states: Vec<Vec<u8>>,
}

pub fn fitch_parsimony_score(
    tree: &PhylogeneticTree,
    character_idx: usize,
    matrix: &CharacterMatrix,
) -> Option<usize> {
    let leaf_states: BTreeMap<usize, u8> = tree
        .leaves()
        .iter()
        .filter_map(|&leaf_idx| {
            let taxon_name = tree.nodes[leaf_idx].node_id();
            matrix
                .taxa
                .iter()
                .position(|t| *t == taxon_name)
                .and_then(|row| matrix.states.get(row)?.get(character_idx).copied())
                .map(|state| (leaf_idx, state))
        })
        .collect();

    let internal_nodes: Vec<usize> = tree
        .nodes
        .iter()
        .enumerate()
        .filter(|(_, n)| !n.is_leaf())
        .map(|(i, _)| i)
        .collect();

    let (_, score) = (0..tree.nodes.len()).fold(
        (BTreeMap::new(), 0usize),
        |(mut state_sets, mut score), _| {
            leaf_states.iter().for_each(|(&node, &state)| {
                let mut set = BTreeSet::new();
                set.insert(state);
                state_sets.insert(node, set);
            });

            internal_nodes.iter().for_each(|&node| {
                let children = tree.children(node);
                let child_sets: Vec<BTreeSet<u8>> = children
                    .iter()
                    .filter_map(|c| state_sets.get(c).cloned())
                    .collect();

                match child_sets.len() >= 2 {
                    true => {
                        let intersection: BTreeSet<u8> = child_sets[0]
                            .intersection(&child_sets[1])
                            .cloned()
                            .collect();

                        let new_set = match intersection.is_empty() {
                            true => {
                                score += 1;
                                child_sets[0].union(&child_sets[1]).cloned().collect()
                            }
                            false => intersection,
                        };
                        state_sets.insert(node, new_set);
                    }
                    false => {}
                }
            });

            (state_sets, score)
        },
    );

    Some(score)
}

#[derive(Debug, Clone)]
pub struct PhylogenyVerdict {
    pub metrics: TreeMetrics,
    pub clock_test: MolecularClockTest,
    pub is_well_resolved: bool,
    pub divergence_rate: Option<f64>,
}

pub fn analyze_phylogeny(tree: &PhylogeneticTree) -> PhylogenyVerdict {
    let metrics = compute_tree_metrics(tree);
    let clock_test = test_molecular_clock(tree);

    let is_well_resolved = tree
        .nodes
        .iter()
        .enumerate()
        .filter(|(_, n)| !n.is_leaf())
        .all(|(i, _)| tree.children(i).len() == 2);

    let divergence_rate = clock_test.is_clocklike.then(|| {
        clock_test.mean_distance
    });

    PhylogenyVerdict {
        metrics,
        clock_test,
        is_well_resolved,
        divergence_rate,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn simple_tree() -> PhylogeneticTree {
        let nodes = vec![
            TreeNode::leaf("A"),   // 0
            TreeNode::leaf("B"),   // 1
            TreeNode::leaf("C"),   // 2
            TreeNode::internal(0), // 3 (internal ancestor of A, B)
            TreeNode::internal(1), // 4 (root)
        ];
        let edges = vec![
            (4, 3), // root -> internal
            (4, 2), // root -> C
            (3, 0), // internal -> A
            (3, 1), // internal -> B
        ];
        let branch_lengths = vec![1.0, 2.0, 1.0, 1.0];

        PhylogeneticTree::new(nodes, edges, branch_lengths, 4)
    }

    #[test]
    fn test_taxa_count() {
        let tree = simple_tree();
        assert_eq!(tree.taxa_count(), 3);
        assert_eq!(tree.internal_count(), 2);
    }

    #[test]
    fn test_children_and_parent() {
        let tree = simple_tree();

        let root_children = tree.children(4);
        assert_eq!(root_children.len(), 2);

        let internal_children = tree.children(3);
        assert_eq!(internal_children.len(), 2);
        assert!(internal_children.contains(&0)); // A
        assert!(internal_children.contains(&1)); // B

        assert_eq!(tree.parent(3), Some(4)); // Internal node's parent is root
        assert_eq!(tree.parent(0), Some(3)); // A's parent is internal node
    }

    #[test]
    fn test_total_branch_length() {
        let tree = simple_tree();
        let total = tree.total_branch_length();
        assert!(
            (total - 5.0).abs() < 1e-10,
            "Total branch length = 1 + 2 + 1 + 1 = 5"
        );
    }

    #[test]
    fn test_molecular_clock_ultrametric() {
        let nodes = vec![
            TreeNode::leaf("A"),
            TreeNode::leaf("B"),
            TreeNode::leaf("C"),
            TreeNode::internal(0),
            TreeNode::internal(1),
        ];
        let edges = vec![(4, 3), (4, 2), (3, 0), (3, 1)];
        let branch_lengths = vec![1.0, 2.0, 1.0, 1.0];

        let tree = PhylogeneticTree::new(nodes, edges, branch_lengths, 4);
        let clock = test_molecular_clock(&tree);

        assert!(
            clock.coefficient_of_variation < 0.5,
            "Near-ultrametric tree should have low CV"
        );
    }

    #[test]
    fn test_coalescent_time() {
        let n_e = 1000.0;
        let t2 = expected_coalescent_time(2, n_e);
        assert!(
            (t2 - 2.0 * n_e).abs() < 1e-10,
            "E[T_2] = 4*N_e / (2*1) = 2*N_e"
        );

        let t_mrca = expected_mrca_time(2, n_e);
        assert!(t_mrca > 0.0);
    }

    #[test]
    fn test_robinson_foulds_identical_trees() {
        let tree = simple_tree();
        let rf = robinson_foulds_distance(&tree, &tree);
        assert_eq!(rf.rf_distance, 0, "Identical trees have RF = 0");
    }

    #[test]
    fn test_tree_metrics() {
        let tree = simple_tree();
        let metrics = compute_tree_metrics(&tree);

        assert_eq!(metrics.taxa_count, 3);
        assert_eq!(metrics.internal_count, 2);
        assert!(metrics.total_branch_length > 0.0);
    }

    #[test]
    fn test_phylogeny_verdict() {
        let tree = simple_tree();
        let verdict = analyze_phylogeny(&tree);

        assert!(verdict.is_well_resolved, "Binary tree is well-resolved");
        assert!(verdict.metrics.taxa_count == 3);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__phylogenetic_tree.rs
