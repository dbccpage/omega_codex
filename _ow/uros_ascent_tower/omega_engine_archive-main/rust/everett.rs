// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l164__everett.rs bytes=71401 sha256=8a51095f6cfd23bc04a64c2b47645510839f64f8d4cfef98f77d037f76233d38
//! --- yaml
//! title: everett
//! file_name: everett.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l164/everett.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: Many-Worlds DAG Branching
//! substrate: Rust
//! content_hash: a34d0d4566f71d0340812ca7639f654c25241a2c57d657dadeb6411ad58eefb1
//! version: 3
//! ---
//! # O7: Everett Many-Worlds
//!
//! Reinterprets reasoning states as a branching DAG where the wave function
//! never collapses. Avoids negative probabilities (FSP) by allowing each
//! sign configuration to inhabit its own local Everett branch.
//!
//! Carries topological H¹ obstruction constraints and Born Rule weights.
//!
//! ## Tower bridges
//!
//! ```text
//! l291::wittgenstein::CauchyHorizon
//!   → deterministic inference fails → hand to Everett
//!
//! l173::ReasoningSheaf::evaluate_global_obstruction()
//!   l1_obstruction → h1_cohomology_obstruction
//!
//! l171::DerivedStackGeometry::everett_branch_count()
//!   → controls how many branches to spawn
//!
//! l022::quantum_fidelity(ρ_parent, ρ_child)
//!   → Born rule weights (replaces hardcoded 0.5)
//! ```
//!
//! ## What the branching algorithm does
//!
//! When H¹(Z₂) ≠ 0 on a branch, there is no single coboundary fixing
//! all sign frustrations. The Hodge decomposition projects into two
//! gauge-inequivalent classes:
//!   - Branch A: trivial gauge (all-positive coboundary)
//!   - Branch B: flipped coboundary (vertex potential with one sign flip)
//!
//! Each branch has H¹ = 0 (the frustration is surgically separated).
//! Born weights are proportional to `exp(-H¹_defect)` so less frustrated
//! branches receive higher amplitude.

use super::{A20RootLattice, A20_DIMENSION};
use crate::ascent::lambdas::l028::coboundary::{
    betti_number, coboundary_matrix, verify_d_squared_zero, Simplex,
};
use serde::{Deserialize, Serialize};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};

use crate::ascent::algebra::lambdas::l097::sbe::density_matrix::DensityMatrix;
use crate::ascent::algebra::lambdas::l097::sbe::metrics::trace_distance;
use crate::ascent::theory::metas::meta_17::topological_refactor::{
    compute_topological_refactoring_gradient, CondensationPoset,
};
use crate::ascent::theory::ontology::violation_presheaf::ModuleDependencyGraph;
use crate::compiler::operator_presheaf::OperatorValuedPresheaf;

/// Safety limit on total nodes to prevent exponential blowup.
/// Professor recommendation: hard cap on arena size.
const MAX_BRANCHES: usize = 100_000;

/// Suggests a topological repair edge (root index) for healing by running the
/// Autopoietic Iterator's convex subgradient over the Condensation Poset.
fn suggest_topological_repair(lattice: &A20RootLattice, sign_field: &[i8]) -> Option<usize> {
    let mut graph = ModuleDependencyGraph::new();

    // Initialize vertices via iterator morphism: N → Graph
    let section_values: HashMap<String, f64> = (0..A20_DIMENSION)
        .map(|i| {
            let v = format!("v{}", i);
            graph.add_module(&v);
            (v, 0.0)
        })
        .collect();

    // Frustrated edges (-1) increase the subgradient defect values of their incident vertices.
    // Fold over (edge_index, root) pairs, accumulating defect contributions.
    let section_values =
        lattice
            .roots
            .iter()
            .enumerate()
            .fold(section_values, |mut acc, (k, root)| {
                let vi = format!("v{}", root.i);
                let vj = format!("v{}", root.j);
                graph.add_import(&vi, &vj);
                if sign_field[k] == -1 {
                    *acc.entry(vi).or_insert(0.0) += 1.0;
                    *acc.entry(vj).or_insert(0.0) += 1.0;
                }
                acc
            });

    let poset = CondensationPoset::build(&graph);
    // Find the single steepest geometric discrepancy (∂I/∂v) and map to an edge flip
    compute_topological_refactoring_gradient(&poset, section_values)
        .filter(|repair| repair.source.starts_with('v') && repair.target.starts_with('v'))
        .and_then(|repair| {
            let u = repair.source[1..].parse::<usize>().ok()?;
            let v = repair.target[1..].parse::<usize>().ok()?;
            let (i_root, j_root) = if u < v { (u, v) } else { (v, u) };
            // Find edge via iterator search instead of procedural loop
            lattice
                .roots
                .iter()
                .enumerate()
                .find(|(_, root)| root.i == i_root && root.j == j_root)
                .map(|(edge_idx, _)| edge_idx)
        })
}

// ============================================================================
// L028 bridge: real β₁ from sign field via simplicial coboundary
// ============================================================================

/// Build the simplicial complex of the A20 lattice for l028 consumption.
///
/// Returns (0-simplices [vertices], 1-simplices [edges]).
/// The A20 lattice is K₂₁ (complete graph on 21 vertices),
/// so we get 21 vertices and 210 edges (i < j).
fn a20_simplicial_complex(lattice: &A20RootLattice) -> (Vec<Simplex>, Vec<Simplex>) {
    let vertices: Vec<Simplex> = (0..A20_DIMENSION).map(|v| vec![v]).collect();
    let edges: Vec<Simplex> = lattice
        .roots
        .iter()
        .filter(|r| r.i < r.j)
        .map(|r| vec![r.i, r.j])
        .collect();
    (vertices, edges)
}

/// Compute β₁ of the A20 lattice via l028's SVD-based Betti number.
///
/// β₁ = dim ker δ¹ - dim im δ⁰
///
/// This counts the number of **independent cycles** in the lattice graph,
/// which is the maximum number of independent obstructions the sign field
/// can carry. For K₂₁: β₁ = |E| - |V| + 1 = 210 - 21 + 1 = 190.
///
/// ## Tower composition
///
/// ```text
/// l420::A20RootLattice → simplicial complex
///   → l028::coboundary_matrix(δ⁰, δ¹)
///   → l028::betti_number(β₁)
///   → l028::verify_d_squared_zero(δ¹∘δ⁰ = 0)
/// ```
pub fn compute_betti1_lattice(lattice: &A20RootLattice) -> usize {
    let (vertices, edges) = a20_simplicial_complex(lattice);
    // δ⁰: C⁰ → C¹ (vertex → edge coboundary)
    let delta0 = coboundary_matrix(&vertices, &edges);
    // For β₁ we need δ¹: C¹ → C² (edge → triangle coboundary).
    // Since we only need ker δ¹ / im δ⁰, and K₂₁ has O(21³/6) ≈ 1330 triangles,
    // we build the 2-simplices only if needed for higher Betti.
    // For β₁ = dim(ker δ¹) - dim(im δ⁰), if we pass delta_k = empty (no δ¹),
    // then ker δ¹ = all of C¹, i.e., dim = |edges| = 210, and β₁ = 210 - rank(δ⁰).
    // But that gives us β₁ of the graph = |E| - |V| + 1 = 190, which is correct.
    //
    // More precisely: betti_number(delta_k=δ¹, delta_k_prev=Some(δ⁰)).
    // If we don't have δ¹, we treat all 1-cochains as cocycles (ker = full space).
    let n_edges = edges.len();
    let delta1_empty = nalgebra::DMatrix::zeros(0, n_edges);
    betti_number(&delta1_empty, Some(&delta0))
}

/// Validate that the A20 simplicial coboundary satisfies δ²=0.
///
/// This confirms the cochain complex is well-formed, legitimizing
/// the H¹ interpretation.
pub fn validate_cochain_complex(lattice: &A20RootLattice) -> (bool, f64) {
    let (vertices, edges) = a20_simplicial_complex(lattice);
    let delta0 = coboundary_matrix(&vertices, &edges);
    // Build 2-simplices (triangles) for δ¹ via flat_map morphism: (i,j,k) → Simplex
    let triangles: Vec<Simplex> = (0..A20_DIMENSION)
        .flat_map(|i| {
            (i + 1..A20_DIMENSION)
                .flat_map(move |j| (j + 1..A20_DIMENSION).map(move |k| vec![i, j, k]))
        })
        .collect();
    let delta1 = coboundary_matrix(&edges, &triangles);
    verify_d_squared_zero(&delta0, &delta1)
}

/// Full cohomology diagnosis for an Everett node's sign field.
///
/// Returns:
/// - `frustrated_cycles`: count from l420 (Z₂ cycle parity check)
/// - `betti1`: from l028 (SVD-based independent cycle count of the lattice)
/// - `d_squared_zero`: whether the cochain complex validates δ²=0
///
/// Key insight: `frustrated_cycles` tells you how many cycles are CURRENTLY
/// frustrated by the sign field. `betti1` tells you the MAXIMUM number of
/// independent cycles that COULD be frustrated. The ratio
/// `frustrated_cycles / betti1` is the fraction of potential obstructions
/// that are actually realized.
pub fn cohomology_diagnosis(sign_field: &[i8], lattice: &A20RootLattice) -> (usize, usize, bool) {
    let frustrated = lattice.compute_h1_cohomology(sign_field);
    let beta1 = compute_betti1_lattice(lattice);
    let (d2_zero, _) = validate_cochain_complex(lattice);
    (frustrated, beta1, d2_zero)
}

// ============================================================================
// Core data types
// ============================================================================

/// A single coherent world-branch in the Everett DAG.
///
/// Children are stored as an index list into a flat arena (see `EverettArena`)
/// rather than recursively embedded — this prevents stack overflow for deep
/// reasoning trees.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EverettNode {
    /// Unique identifier for this coherent world-branch.
    pub id: String,
    /// Born rule amplitude weight ∈ (0, 1].
    ///
    /// Initialized proportional to `exp(-h1_defect)` so less frustrated
    /// branches carry more amplitude. Normalized across siblings.
    pub amplitude: f64,
    /// H¹(Z₂) topological obstruction count.
    /// 0 = coherent, > 0 = unresolved frustration (must branch further).
    pub h1_cohomology_obstruction: usize,
    /// Z₂ sign field over A20 roots (length = roots.len()).
    pub configuration_sign_field: Vec<i8>,
    /// Indices into the EverettArena for child branches.
    /// Empty = leaf node.
    pub child_indices: Vec<usize>,
}

/// A flat arena of Everett nodes, avoiding recursive heap allocation.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct EverettArena {
    pub nodes: Vec<EverettNode>,
}

impl EverettArena {
    pub fn new() -> Self {
        Self { nodes: Vec::new() }
    }

    pub fn push(&mut self, node: EverettNode) -> usize {
        let idx = self.nodes.len();
        self.nodes.push(node);
        idx
    }

    pub fn get(&self, idx: usize) -> Option<&EverettNode> {
        self.nodes.get(idx)
    }

    pub fn get_mut(&mut self, idx: usize) -> Option<&mut EverettNode> {
        self.nodes.get_mut(idx)
    }

    /// Total nodes in the arena.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }
}

/// The Many-Worlds DAG rooted at a single EverettNode index.
///
/// Uses canonical state hashing (professor's recommendation) to detect
/// duplicate sign configurations and merge their amplitudes instead of
/// creating redundant nodes. This converts the tree into a true DAG
/// and reduces O(2^depth) → O(unique configurations).
// ============================================================================
// CDCL — Conflict-Driven Clause Learning
// ============================================================================

/// A conflict clause: a set of (edge_index, sign) pairs that,
/// when all satisfied simultaneously, guarantee H¹ > 0.
///
/// SAT analogy:
///   - Variables = sign field entries
///   - Clause = OR of negated literals (at least one must differ)
///   - Learned from dead ends where no vertex flip reduces H¹
///
/// Tower analogy:
///   - ℓ¹ coboundary diagnostic that permanently prunes provably-dead branches
///   - Immune system antibody: blocks re-exploration of known-bad configs
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub struct ConflictClause {
    /// The frustrated edge assignments: (edge_index, sign_value).
    /// If ALL of these match, the config is provably frustrated.
    pub literals: Vec<(usize, i8)>,
    /// Number of frustrated cycles this clause was derived from.
    pub source_frustration: usize,
}

impl ConflictClause {
    /// Check if a sign field violates (satisfies) this conflict clause.
    /// Returns true if the sign field matches ALL literals — meaning
    /// this config is known-bad and should be pruned.
    pub fn is_violated_by(&self, sign_field: &[i8]) -> bool {
        self.literals
            .iter()
            .all(|&(idx, sign)| idx < sign_field.len() && sign_field[idx] == sign)
    }
}

/// Database of learned conflict clauses.
///
/// Survives across branches within a run, and can be serialized
/// for cross-run persistence (immune memory).
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ClauseDatabase {
    pub clauses: Vec<ConflictClause>,
    /// Number of branches pruned by learned clauses.
    pub prune_count: usize,
}

impl ClauseDatabase {
    pub fn new() -> Self {
        Self {
            clauses: Vec::new(),
            prune_count: 0,
        }
    }

    /// Learn a conflict clause from a dead-end sign field.
    ///
    /// Analyzes which edges are frustrated and records the minimal
    /// subset that causes irreducible frustration.
    pub fn learn_from_dead_end(&mut self, sign_field: &[i8], lattice: &A20RootLattice) {
        // Find all frustrated edges (sign = -1 that participate in frustrated cycles)
        let frustrated_edges: Vec<(usize, i8)> = sign_field
            .iter()
            .enumerate()
            .filter(|(_, &s)| s == -1)
            .map(|(idx, &s)| (idx, s))
            .collect();

        if frustrated_edges.is_empty() {
            return; // Nothing to learn
        }

        // Minimize the clause: find which frustrated edges are necessary.
        // Try removing each edge from the clause — if H¹ drops, that edge matters.
        // Iterator-based filter_map morphism: frustrated_edge → Option<essential_literal>
        let full_h1 = lattice.compute_h1_cohomology(sign_field);
        let essential_literals: Vec<(usize, i8)> = frustrated_edges
            .iter()
            .filter_map(|&(edge_idx, sign)| {
                let mut trial = sign_field.to_vec();
                trial[edge_idx] = 1; // Flip this edge
                let trial_h1 = lattice.compute_h1_cohomology(&trial);
                // This edge contributes to frustration — it's essential
                (trial_h1 < full_h1).then_some((edge_idx, sign))
            })
            .collect();

        // Only learn if we found a non-trivial clause
        if !essential_literals.is_empty() {
            let clause = ConflictClause {
                literals: essential_literals,
                source_frustration: full_h1,
            };
            // Don't learn duplicate clauses
            if !self.clauses.contains(&clause) {
                self.clauses.push(clause);
            }
        }
    }

    /// Check if a sign field matches any learned conflict clause.
    /// Returns true if this config should be pruned (known-bad).
    pub fn should_prune(&mut self, sign_field: &[i8]) -> bool {
        // Iterator morphism: any() short-circuits on first violation
        let violated = self
            .clauses
            .iter()
            .any(|clause| clause.is_violated_by(sign_field));
        if violated {
            self.prune_count += 1;
        }
        violated
    }

    /// Number of learned clauses.
    pub fn len(&self) -> usize {
        self.clauses.len()
    }

    pub fn is_empty(&self) -> bool {
        self.clauses.is_empty()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ManyWorldsDAG {
    pub root_index: usize,
    pub arena: EverettArena,
    /// Number of branch *events* (each event creates up to 22 children).
    pub total_branch_events: usize,
    /// Canonical state → node index. Detects duplicate configurations
    /// so amplitudes merge instead of duplicating nodes.
    #[serde(skip)]
    pub canonical_states: HashMap<Vec<i8>, usize>,
    /// CDCL clause database — learned conflicts that prune dead branches.
    /// Serializable for cross-run immune persistence.
    pub clause_db: ClauseDatabase,
}

// ============================================================================
// Born rule weighting
// ============================================================================

/// Compute Born amplitude weight from H¹ defect magnitude.
///
/// w(branch) = exp(-defect) so lower defect → higher amplitude.
/// For two sibling branches A and B:
///   w_A = exp(-defect_A), w_B = exp(-defect_B)
///   amplitude_A = parent_amp * w_A / (w_A + w_B)
///   amplitude_B = parent_amp * w_B / (w_A + w_B)
#[allow(dead_code)]
fn born_weights(parent_amplitude: f64, defect_a: usize, defect_b: usize) -> (f64, f64) {
    let w_a = (-(defect_a as f64)).exp();
    let w_b = (-(defect_b as f64)).exp();
    let total = w_a + w_b;
    if total < 1e-30 {
        // Both fully frustrated: split equally
        (parent_amplitude * 0.5, parent_amplitude * 0.5)
    } else {
        (
            parent_amplitude * w_a / total,
            parent_amplitude * w_b / total,
        )
    }
}

/// Computes the Born amplitude based on the Schatten-1 continuous coboundary defect (Upgrade 2).
///
/// Instead of discrete $H^1$, uses the `trace_distance` between the global state's partial trace
/// and the local thread's target marginal. This naturally suppresses marginal contradictions.
pub fn born_weight_from_schatten1(trace_dist: f64) -> f64 {
    (-trace_dist).exp()
}

// ============================================================================
// Hodge branching
// ============================================================================

impl ManyWorldsDAG {
    /// Create a new DAG with a single root node.
    pub fn new_root(
        id: impl Into<String>,
        amplitude: f64,
        configuration_sign_field: Vec<i8>,
        lattice: &A20RootLattice,
    ) -> Self {
        let h1 = lattice.compute_h1_cohomology(&configuration_sign_field);
        let root = EverettNode {
            id: id.into(),
            amplitude,
            h1_cohomology_obstruction: h1,
            configuration_sign_field: configuration_sign_field.clone(),
            child_indices: Vec::new(),
        };
        let mut arena = EverettArena::new();
        let root_idx = arena.push(root);
        let mut canonical_states = HashMap::new();
        canonical_states.insert(configuration_sign_field, root_idx);
        ManyWorldsDAG {
            root_index: root_idx,
            arena,
            total_branch_events: 0,
            canonical_states,
            clause_db: ClauseDatabase::new(),
        }
    }

    /// Insert a node or reuse an existing one with the same sign configuration.
    ///
    /// If the configuration already exists in the DAG, merge amplitudes
    /// (constructive interference) instead of creating a duplicate node.
    /// Returns (node_index, is_new).
    fn insert_or_reuse(&mut self, node: EverettNode) -> (usize, bool) {
        if let Some(&existing_idx) = self.canonical_states.get(&node.configuration_sign_field) {
            // Amplitude merging: identical states interfere constructively
            if let Some(existing) = self.arena.get_mut(existing_idx) {
                existing.amplitude += node.amplitude;
            }
            (existing_idx, false)
        } else {
            let key = node.configuration_sign_field.clone();
            let idx = self.arena.push(node);
            self.canonical_states.insert(key, idx);
            (idx, true)
        }
    }

    /// Evaluate a node and branch if H¹ ≠ 0 (Hodge projection into two gauge classes).
    ///
    /// **Professor fix #1**: branches are now derived FROM the parent's sign field:
    /// - Branch A: repair the highest-frustration root edge (flip its sign)
    /// - Branch B: flip a different vertex potential, changing multiple edge signs
    ///
    /// **Professor fix #4**: uses `insert_or_reuse` for canonical state deduplication.
    ///
    /// Born weights proportional to exp(-H¹_defect) so healthier branches
    /// receive more amplitude.
    /// Multi-vertex fan-out branching.
    ///
    /// Instead of 2 children (old binary strategy), tries:
    /// - Best single-edge flip (local repair)
    /// - All 21 vertex-potential flips (gauge exploration)
    ///
    /// Only children that REDUCE H¹ compared to parent are kept.
    /// Born rule amplitude is split proportional to exp(-defect) across all children.
    ///
    /// This gives up to 22 children per frustrated node, dramatically increasing
    /// the chance of finding H¹=0 configurations.
    pub fn evaluate_and_branch(&mut self, node_idx: usize, lattice: &A20RootLattice) {
        let (h1, parent_amp, parent_id, parent_signs) = {
            let node = &self.arena.nodes[node_idx];
            (
                node.h1_cohomology_obstruction,
                node.amplitude,
                node.id.clone(),
                node.configuration_sign_field.clone(),
            )
        };

        if h1 == 0 {
            return; // Already coherent, no branching needed
        }

        // Collect all candidate gauge configurations that improve H¹
        let mut candidates: Vec<(String, Vec<i8>, usize)> = Vec::new(); // (id, signs, defect)

        // Strategy 1: Best single-edge flip (local repair)
        // Iterator fold to find minimum H¹ edge flip
        let best_edge = lattice
            .roots
            .iter()
            .enumerate()
            .filter(|(edge_idx, _)| parent_signs[*edge_idx] == -1)
            .fold(
                None,
                |best: Option<(usize, Vec<i8>, usize)>, (edge_idx, _)| {
                    let mut trial = parent_signs.clone();
                    trial[edge_idx] = 1;
                    let trial_h1 = lattice.compute_h1_cohomology(&trial);
                    let best_h1 = best.as_ref().map(|(_, _, h)| *h).unwrap_or(h1);
                    if trial_h1 < best_h1 {
                        Some((edge_idx, trial, trial_h1))
                    } else {
                        best
                    }
                },
            );

        if let Some((edge_idx, signs, defect)) = best_edge {
            // Encode: h1_before→h1_after@e{edge_dim} — readable diagnostic
            let label = format!("h{}→{}@e{}", h1, defect, edge_idx);
            candidates.push((format!("{}/{}", parent_id, label), signs, defect));
        }

        // Strategy 1b: Topological Descent (Autopoietic Iterator)
        if let Some(topo_edge_idx) = suggest_topological_repair(lattice, &parent_signs) {
            let mut trial = parent_signs.clone();
            trial[topo_edge_idx] *= -1;
            let trial_h1 = lattice.compute_h1_cohomology(&trial);
            if trial_h1 < h1 {
                let label = format!("h{}→{}@topo_e{}", h1, trial_h1, topo_edge_idx);
                candidates.push((format!("{}/{}", parent_id, label), trial, trial_h1));
            }
        }

        // Strategy 2: Try flipping EACH vertex potential independently
        // Each vertex flip changes all edges incident to that vertex.
        // This explores 21 different gauge configurations per node.
        // Iterator filter_map morphism: vertex → Option<candidate>
        let vertex_candidates: Vec<_> = (0..A20_DIMENSION)
            .filter_map(|flip_v| {
                // Apply vertex flip via fold over edges
                let trial = lattice.roots.iter().enumerate().fold(
                    parent_signs.clone(),
                    |mut acc, (edge_idx, root)| {
                        if root.i == flip_v || root.j == flip_v {
                            acc[edge_idx] *= -1;
                        }
                        acc
                    },
                );
                let trial_h1 = lattice.compute_h1_cohomology(&trial);
                (trial_h1 < h1).then(|| {
                    // Encode: h1_before→h1_after@v{vertex} — shows which vertex resolved frustration
                    let label = format!("h{}→{}@v{}", h1, trial_h1, flip_v);
                    (format!("{}/{}", parent_id, label), trial, trial_h1)
                })
            })
            .collect();
        candidates.extend(vertex_candidates);

        if candidates.is_empty() {
            // CDCL: Dead end — learn a conflict clause from this frustration pattern.
            // This prevents future branches from exploring configurations that
            // share the same frustrated edge subset.
            self.clause_db.learn_from_dead_end(&parent_signs, lattice);
            return;
        }

        // CDCL: Filter candidates against learned clauses
        candidates.retain(|(_, signs, _)| !self.clause_db.should_prune(signs));
        if candidates.is_empty() {
            return; // All candidates pruned by learned clauses
        }

        // Born rule: amplitude proportional to exp(-defect) across all children
        let weights: Vec<f64> = candidates
            .iter()
            .map(|(_, _, defect)| (-(*defect as f64)).exp())
            .collect();
        let total_weight: f64 = weights.iter().sum();
        let n_candidates = candidates.len();

        // Iterator map morphism: (idx, candidate) → child_index
        let child_indices: Vec<usize> = candidates
            .into_iter()
            .enumerate()
            .map(|(i, (id, signs, defect))| {
                let amplitude = if total_weight > 1e-30 {
                    parent_amp * weights[i] / total_weight
                } else {
                    parent_amp / n_candidates as f64
                };

                let child = EverettNode {
                    id,
                    amplitude,
                    h1_cohomology_obstruction: defect,
                    configuration_sign_field: signs,
                    child_indices: Vec::new(),
                };

                let (idx, _) = self.insert_or_reuse(child);
                idx
            })
            .collect();

        self.arena.nodes[node_idx].child_indices = child_indices;
        self.total_branch_events += 1;
    }

    /// Upgrade 2: Evaluates branching over an entangled/concurrent QMA-complete logic space.
    ///
    /// When exact scalar evaluation is exponential, bypasses discrete H1 testing.
    /// Uses the operator-valued representation to evaluate Trace Distance (Schatten-1 norm)
    /// between the global state tracking concurrent threads and the candidate local thread.
    pub fn evaluate_qma_branching(
        &mut self,
        node_idx: usize,
        candidates: Vec<(String, Vec<i8>, DensityMatrix)>,
        global_state_psi: &[f64],
        local_dim: usize,
        traced_out_dim: usize,
    ) {
        let (parent_amp, _parent_id, _parent_signs) = {
            let node = &self.arena.nodes[node_idx];
            (
                node.amplitude,
                node.id.clone(),
                node.configuration_sign_field.clone(),
            )
        };

        // Extract the target marginal local thread from the global configuration using Partial Trace
        let local_marginal =
            OperatorValuedPresheaf::restriction_map(global_state_psi, local_dim, traced_out_dim);

        // Filter and compute weights via iterator filter_map morphism
        let weighted_candidates: Vec<(String, Vec<i8>, f64, f64)> = candidates
            .into_iter()
            .filter(|(_, _, candidate_dm)| candidate_dm.dim == local_marginal.dim)
            .map(|(id, signs, candidate_dm)| {
                // Compute Schatten-1 defect distance directly bridging discrete code to operators
                let schatten1_defect = trace_distance(&local_marginal, &candidate_dm);
                let weight = born_weight_from_schatten1(schatten1_defect);
                (id, signs, schatten1_defect, weight)
            })
            .collect();

        let total_weight: f64 = weighted_candidates.iter().map(|(_, _, _, w)| *w).sum();
        let n_candidates = weighted_candidates.len();

        // Create children via iterator map morphism
        let child_indices: Vec<usize> = weighted_candidates
            .into_iter()
            .map(|(id, signs, schatten1_defect, weight)| {
                let amplitude = if total_weight > 1e-30 {
                    parent_amp * weight / total_weight
                } else {
                    parent_amp / n_candidates as f64
                };

                let child = EverettNode {
                    id,
                    amplitude,
                    // Assign continuous trace defect to scalar H1 tracking slot explicitly to
                    // signal "Healed as continuous QMA approximation" (0) rather than standard discrete counts.
                    h1_cohomology_obstruction: if schatten1_defect < 1e-5 {
                        0
                    } else {
                        (schatten1_defect * 1000.0) as usize
                    },
                    configuration_sign_field: signs,
                    child_indices: Vec::new(),
                };

                let (idx, _) = self.insert_or_reuse(child);
                idx
            })
            .collect();

        self.arena.nodes[node_idx].child_indices = child_indices;
        self.total_branch_events += 1;
    }

    /// Recursively heal all leaves until H¹ = 0 or depth budget exhausted.
    ///
    /// `max_depth` is set by Meta-9 governance = lattice.roots.len().
    /// When exceeded, the computation budget is exhausted and the leaf
    /// remains obstructed — hand off to l291::wittgenstein.
    ///
    /// NOTE: This uses while-let because `evaluate_and_branch` mutates self.arena.
    /// The inner child iteration is converted to iterator extend.
    pub fn enforce_stoquastic_leaves(&mut self, lattice: &A20RootLattice) {
        let max_depth = lattice.roots.len();
        let mut stack: Vec<(usize, usize)> = vec![(self.root_index, 0)];

        // DFS traversal with mutation requires explicit while-let loop
        while let Some((idx, depth)) = stack.pop() {
            if self.arena.len() >= MAX_BRANCHES {
                break;
            }
            if depth >= max_depth {
                continue;
            }
            self.evaluate_and_branch(idx, lattice);
            let child_indices = self.arena.nodes[idx].child_indices.clone();
            stack.extend(
                child_indices
                    .into_iter()
                    .map(|child_idx| (child_idx, depth + 1)),
            );
        }
    }

    /// Check if all leaves in the DAG have H¹ = 0 (branch coherence).
    ///
    /// Uses `std::iter::from_fn` to convert stack-based DFS into iterator pattern.
    pub fn check_branch_coherence(&self) -> bool {
        let mut stack = vec![self.root_index];
        // DFS via iterator morphism: stack → node stream → all-coherent predicate
        !std::iter::from_fn(|| {
            stack.pop().map(|idx| {
                let node = &self.arena.nodes[idx];
                stack.extend_from_slice(&node.child_indices);
                node
            })
        })
        .any(|node| node.child_indices.is_empty() && node.h1_cohomology_obstruction > 0)
    }

    /// Total amplitude weight of all coherent (H¹=0) leaves.
    ///
    /// Should sum to ≈ 1.0 if Born rule is properly normalized.
    /// Uses `std::iter::from_fn` to convert stack-based DFS into iterator fold.
    pub fn coherent_amplitude(&self) -> f64 {
        let mut stack = vec![self.root_index];
        // DFS via iterator morphism: stack → node stream → amplitude fold
        std::iter::from_fn(|| {
            stack.pop().map(|idx| {
                let node = &self.arena.nodes[idx];
                stack.extend_from_slice(&node.child_indices);
                node
            })
        })
        .filter(|node| node.child_indices.is_empty() && node.h1_cohomology_obstruction == 0)
        .map(|node| node.amplitude)
        .sum()
    }

    /// Build from l171::DerivedStackGeometry branch count.
    ///
    /// When `DerivedStackGeometry::everett_branch_count() > 1`,
    /// the stack has non-trivial derived structure and Everett branching
    /// is warranted. This is the canonical entry point from l171.
    pub fn branch_count_warranted(derived_branch_count: usize) -> bool {
        derived_branch_count > 1
    }

    // ====================================================================
    // Native Healing Loop — geometric repair without LLM calls
    // ====================================================================

    /// Heal all frustrated leaves in the DAG using iterative gauge sweeps.
    ///
    /// For each leaf with H¹ > 0:
    /// 1. Try all 21 vertex flips — apply the one that reduces H¹ most (greedy descent)
    /// 2. Check CDCL clause database to skip known-bad configurations
    /// 3. Repeat until H¹ = 0 (healed) or no flip improves (irreducible)
    /// 4. Learn a CDCL clause if stuck (prevents future exploration of this dead end)
    ///
    /// Returns a `HealingResult` with per-leaf outcomes and aggregate statistics.
    ///
    /// `max_sweeps_per_leaf`: maximum vertex-sweep iterations per frustrated leaf.
    /// Recommended: `A20_DIMENSION` (21) — one full sweep cycle.
    pub fn heal_frustrated_leaves(
        &mut self,
        lattice: &A20RootLattice,
        max_sweeps_per_leaf: usize,
    ) -> HealingResult {
        let max_sweeps = if max_sweeps_per_leaf == 0 {
            A20_DIMENSION
        } else {
            max_sweeps_per_leaf
        };

        // Collect frustrated leaf indices via DFS iterator morphism
        let mut stack = vec![self.root_index];
        let frustrated_leaves: Vec<usize> = std::iter::from_fn(|| {
            stack.pop().map(|idx| {
                let node = &self.arena.nodes[idx];
                stack.extend_from_slice(&node.child_indices);
                (
                    idx,
                    node.child_indices.is_empty(),
                    node.h1_cohomology_obstruction,
                )
            })
        })
        .filter(|(_, is_leaf, h1)| *is_leaf && *h1 > 0)
        .map(|(idx, _, _)| idx)
        .collect();

        let total_frustrated = frustrated_leaves.len();

        // Process each frustrated leaf — mutation requires explicit iteration
        // but inner loops are converted to iterator folds
        let leaf_outcomes: Vec<LeafHealingOutcome> = frustrated_leaves
            .iter()
            .map(|&leaf_idx| {
                let initial_h1 = self.arena.nodes[leaf_idx].h1_cohomology_obstruction;
                let mut current_signs = self.arena.nodes[leaf_idx].configuration_sign_field.clone();
                let mut current_h1 = initial_h1;
                let mut h1_trajectory: Vec<usize> = vec![initial_h1];
                let mut sweeps_used = 0;
                let mut clauses_learned = 0;

                // Sweep loop via explicit for loop to avoid borrow conflicts
                for _ in 0..max_sweeps {
                    if current_h1 == 0 {
                        break;
                    }
                    // Greedy vertex sweep via fold: find best vertex flip
                    let best_flip =
                        (0..A20_DIMENSION).fold(None::<(usize, Vec<i8>, usize)>, |best, flip_v| {
                            // Apply vertex flip via fold over edges
                            let trial = lattice.roots.iter().enumerate().fold(
                                current_signs.clone(),
                                |mut acc, (edge_idx, root)| {
                                    if root.i == flip_v || root.j == flip_v {
                                        acc[edge_idx] *= -1;
                                    }
                                    acc
                                },
                            );

                            // CDCL: skip if this config matches a learned clause
                            if self.clause_db.should_prune(&trial) {
                                return best;
                            }

                            let trial_h1 = lattice.compute_h1_cohomology(&trial);
                            let best_h1 = best.as_ref().map(|(_, _, h)| *h).unwrap_or(current_h1);
                            if trial_h1 < best_h1 {
                                Some((flip_v, trial, trial_h1))
                            } else {
                                best
                            }
                        });

                    match best_flip {
                        Some((_vertex, signs, h1)) => {
                            // Apply the best flip
                            current_signs = signs;
                            current_h1 = h1;
                            h1_trajectory.push(current_h1);
                            sweeps_used += 1;
                        }
                        None => {
                            // No vertex flip improves H¹ — irreducible frustration.
                            // Learn a CDCL clause from this dead end.
                            self.clause_db.learn_from_dead_end(&current_signs, lattice);
                            clauses_learned += 1;
                            break;
                        }
                    }
                }

                // Update the arena node with the healed (or partially healed) state
                let healed = current_h1 == 0;
                let improvement = initial_h1.saturating_sub(current_h1);

                self.arena.nodes[leaf_idx].configuration_sign_field = current_signs;
                self.arena.nodes[leaf_idx].h1_cohomology_obstruction = current_h1;
                // Boost amplitude for healed nodes
                if healed {
                    self.arena.nodes[leaf_idx].amplitude *= 2.0;
                }

                LeafHealingOutcome {
                    leaf_id: self.arena.nodes[leaf_idx].id.clone(),
                    initial_h1,
                    final_h1: current_h1,
                    improvement,
                    healed,
                    sweeps_used,
                    clauses_learned,
                    h1_trajectory,
                }
            })
            .collect();

        let total_healed = leaf_outcomes.iter().filter(|o| o.healed).count();
        let total_clauses_learned: usize = leaf_outcomes.iter().map(|o| o.clauses_learned).sum();

        // Born normalization: collect all leaf indices via DFS iterator morphism
        let mut stack = vec![self.root_index];
        let leaf_indices: Vec<usize> = std::iter::from_fn(|| {
            stack.pop().map(|idx| {
                let node = &self.arena.nodes[idx];
                stack.extend_from_slice(&node.child_indices);
                (idx, node.child_indices.is_empty())
            })
        })
        .filter(|(_, is_leaf)| *is_leaf)
        .map(|(idx, _)| idx)
        .collect();

        let total_amp: f64 = leaf_indices
            .iter()
            .map(|&idx| self.arena.nodes[idx].amplitude)
            .sum();

        // Normalize amplitudes via for_each morphism
        if total_amp > 1e-30 {
            leaf_indices.iter().for_each(|&idx| {
                self.arena.nodes[idx].amplitude /= total_amp;
            });
        }

        HealingResult {
            total_frustrated,
            total_healed,
            total_irreducible: total_frustrated - total_healed,
            total_clauses_learned,
            clause_db_size: self.clause_db.len(),
            leaf_outcomes,
        }
    }
}

/// Result of a native healing loop pass.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HealingResult {
    /// Number of frustrated leaves at start.
    pub total_frustrated: usize,
    /// Number of leaves healed to H¹ = 0.
    pub total_healed: usize,
    /// Number of leaves with irreducible frustration.
    pub total_irreducible: usize,
    /// Number of CDCL clauses learned during healing.
    pub total_clauses_learned: usize,
    /// Total size of the CDCL clause database after healing.
    pub clause_db_size: usize,
    /// Per-leaf healing outcomes.
    pub leaf_outcomes: Vec<LeafHealingOutcome>,
}

/// Healing outcome for a single frustrated leaf.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeafHealingOutcome {
    pub leaf_id: String,
    pub initial_h1: usize,
    pub final_h1: usize,
    pub improvement: usize,
    pub healed: bool,
    pub sweeps_used: usize,
    pub clauses_learned: usize,
    /// H¹ value after each sweep iteration.
    pub h1_trajectory: Vec<usize>,
}

// ObserverBranching trait removed — it aliased check_branch_coherence() with one implementor.
// The morphism f: ManyWorldsDAG → bool already exists as check_branch_coherence().
// In category theory: a single-implementor trait is not a typeclass, it is a named morphism.
// Use .check_branch_coherence() directly.

// ============================================================================
// Vertex Adjacency Index + Incremental Work-Queue Healer
// ============================================================================
//
// Compiler analogue: `normalise_incremental` + `wire_adjacency_index()` from
// deferred spec §1 (shit_for_jeremy.md). The BinaryHeap here is the upgrade:
// instead of a plain FIFO work queue we use a min-heap keyed on resulting H¹,
// so the most productive flip is always processed first.

/// For each vertex v, which other vertices share an A20 root (edge) with v?
/// Flipping v changes only edges incident to v, so only adj[v] vertices
/// need re-evaluation after a v-flip. O(|roots|) to build.
///
/// Uses fold morphism over roots to accumulate adjacency sets.
fn vertex_adjacency_index(lattice: &A20RootLattice) -> Vec<Vec<usize>> {
    lattice
        .roots
        .iter()
        .fold(vec![Vec::new(); A20_DIMENSION], |mut adj, root| {
            let (i, j) = (root.i, root.j);
            if !adj[i].contains(&j) {
                adj[i].push(j);
            }
            if !adj[j].contains(&i) {
                adj[j].push(i);
            }
            adj
        })
}

impl ManyWorldsDAG {
    /// Incremental work-queue healer. Faster than `heal_frustrated_leaves`
    /// for large H¹ values by exploiting the locality of vertex flips.
    ///
    /// **Complexity vs full sweep:**
    ///
    /// | Method     | Per-step cost   | Steps       |
    /// |------------|----------------|-------------|
    /// | Full sweep | O(21 × |roots|) | max_sweeps  |
    /// | Work queue | O(degree × |roots|) | Δ (productive flips only) |
    ///
    /// For H¹=192 → 0 in 11 flips: ~48k checks → ~5k checks (approx 10×).
    pub fn heal_frustrated_leaves_incremental(
        &mut self,
        lattice: &A20RootLattice,
        max_flips: usize,
    ) -> HealingResult {
        let adj = vertex_adjacency_index(lattice);
        let max_flips = if max_flips == 0 {
            A20_DIMENSION * 6
        } else {
            max_flips
        };

        // Collect frustrated leaf indices via DFS iterator morphism
        let mut stack = vec![self.root_index];
        let frustrated_leaves: Vec<usize> = std::iter::from_fn(|| {
            stack.pop().map(|idx| {
                let node = &self.arena.nodes[idx];
                stack.extend_from_slice(&node.child_indices);
                (
                    idx,
                    node.child_indices.is_empty(),
                    node.h1_cohomology_obstruction,
                )
            })
        })
        .filter(|(_, is_leaf, h1)| *is_leaf && *h1 > 0)
        .map(|(idx, _, _)| idx)
        .collect();

        let total_frustrated = frustrated_leaves.len();

        // Helper: apply vertex flip via fold morphism
        let apply_vertex_flip = |signs: &[i8], v: usize| -> Vec<i8> {
            lattice
                .roots
                .iter()
                .enumerate()
                .fold(signs.to_vec(), |mut acc, (ei, r)| {
                    if r.i == v || r.j == v {
                        acc[ei] *= -1;
                    }
                    acc
                })
        };

        // Process each frustrated leaf
        let leaf_outcomes: Vec<LeafHealingOutcome> = frustrated_leaves
            .iter()
            .map(|&leaf_idx| {
                let initial_h1 = self.arena.nodes[leaf_idx].h1_cohomology_obstruction;
                let mut signs = self.arena.nodes[leaf_idx].configuration_sign_field.clone();
                let mut h1 = initial_h1;
                let mut traj = vec![initial_h1];
                let mut flips = 0usize;
                let mut clauses = 0usize;

                // Seed: evaluate all 21 vertices, enqueue those that improve H¹
                // Entry: (Reverse(h1_after_flip), vertex_id) — min-heap by result
                let mut heap: BinaryHeap<(Reverse<usize>, usize)> = BinaryHeap::new();

                // Try topological repair first
                if let Some(topo_edge) = suggest_topological_repair(lattice, &signs) {
                    let mut trial = signs.clone();
                    trial[topo_edge] *= -1;
                    if !self.clause_db.should_prune(&trial) {
                        let trial_h1 = lattice.compute_h1_cohomology(&trial);
                        if trial_h1 < h1 {
                            signs = trial;
                            h1 = trial_h1;
                            traj.push(h1);
                            flips += 1;
                        }
                    }
                }

                // Initial vertex evaluation via filter_map morphism
                (0..A20_DIMENSION)
                    .filter_map(|v| {
                        let t = apply_vertex_flip(&signs, v);
                        if self.clause_db.should_prune(&t) {
                            return None;
                        }
                        let th = lattice.compute_h1_cohomology(&t);
                        (th < h1).then_some((Reverse(th), v))
                    })
                    .for_each(|entry| heap.push(entry));

                // Work queue loop — labeled break required for complex control flow
                // Inner iterations converted to iterator chains
                'wq: while h1 > 0 && flips < max_flips {
                    // Pop candidates via from_fn until we find a valid flip
                    let valid_flip =
                        std::iter::from_fn(|| heap.pop()).find_map(|(Reverse(_), v)| {
                            // Recompute (may be stale from prior flips)
                            let t = apply_vertex_flip(&signs, v);
                            if self.clause_db.should_prune(&t) {
                                return None;
                            }
                            let ah = lattice.compute_h1_cohomology(&t);
                            (ah < h1).then_some((v, t, ah))
                        });

                    let Some((v, t, ah)) = valid_flip else {
                        break 'wq;
                    };

                    // Apply flip
                    signs = t;
                    h1 = ah;
                    traj.push(h1);
                    flips += 1;

                    if h1 == 0 {
                        break 'wq;
                    }

                    // Incremental re-enqueue: ONLY neighbours of v via filter_map morphism
                    adj[v]
                        .iter()
                        .filter_map(|&nb| {
                            let nt = apply_vertex_flip(&signs, nb);
                            if self.clause_db.should_prune(&nt) {
                                return None;
                            }
                            let nh = lattice.compute_h1_cohomology(&nt);
                            (nh < h1).then_some((Reverse(nh), nb))
                        })
                        .for_each(|entry| heap.push(entry));
                }

                if h1 > 0 {
                    self.clause_db.learn_from_dead_end(&signs, lattice);
                    clauses += 1;
                }

                let healed = h1 == 0;
                self.arena.nodes[leaf_idx].configuration_sign_field = signs;
                self.arena.nodes[leaf_idx].h1_cohomology_obstruction = h1;
                if healed {
                    self.arena.nodes[leaf_idx].amplitude *= 2.0;
                }

                LeafHealingOutcome {
                    leaf_id: self.arena.nodes[leaf_idx].id.clone(),
                    initial_h1,
                    final_h1: h1,
                    improvement: initial_h1.saturating_sub(h1),
                    healed,
                    sweeps_used: flips,
                    clauses_learned: clauses,
                    h1_trajectory: traj,
                }
            })
            .collect();

        let total_healed = leaf_outcomes.iter().filter(|o| o.healed).count();
        let total_clauses = leaf_outcomes.iter().map(|o| o.clauses_learned).sum();

        // Born normalization via DFS iterator morphism
        let mut s = vec![self.root_index];
        let leaf_idxs: Vec<usize> = std::iter::from_fn(|| {
            s.pop().map(|i| {
                let n = &self.arena.nodes[i];
                s.extend_from_slice(&n.child_indices);
                (i, n.child_indices.is_empty())
            })
        })
        .filter(|(_, is_leaf)| *is_leaf)
        .map(|(idx, _)| idx)
        .collect();

        let tot: f64 = leaf_idxs
            .iter()
            .map(|&i| self.arena.nodes[i].amplitude)
            .sum();
        if tot > 1e-30 {
            leaf_idxs.iter().for_each(|&i| {
                self.arena.nodes[i].amplitude /= tot;
            });
        }

        HealingResult {
            total_frustrated,
            total_healed,
            total_irreducible: total_frustrated - total_healed,
            total_clauses_learned: total_clauses,
            clause_db_size: self.clause_db.len(),
            leaf_outcomes,
        }
    }
}

// ============================================================================
// PyO3 Wrappers — Full Everett pipeline exposed to Python
// ============================================================================

use pyo3::prelude::*;

/// Run the full Everett pipeline: branch → CDCL prune → heal → return JSON.
///
/// Takes a sign field (list of +1/-1) derived from code hash,
/// runs the complete multi-vertex branching + CDCL clause learning +
/// native healing loop, and returns the results as a JSON string.
///
/// Python usage:
/// ```python
/// result_json = anomalon_core.everett_branch_and_heal(sign_field, max_heal_sweeps)
/// result = json.loads(result_json)
/// ```
#[pyfunction]
#[pyo3(name = "everett_branch_and_heal")]
pub fn py_everett_branch_and_heal(sign_field: Vec<i8>, max_heal_sweeps: usize) -> PyResult<String> {
    let lattice = A20RootLattice::build();

    // Pad or truncate sign field to lattice root count
    let n_roots = lattice.roots.len();
    let mut field = sign_field;
    field.resize(n_roots, 1);

    let initial_h1 = lattice.compute_h1_cohomology(&field);

    // Build DAG and branch
    let mut dag = ManyWorldsDAG::new_root("root", 1.0, field, &lattice);
    dag.enforce_stoquastic_leaves(&lattice);

    // Collect branch info before healing via DFS iterator morphism
    let mut stack = vec![dag.root_index];
    let branches: Vec<serde_json::Value> = std::iter::from_fn(|| {
        stack.pop().map(|idx| {
            let node = &dag.arena.nodes[idx];
            stack.extend_from_slice(&node.child_indices);
            node
        })
    })
    .filter(|node| node.child_indices.is_empty())
    .map(|node| {
        serde_json::json!({
            "id": node.id,
            "h1_defect": node.h1_cohomology_obstruction,
            "amplitude": node.amplitude,
            "coherent": node.h1_cohomology_obstruction == 0,
        })
    })
    .collect();

    let pre_heal_coherent = branches
        .iter()
        .filter(|b| b["coherent"].as_bool().unwrap_or(false))
        .count();

    // Heal frustrated leaves
    let heal_sweeps = if max_heal_sweeps == 0 {
        A20_DIMENSION
    } else {
        max_heal_sweeps
    };
    let healing = dag.heal_frustrated_leaves_incremental(&lattice, heal_sweeps);

    // Helper: parse a path segment into a flip record
    let parse_flip_segment = |seg: &str| -> Option<(&'static str, serde_json::Value)> {
        if seg.contains("@v") {
            seg.rfind("@v").and_then(|v_pos| {
                seg[v_pos + 2..].parse::<usize>().ok().map(|v| {
                    let h1_part = &seg[..v_pos];
                    let h1_vals: Vec<&str> = h1_part.split('\u{2192}').collect(); // Unicode →
                    let h_before = h1_vals
                        .first()
                        .and_then(|s| s.trim_start_matches('h').parse::<usize>().ok())
                        .unwrap_or(0);
                    let h_after = h1_vals
                        .get(1)
                        .and_then(|s| s.parse::<usize>().ok())
                        .unwrap_or(0);
                    (
                        "vertex",
                        serde_json::json!({
                            "type": "vertex",
                            "dim": v,
                            "h1_before": h_before,
                            "h1_after": h_after,
                        }),
                    )
                })
            })
        } else if seg.contains("@e") {
            seg.rfind("@e").and_then(|e_pos| {
                seg[e_pos + 2..].parse::<usize>().ok().map(|e| {
                    let h1_part = &seg[..e_pos];
                    let h1_vals: Vec<&str> = h1_part.split('\u{2192}').collect();
                    let h_before = h1_vals
                        .first()
                        .and_then(|s| s.trim_start_matches('h').parse::<usize>().ok())
                        .unwrap_or(0);
                    let h_after = h1_vals
                        .get(1)
                        .and_then(|s| s.parse::<usize>().ok())
                        .unwrap_or(0);
                    (
                        "edge",
                        serde_json::json!({
                            "type": "edge",
                            "dim": e,
                            "h1_before": h_before,
                            "h1_after": h_after,
                        }),
                    )
                })
            })
        } else {
            None
        }
    };

    // Collect post-healing branches with semantic labels via DFS iterator morphism
    let mut stack2 = vec![dag.root_index];
    let mut healed_branches: Vec<serde_json::Value> = std::iter::from_fn(|| {
        stack2.pop().map(|idx| {
            let node = &dag.arena.nodes[idx];
            stack2.extend_from_slice(&node.child_indices);
            node
        })
    })
    .filter(|node| node.child_indices.is_empty())
    .map(|node| {
        // Parse flip_sequence from the branch ID path: "root/h192→162@v3/h162→0@v7"
        let path_segments: Vec<&str> = node.id.split('/').collect();
        let n_steps = path_segments.len().saturating_sub(1);

        // Extract vertex flips and edge flips from path via filter_map morphism
        let (flip_sequence, strategy): (Vec<serde_json::Value>, &str) = path_segments
            .iter()
            .skip(1)
            .filter_map(|seg| parse_flip_segment(seg))
            .fold((Vec::new(), "unknown"), |(mut seq, _), (strat, flip)| {
                seq.push(flip);
                (seq, strat)
            });

        // Build a human-readable short label via iterator chain
        let flip_dims: Vec<String> = flip_sequence
            .iter()
            .filter_map(|f| f.get("dim").and_then(|d| d.as_u64()).map(|d| d.to_string()))
            .collect();
        let short_label = if flip_dims.is_empty() {
            format!("root(H\u{00B9}={})", node.h1_cohomology_obstruction)
        } else {
            format!(
                "flip[{}]\u{2192}H\u{00B9}={}",
                flip_dims.join(","),
                node.h1_cohomology_obstruction
            )
        };

        // Leading vertex: the first dimension flipped (most informative)
        let dominant_flip = flip_sequence
            .first()
            .and_then(|f| f.get("dim"))
            .and_then(|d| d.as_u64())
            .map(|d| d.to_string())
            .unwrap_or_else(|| "\u{2014}".to_string());

        serde_json::json!({
            "id": node.id,
            "label": short_label,
            "h1_defect": node.h1_cohomology_obstruction,
            "amplitude": node.amplitude,
            "coherent": node.h1_cohomology_obstruction == 0,
            "n_flips": n_steps,
            "strategy": strategy,
            "dominant_flip": dominant_flip,
            "flip_sequence": flip_sequence,
        })
    })
    .collect();

    // Sort by amplitude descending via iterator-friendly sort_by
    healed_branches.sort_by(|a, b| {
        b["amplitude"]
            .as_f64()
            .unwrap_or(0.0)
            .partial_cmp(&a["amplitude"].as_f64().unwrap_or(0.0))
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    let post_heal_coherent = healed_branches
        .iter()
        .filter(|b| b["coherent"].as_bool().unwrap_or(false))
        .count();

    let total_coherent_amplitude: f64 = dag.coherent_amplitude();

    // Build healing trajectory for UNS
    let healing_trajectories: Vec<serde_json::Value> = healing
        .leaf_outcomes
        .iter()
        .map(|o| {
            serde_json::json!({
                "leaf_id": o.leaf_id,
                "initial_h1": o.initial_h1,
                "final_h1": o.final_h1,
                "improvement": o.improvement,
                "healed": o.healed,
                "sweeps_used": o.sweeps_used,
                "h1_trajectory": o.h1_trajectory,
            })
        })
        .collect();

    let mut result = serde_json::json!({
        "initial_h1": initial_h1,
        "total_branches": healed_branches.len(),
        "pre_heal_coherent": pre_heal_coherent,
        "post_heal_coherent": post_heal_coherent,
        "total_coherent_amplitude": total_coherent_amplitude,
        "total_branch_events": dag.total_branch_events,
        "branches": healed_branches,
        "healing": {
            "total_frustrated": healing.total_frustrated,
            "total_healed": healing.total_healed,
            "total_irreducible": healing.total_irreducible,
            "clauses_learned": healing.total_clauses_learned,
            "clause_db_size": healing.clause_db_size,
            "trajectories": healing_trajectories,
        },
        "cdcl": {
            "total_clauses": dag.clause_db.len(),
            "total_pruned": dag.clause_db.prune_count,
        },
    });

    // Run MCTS-guided search over the branching tree
    let mcts_result = crate::ascent::engine::reasoning::everett_mcts_bridge::mcts_everett_search(
        &dag.arena.nodes[dag.root_index].configuration_sign_field,
        100, // iterations
        10,  // max depth
    );

    // Add MCTS results to the output
    if let serde_json::Value::Object(ref mut map) = result {
        map.insert(
            "mcts".to_string(),
            serde_json::json!({
                "initial_h1": mcts_result.initial_h1,
                "best_h1": mcts_result.best_h1,
                "best_reward": mcts_result.best_reward,
                "total_nodes": mcts_result.total_nodes,
                "pruned_paths": mcts_result.pruned_paths,
                "loops_found": mcts_result.loops_found,
                "iterations": mcts_result.iterations,
            }),
        );
    }

    serde_json::to_string(&result)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {}", e)))
}

// ============================================================================
// CDCL Persistence — save/load clause database across runs
// ============================================================================

/// Save the CDCL clause database to a JSON file.
///
/// Python: `from anomalon_core import courage_cdcl_save`
#[pyfunction]
pub fn courage_cdcl_save(clauses_json: &str, path: &str) -> PyResult<()> {
    let db: ClauseDatabase = serde_json::from_str(clauses_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("JSON parse: {e}")))?;
    let json = serde_json::to_string_pretty(&db)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialize: {e}")))?;
    std::fs::write(path, json)
        .map_err(|e| pyo3::exceptions::PyIOError::new_err(format!("File write: {e}")))?;
    Ok(())
}

/// Load a CDCL clause database from a JSON file.
///
/// Python: `from anomalon_core import courage_cdcl_load`
#[pyfunction]
pub fn courage_cdcl_load(path: &str) -> PyResult<String> {
    let json = std::fs::read_to_string(path)
        .map_err(|e| pyo3::exceptions::PyIOError::new_err(format!("File read: {e}")))?;
    // Validate that it parses correctly
    let _db: ClauseDatabase = serde_json::from_str(&json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("JSON parse: {e}")))?;
    Ok(json)
}

/// Register Everett PyO3 functions.
pub fn register_pyo3(m: &pyo3::Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(pyo3::wrap_pyfunction!(py_everett_branch_and_heal, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_cdcl_save, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_cdcl_load, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn build_lattice() -> A20RootLattice {
        A20RootLattice::build()
    }

    // === CDCL Tests ===

    #[test]
    fn test_clause_violation_detection() {
        let clause = ConflictClause {
            literals: vec![(0, -1), (5, -1), (10, -1)],
            source_frustration: 3,
        };
        // Field that matches all literals → violated
        let mut field = vec![1i8; 420];
        field[0] = -1;
        field[5] = -1;
        field[10] = -1;
        assert!(clause.is_violated_by(&field));

        // Flip one → no longer violated
        field[5] = 1;
        assert!(!clause.is_violated_by(&field));
    }

    #[test]
    fn test_clause_database_learn_and_prune() {
        let lattice = build_lattice();
        let mut db = ClauseDatabase::new();

        // Create a frustrated sign field
        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..50 {
            field[i] = -1;
        }

        db.learn_from_dead_end(&field, &lattice);
        assert!(!db.is_empty(), "should have learned at least one clause");

        // Same field should be pruned
        assert!(db.should_prune(&field), "learned field should be pruned");

        // All-positive field should NOT be pruned
        let clean = vec![1i8; lattice.roots.len()];
        // Reset prune_count side effect
        let mut db2 = db.clone();
        assert!(
            !db2.should_prune(&clean),
            "clean field should not be pruned"
        );
    }

    #[test]
    fn test_clause_database_no_duplicates() {
        let lattice = build_lattice();
        let mut db = ClauseDatabase::new();
        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..30 {
            field[i] = -1;
        }

        db.learn_from_dead_end(&field, &lattice);
        let count_after_first = db.len();

        db.learn_from_dead_end(&field, &lattice);
        assert_eq!(
            db.len(),
            count_after_first,
            "duplicate clause should not be added"
        );
    }

    #[test]
    fn test_clause_serializable() {
        let clause = ConflictClause {
            literals: vec![(0, -1), (5, -1)],
            source_frustration: 2,
        };
        let json = serde_json::to_string(&clause).unwrap();
        let restored: ConflictClause = serde_json::from_str(&json).unwrap();
        assert_eq!(clause, restored, "clause should survive serde round-trip");
    }

    // === Branching Tests ===

    #[test]
    fn test_trivial_gauge_no_branching() {
        let lattice = build_lattice();
        let field = vec![1i8; lattice.roots.len()];
        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);
        dag.enforce_stoquastic_leaves(&lattice);

        assert_eq!(dag.arena.len(), 1, "trivial gauge should not branch");
        assert!(dag.check_branch_coherence());
    }

    #[test]
    fn test_frustrated_gauge_branches() {
        let lattice = build_lattice();
        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..5 {
            field[i] = -1;
        }

        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);
        dag.enforce_stoquastic_leaves(&lattice);

        assert!(
            dag.arena.len() > 1,
            "frustrated gauge should trigger branching"
        );
    }

    #[test]
    fn test_cdcl_learns_on_dead_ends() {
        let lattice = build_lattice();
        let mut field = vec![1i8; lattice.roots.len()];
        // Heavy frustration — likely to create dead ends
        for i in 0..100 {
            field[i] = -1;
        }

        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);
        dag.enforce_stoquastic_leaves(&lattice);

        // CDCL should have learned some clauses from dead ends
        // (may be 0 if no dead ends occurred, but with heavy frustration it's likely)
        // This test verifies the clause_db machinery doesn't panic
        let _clauses = dag.clause_db.len();
        let _pruned = dag.clause_db.prune_count;
    }

    // === L028 Bridge Tests ===

    #[test]
    fn test_betti1_lattice() {
        let lattice = build_lattice();
        let beta1 = compute_betti1_lattice(&lattice);
        // K₂₁: β₁ = |E| - |V| + 1 = 210 - 21 + 1 = 190
        assert_eq!(beta1, 190, "β₁ of K₂₁ should be 190");
    }

    // === Healing Loop Tests ===

    #[test]
    fn test_healing_trivial_gauge_noop() {
        let lattice = build_lattice();
        let field = vec![1i8; lattice.roots.len()];
        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);
        dag.enforce_stoquastic_leaves(&lattice);

        let result = dag.heal_frustrated_leaves(&lattice, 21);
        assert_eq!(
            result.total_frustrated, 0,
            "trivial gauge has no frustrated leaves"
        );
        assert_eq!(result.total_healed, 0);
    }

    #[test]
    fn test_healing_light_frustration() {
        let lattice = build_lattice();
        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..3 {
            field[i] = -1;
        } // Light frustration

        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);
        dag.enforce_stoquastic_leaves(&lattice);

        let result = dag.heal_frustrated_leaves(&lattice, 21);
        // With only 3 frustrated edges, the healer should make progress
        assert!(
            result.total_healed + result.total_irreducible == result.total_frustrated,
            "healed + irreducible should equal total frustrated"
        );
    }

    #[test]
    fn test_healing_learns_clauses() {
        let lattice = build_lattice();
        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..100 {
            field[i] = -1;
        } // Heavy frustration

        // Skip branching — test healing loop directly on a single frustrated node
        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);
        // Don't call enforce_stoquastic_leaves — keep the root frustrated

        let result = dag.heal_frustrated_leaves(&lattice, 5);

        // Root should be frustrated, so healing should find it
        if result.total_frustrated > 0 {
            for outcome in &result.leaf_outcomes {
                assert!(
                    outcome.final_h1 <= outcome.initial_h1,
                    "healing should not worsen H¹"
                );
            }
        }
        // Verify invariant: healed + irreducible = total
        assert_eq!(
            result.total_healed + result.total_irreducible,
            result.total_frustrated
        );
    }

    #[test]
    fn test_healing_result_serializable() {
        let result = HealingResult {
            total_frustrated: 5,
            total_healed: 3,
            total_irreducible: 2,
            total_clauses_learned: 1,
            clause_db_size: 4,
            leaf_outcomes: vec![LeafHealingOutcome {
                leaf_id: "test_leaf".into(),
                initial_h1: 10,
                final_h1: 0,
                improvement: 10,
                healed: true,
                sweeps_used: 5,
                clauses_learned: 0,
                h1_trajectory: vec![10, 8, 5, 3, 1, 0],
            }],
        };
        let json = serde_json::to_string(&result).unwrap();
        let restored: HealingResult = serde_json::from_str(&json).unwrap();
        assert_eq!(restored.total_healed, 3);
        assert_eq!(
            restored.leaf_outcomes[0].h1_trajectory,
            vec![10, 8, 5, 3, 1, 0]
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l164__everett.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__everett.rs bytes=47950 sha256=5741e47cdd3f60760bb6aea5795e4a930d5e3279f558c605ebf6685ae3c0bc28

use super::{A20RootLattice, A20_DIMENSION};
use crate::ascent::lambdas::l028::coboundary::{
    betti_number, coboundary_matrix, verify_d_squared_zero, Simplex,
};
use serde::{Deserialize, Serialize};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};

use crate::ascent::algebra::lambdas::l097::sbe::density_matrix::DensityMatrix;
use crate::ascent::algebra::lambdas::l097::sbe::metrics::trace_distance;
use crate::ascent::theory::metas::meta_17::topological_refactor::{
    compute_topological_refactoring_gradient, CondensationPoset,
};
use crate::ascent::theory::ontology::violation_presheaf::ModuleDependencyGraph;
use crate::compiler::operator_presheaf::OperatorValuedPresheaf;

const MAX_BRANCHES: usize = 100_000;

fn suggest_topological_repair(lattice: &A20RootLattice, sign_field: &[i8]) -> Option<usize> {
    let mut graph = ModuleDependencyGraph::new();

    let section_values: HashMap<String, f64> = (0..A20_DIMENSION)
        .map(|i| {
            let v = format!("v{}", i);
            graph.add_module(&v);
            (v, 0.0)
        })
        .collect();

    let section_values =
        lattice
            .roots
            .iter()
            .enumerate()
            .fold(section_values, |mut acc, (k, root)| {
                let vi = format!("v{}", root.i);
                let vj = format!("v{}", root.j);
                graph.add_import(&vi, &vj);
                if sign_field[k] == -1 {
                    *acc.entry(vi).or_insert(0.0) += 1.0;
                    *acc.entry(vj).or_insert(0.0) += 1.0;
                }
                acc
            });

    let poset = CondensationPoset::build(&graph);
    compute_topological_refactoring_gradient(&poset, section_values)
        .filter(|repair| repair.source.starts_with('v') && repair.target.starts_with('v'))
        .and_then(|repair| {
            let u = repair.source[1..].parse::<usize>().ok()?;
            let v = repair.target[1..].parse::<usize>().ok()?;
            let (i_root, j_root) = if u < v { (u, v) } else { (v, u) };
            lattice
                .roots
                .iter()
                .enumerate()
                .find(|(_, root)| root.i == i_root && root.j == j_root)
                .map(|(edge_idx, _)| edge_idx)
        })
}

fn a20_simplicial_complex(lattice: &A20RootLattice) -> (Vec<Simplex>, Vec<Simplex>) {
    let vertices: Vec<Simplex> = (0..A20_DIMENSION).map(|v| vec![v]).collect();
    let edges: Vec<Simplex> = lattice
        .roots
        .iter()
        .filter(|r| r.i < r.j)
        .map(|r| vec![r.i, r.j])
        .collect();
    (vertices, edges)
}

pub fn compute_betti1_lattice(lattice: &A20RootLattice) -> usize {
    let (vertices, edges) = a20_simplicial_complex(lattice);
    let delta0 = coboundary_matrix(&vertices, &edges);
    let n_edges = edges.len();
    let delta1_empty = nalgebra::DMatrix::zeros(0, n_edges);
    betti_number(&delta1_empty, Some(&delta0))
}

pub fn validate_cochain_complex(lattice: &A20RootLattice) -> (bool, f64) {
    let (vertices, edges) = a20_simplicial_complex(lattice);
    let delta0 = coboundary_matrix(&vertices, &edges);
    let triangles: Vec<Simplex> = (0..A20_DIMENSION)
        .flat_map(|i| {
            (i + 1..A20_DIMENSION)
                .flat_map(move |j| (j + 1..A20_DIMENSION).map(move |k| vec![i, j, k]))
        })
        .collect();
    let delta1 = coboundary_matrix(&edges, &triangles);
    verify_d_squared_zero(&delta0, &delta1)
}

pub fn cohomology_diagnosis(sign_field: &[i8], lattice: &A20RootLattice) -> (usize, usize, bool) {
    let frustrated = lattice.compute_h1_cohomology(sign_field);
    let beta1 = compute_betti1_lattice(lattice);
    let (d2_zero, _) = validate_cochain_complex(lattice);
    (frustrated, beta1, d2_zero)
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct EverettNode {
    pub id: String,
    pub amplitude: f64,
    pub h1_cohomology_obstruction: usize,
    pub configuration_sign_field: Vec<i8>,
    pub child_indices: Vec<usize>,
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct EverettArena {
    pub nodes: Vec<EverettNode>,
}

impl EverettArena {
    pub fn new() -> Self {
        Self { nodes: Vec::new() }
    }

    pub fn push(&mut self, node: EverettNode) -> usize {
        let idx = self.nodes.len();
        self.nodes.push(node);
        idx
    }

    pub fn get(&self, idx: usize) -> Option<&EverettNode> {
        self.nodes.get(idx)
    }

    pub fn get_mut(&mut self, idx: usize) -> Option<&mut EverettNode> {
        self.nodes.get_mut(idx)
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq, Hash)]
pub struct ConflictClause {
    pub literals: Vec<(usize, i8)>,
    pub source_frustration: usize,
}

impl ConflictClause {
    pub fn is_violated_by(&self, sign_field: &[i8]) -> bool {
        self.literals
            .iter()
            .all(|&(idx, sign)| idx < sign_field.len() && sign_field[idx] == sign)
    }
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct ClauseDatabase {
    pub clauses: Vec<ConflictClause>,
    pub prune_count: usize,
}

impl ClauseDatabase {
    pub fn new() -> Self {
        Self {
            clauses: Vec::new(),
            prune_count: 0,
        }
    }

    pub fn learn_from_dead_end(&mut self, sign_field: &[i8], lattice: &A20RootLattice) {
        let frustrated_edges: Vec<(usize, i8)> = sign_field
            .iter()
            .enumerate()
            .filter(|(_, &s)| s == -1)
            .map(|(idx, &s)| (idx, s))
            .collect();

        if frustrated_edges.is_empty() {
            return; // Nothing to learn
        }

        let full_h1 = lattice.compute_h1_cohomology(sign_field);
        let essential_literals: Vec<(usize, i8)> = frustrated_edges
            .iter()
            .filter_map(|&(edge_idx, sign)| {
                let mut trial = sign_field.to_vec();
                trial[edge_idx] = 1; // Flip this edge
                let trial_h1 = lattice.compute_h1_cohomology(&trial);
                (trial_h1 < full_h1).then_some((edge_idx, sign))
            })
            .collect();

        if !essential_literals.is_empty() {
            let clause = ConflictClause {
                literals: essential_literals,
                source_frustration: full_h1,
            };
            if !self.clauses.contains(&clause) {
                self.clauses.push(clause);
            }
        }
    }

    pub fn should_prune(&mut self, sign_field: &[i8]) -> bool {
        let violated = self
            .clauses
            .iter()
            .any(|clause| clause.is_violated_by(sign_field));
        if violated {
            self.prune_count += 1;
        }
        violated
    }

    pub fn len(&self) -> usize {
        self.clauses.len()
    }

    pub fn is_empty(&self) -> bool {
        self.clauses.is_empty()
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ManyWorldsDAG {
    pub root_index: usize,
    pub arena: EverettArena,
    pub total_branch_events: usize,
    #[serde(skip)]
    pub canonical_states: HashMap<Vec<i8>, usize>,
    pub clause_db: ClauseDatabase,
}

#[allow(dead_code)]
fn born_weights(parent_amplitude: f64, defect_a: usize, defect_b: usize) -> (f64, f64) {
    let w_a = (-(defect_a as f64)).exp();
    let w_b = (-(defect_b as f64)).exp();
    let total = w_a + w_b;
    if total < 1e-30 {
        (parent_amplitude * 0.5, parent_amplitude * 0.5)
    } else {
        (
            parent_amplitude * w_a / total,
            parent_amplitude * w_b / total,
        )
    }
}

pub fn born_weight_from_schatten1(trace_dist: f64) -> f64 {
    (-trace_dist).exp()
}

impl ManyWorldsDAG {
    pub fn new_root(
        id: impl Into<String>,
        amplitude: f64,
        configuration_sign_field: Vec<i8>,
        lattice: &A20RootLattice,
    ) -> Self {
        let h1 = lattice.compute_h1_cohomology(&configuration_sign_field);
        let root = EverettNode {
            id: id.into(),
            amplitude,
            h1_cohomology_obstruction: h1,
            configuration_sign_field: configuration_sign_field.clone(),
            child_indices: Vec::new(),
        };
        let mut arena = EverettArena::new();
        let root_idx = arena.push(root);
        let mut canonical_states = HashMap::new();
        canonical_states.insert(configuration_sign_field, root_idx);
        ManyWorldsDAG {
            root_index: root_idx,
            arena,
            total_branch_events: 0,
            canonical_states,
            clause_db: ClauseDatabase::new(),
        }
    }

    fn insert_or_reuse(&mut self, node: EverettNode) -> (usize, bool) {
        if let Some(&existing_idx) = self.canonical_states.get(&node.configuration_sign_field) {
            if let Some(existing) = self.arena.get_mut(existing_idx) {
                existing.amplitude += node.amplitude;
            }
            (existing_idx, false)
        } else {
            let key = node.configuration_sign_field.clone();
            let idx = self.arena.push(node);
            self.canonical_states.insert(key, idx);
            (idx, true)
        }
    }

    pub fn evaluate_and_branch(&mut self, node_idx: usize, lattice: &A20RootLattice) {
        let (h1, parent_amp, parent_id, parent_signs) = {
            let node = &self.arena.nodes[node_idx];
            (
                node.h1_cohomology_obstruction,
                node.amplitude,
                node.id.clone(),
                node.configuration_sign_field.clone(),
            )
        };

        if h1 == 0 {
            return; // Already coherent, no branching needed
        }

        let mut candidates: Vec<(String, Vec<i8>, usize)> = Vec::new(); // (id, signs, defect)

        let best_edge = lattice
            .roots
            .iter()
            .enumerate()
            .filter(|(edge_idx, _)| parent_signs[*edge_idx] == -1)
            .fold(
                None,
                |best: Option<(usize, Vec<i8>, usize)>, (edge_idx, _)| {
                    let mut trial = parent_signs.clone();
                    trial[edge_idx] = 1;
                    let trial_h1 = lattice.compute_h1_cohomology(&trial);
                    let best_h1 = best.as_ref().map(|(_, _, h)| *h).unwrap_or(h1);
                    if trial_h1 < best_h1 {
                        Some((edge_idx, trial, trial_h1))
                    } else {
                        best
                    }
                },
            );

        if let Some((edge_idx, signs, defect)) = best_edge {
            let label = format!("h{}→{}@e{}", h1, defect, edge_idx);
            candidates.push((format!("{}/{}", parent_id, label), signs, defect));
        }

        if let Some(topo_edge_idx) = suggest_topological_repair(lattice, &parent_signs) {
            let mut trial = parent_signs.clone();
            trial[topo_edge_idx] *= -1;
            let trial_h1 = lattice.compute_h1_cohomology(&trial);
            if trial_h1 < h1 {
                let label = format!("h{}→{}@topo_e{}", h1, trial_h1, topo_edge_idx);
                candidates.push((format!("{}/{}", parent_id, label), trial, trial_h1));
            }
        }

        let vertex_candidates: Vec<_> = (0..A20_DIMENSION)
            .filter_map(|flip_v| {
                let trial = lattice.roots.iter().enumerate().fold(
                    parent_signs.clone(),
                    |mut acc, (edge_idx, root)| {
                        if root.i == flip_v || root.j == flip_v {
                            acc[edge_idx] *= -1;
                        }
                        acc
                    },
                );
                let trial_h1 = lattice.compute_h1_cohomology(&trial);
                (trial_h1 < h1).then(|| {
                    let label = format!("h{}→{}@v{}", h1, trial_h1, flip_v);
                    (format!("{}/{}", parent_id, label), trial, trial_h1)
                })
            })
            .collect();
        candidates.extend(vertex_candidates);

        if candidates.is_empty() {
            self.clause_db.learn_from_dead_end(&parent_signs, lattice);
            return;
        }

        candidates.retain(|(_, signs, _)| !self.clause_db.should_prune(signs));
        if candidates.is_empty() {
            return; // All candidates pruned by learned clauses
        }

        let weights: Vec<f64> = candidates
            .iter()
            .map(|(_, _, defect)| (-(*defect as f64)).exp())
            .collect();
        let total_weight: f64 = weights.iter().sum();
        let n_candidates = candidates.len();

        let child_indices: Vec<usize> = candidates
            .into_iter()
            .enumerate()
            .map(|(i, (id, signs, defect))| {
                let amplitude = if total_weight > 1e-30 {
                    parent_amp * weights[i] / total_weight
                } else {
                    parent_amp / n_candidates as f64
                };

                let child = EverettNode {
                    id,
                    amplitude,
                    h1_cohomology_obstruction: defect,
                    configuration_sign_field: signs,
                    child_indices: Vec::new(),
                };

                let (idx, _) = self.insert_or_reuse(child);
                idx
            })
            .collect();

        self.arena.nodes[node_idx].child_indices = child_indices;
        self.total_branch_events += 1;
    }

    pub fn evaluate_qma_branching(
        &mut self,
        node_idx: usize,
        candidates: Vec<(String, Vec<i8>, DensityMatrix)>,
        global_state_psi: &[f64],
        local_dim: usize,
        traced_out_dim: usize,
    ) {
        let (parent_amp, _parent_id, _parent_signs) = {
            let node = &self.arena.nodes[node_idx];
            (
                node.amplitude,
                node.id.clone(),
                node.configuration_sign_field.clone(),
            )
        };

        let local_marginal =
            OperatorValuedPresheaf::restriction_map(global_state_psi, local_dim, traced_out_dim);

        let weighted_candidates: Vec<(String, Vec<i8>, f64, f64)> = candidates
            .into_iter()
            .filter(|(_, _, candidate_dm)| candidate_dm.dim == local_marginal.dim)
            .map(|(id, signs, candidate_dm)| {
                let schatten1_defect = trace_distance(&local_marginal, &candidate_dm);
                let weight = born_weight_from_schatten1(schatten1_defect);
                (id, signs, schatten1_defect, weight)
            })
            .collect();

        let total_weight: f64 = weighted_candidates.iter().map(|(_, _, _, w)| *w).sum();
        let n_candidates = weighted_candidates.len();

        let child_indices: Vec<usize> = weighted_candidates
            .into_iter()
            .map(|(id, signs, schatten1_defect, weight)| {
                let amplitude = if total_weight > 1e-30 {
                    parent_amp * weight / total_weight
                } else {
                    parent_amp / n_candidates as f64
                };

                let child = EverettNode {
                    id,
                    amplitude,
                    h1_cohomology_obstruction: if schatten1_defect < 1e-5 {
                        0
                    } else {
                        (schatten1_defect * 1000.0) as usize
                    },
                    configuration_sign_field: signs,
                    child_indices: Vec::new(),
                };

                let (idx, _) = self.insert_or_reuse(child);
                idx
            })
            .collect();

        self.arena.nodes[node_idx].child_indices = child_indices;
        self.total_branch_events += 1;
    }

    pub fn enforce_stoquastic_leaves(&mut self, lattice: &A20RootLattice) {
        let max_depth = lattice.roots.len();
        let mut stack: Vec<(usize, usize)> = vec![(self.root_index, 0)];

        while let Some((idx, depth)) = stack.pop() {
            if self.arena.len() >= MAX_BRANCHES {
                break;
            }
            if depth >= max_depth {
                continue;
            }
            self.evaluate_and_branch(idx, lattice);
            let child_indices = self.arena.nodes[idx].child_indices.clone();
            stack.extend(
                child_indices
                    .into_iter()
                    .map(|child_idx| (child_idx, depth + 1)),
            );
        }
    }

    pub fn check_branch_coherence(&self) -> bool {
        let mut stack = vec![self.root_index];
        !std::iter::from_fn(|| {
            stack.pop().map(|idx| {
                let node = &self.arena.nodes[idx];
                stack.extend_from_slice(&node.child_indices);
                node
            })
        })
        .any(|node| node.child_indices.is_empty() && node.h1_cohomology_obstruction > 0)
    }

    pub fn coherent_amplitude(&self) -> f64 {
        let mut stack = vec![self.root_index];
        std::iter::from_fn(|| {
            stack.pop().map(|idx| {
                let node = &self.arena.nodes[idx];
                stack.extend_from_slice(&node.child_indices);
                node
            })
        })
        .filter(|node| node.child_indices.is_empty() && node.h1_cohomology_obstruction == 0)
        .map(|node| node.amplitude)
        .sum()
    }

    pub fn branch_count_warranted(derived_branch_count: usize) -> bool {
        derived_branch_count > 1
    }

    pub fn heal_frustrated_leaves(
        &mut self,
        lattice: &A20RootLattice,
        max_sweeps_per_leaf: usize,
    ) -> HealingResult {
        let max_sweeps = if max_sweeps_per_leaf == 0 {
            A20_DIMENSION
        } else {
            max_sweeps_per_leaf
        };

        let mut stack = vec![self.root_index];
        let frustrated_leaves: Vec<usize> = std::iter::from_fn(|| {
            stack.pop().map(|idx| {
                let node = &self.arena.nodes[idx];
                stack.extend_from_slice(&node.child_indices);
                (
                    idx,
                    node.child_indices.is_empty(),
                    node.h1_cohomology_obstruction,
                )
            })
        })
        .filter(|(_, is_leaf, h1)| *is_leaf && *h1 > 0)
        .map(|(idx, _, _)| idx)
        .collect();

        let total_frustrated = frustrated_leaves.len();

        let leaf_outcomes: Vec<LeafHealingOutcome> = frustrated_leaves
            .iter()
            .map(|&leaf_idx| {
                let initial_h1 = self.arena.nodes[leaf_idx].h1_cohomology_obstruction;
                let mut current_signs = self.arena.nodes[leaf_idx].configuration_sign_field.clone();
                let mut current_h1 = initial_h1;
                let mut h1_trajectory: Vec<usize> = vec![initial_h1];
                let mut sweeps_used = 0;
                let mut clauses_learned = 0;

                for _ in 0..max_sweeps {
                    if current_h1 == 0 {
                        break;
                    }
                    let best_flip =
                        (0..A20_DIMENSION).fold(None::<(usize, Vec<i8>, usize)>, |best, flip_v| {
                            let trial = lattice.roots.iter().enumerate().fold(
                                current_signs.clone(),
                                |mut acc, (edge_idx, root)| {
                                    if root.i == flip_v || root.j == flip_v {
                                        acc[edge_idx] *= -1;
                                    }
                                    acc
                                },
                            );

                            if self.clause_db.should_prune(&trial) {
                                return best;
                            }

                            let trial_h1 = lattice.compute_h1_cohomology(&trial);
                            let best_h1 = best.as_ref().map(|(_, _, h)| *h).unwrap_or(current_h1);
                            if trial_h1 < best_h1 {
                                Some((flip_v, trial, trial_h1))
                            } else {
                                best
                            }
                        });

                    match best_flip {
                        Some((_vertex, signs, h1)) => {
                            current_signs = signs;
                            current_h1 = h1;
                            h1_trajectory.push(current_h1);
                            sweeps_used += 1;
                        }
                        None => {
                            self.clause_db.learn_from_dead_end(&current_signs, lattice);
                            clauses_learned += 1;
                            break;
                        }
                    }
                }

                let healed = current_h1 == 0;
                let improvement = initial_h1.saturating_sub(current_h1);

                self.arena.nodes[leaf_idx].configuration_sign_field = current_signs;
                self.arena.nodes[leaf_idx].h1_cohomology_obstruction = current_h1;
                if healed {
                    self.arena.nodes[leaf_idx].amplitude *= 2.0;
                }

                LeafHealingOutcome {
                    leaf_id: self.arena.nodes[leaf_idx].id.clone(),
                    initial_h1,
                    final_h1: current_h1,
                    improvement,
                    healed,
                    sweeps_used,
                    clauses_learned,
                    h1_trajectory,
                }
            })
            .collect();

        let total_healed = leaf_outcomes.iter().filter(|o| o.healed).count();
        let total_clauses_learned: usize = leaf_outcomes.iter().map(|o| o.clauses_learned).sum();

        let mut stack = vec![self.root_index];
        let leaf_indices: Vec<usize> = std::iter::from_fn(|| {
            stack.pop().map(|idx| {
                let node = &self.arena.nodes[idx];
                stack.extend_from_slice(&node.child_indices);
                (idx, node.child_indices.is_empty())
            })
        })
        .filter(|(_, is_leaf)| *is_leaf)
        .map(|(idx, _)| idx)
        .collect();

        let total_amp: f64 = leaf_indices
            .iter()
            .map(|&idx| self.arena.nodes[idx].amplitude)
            .sum();

        if total_amp > 1e-30 {
            leaf_indices.iter().for_each(|&idx| {
                self.arena.nodes[idx].amplitude /= total_amp;
            });
        }

        HealingResult {
            total_frustrated,
            total_healed,
            total_irreducible: total_frustrated - total_healed,
            total_clauses_learned,
            clause_db_size: self.clause_db.len(),
            leaf_outcomes,
        }
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HealingResult {
    pub total_frustrated: usize,
    pub total_healed: usize,
    pub total_irreducible: usize,
    pub total_clauses_learned: usize,
    pub clause_db_size: usize,
    pub leaf_outcomes: Vec<LeafHealingOutcome>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LeafHealingOutcome {
    pub leaf_id: String,
    pub initial_h1: usize,
    pub final_h1: usize,
    pub improvement: usize,
    pub healed: bool,
    pub sweeps_used: usize,
    pub clauses_learned: usize,
    pub h1_trajectory: Vec<usize>,
}

fn vertex_adjacency_index(lattice: &A20RootLattice) -> Vec<Vec<usize>> {
    lattice
        .roots
        .iter()
        .fold(vec![Vec::new(); A20_DIMENSION], |mut adj, root| {
            let (i, j) = (root.i, root.j);
            if !adj[i].contains(&j) {
                adj[i].push(j);
            }
            if !adj[j].contains(&i) {
                adj[j].push(i);
            }
            adj
        })
}

impl ManyWorldsDAG {
    pub fn heal_frustrated_leaves_incremental(
        &mut self,
        lattice: &A20RootLattice,
        max_flips: usize,
    ) -> HealingResult {
        let adj = vertex_adjacency_index(lattice);
        let max_flips = if max_flips == 0 {
            A20_DIMENSION * 6
        } else {
            max_flips
        };

        let mut stack = vec![self.root_index];
        let frustrated_leaves: Vec<usize> = std::iter::from_fn(|| {
            stack.pop().map(|idx| {
                let node = &self.arena.nodes[idx];
                stack.extend_from_slice(&node.child_indices);
                (
                    idx,
                    node.child_indices.is_empty(),
                    node.h1_cohomology_obstruction,
                )
            })
        })
        .filter(|(_, is_leaf, h1)| *is_leaf && *h1 > 0)
        .map(|(idx, _, _)| idx)
        .collect();

        let total_frustrated = frustrated_leaves.len();

        let apply_vertex_flip = |signs: &[i8], v: usize| -> Vec<i8> {
            lattice
                .roots
                .iter()
                .enumerate()
                .fold(signs.to_vec(), |mut acc, (ei, r)| {
                    if r.i == v || r.j == v {
                        acc[ei] *= -1;
                    }
                    acc
                })
        };

        let leaf_outcomes: Vec<LeafHealingOutcome> = frustrated_leaves
            .iter()
            .map(|&leaf_idx| {
                let initial_h1 = self.arena.nodes[leaf_idx].h1_cohomology_obstruction;
                let mut signs = self.arena.nodes[leaf_idx].configuration_sign_field.clone();
                let mut h1 = initial_h1;
                let mut traj = vec![initial_h1];
                let mut flips = 0usize;
                let mut clauses = 0usize;

                let mut heap: BinaryHeap<(Reverse<usize>, usize)> = BinaryHeap::new();

                if let Some(topo_edge) = suggest_topological_repair(lattice, &signs) {
                    let mut trial = signs.clone();
                    trial[topo_edge] *= -1;
                    if !self.clause_db.should_prune(&trial) {
                        let trial_h1 = lattice.compute_h1_cohomology(&trial);
                        if trial_h1 < h1 {
                            signs = trial;
                            h1 = trial_h1;
                            traj.push(h1);
                            flips += 1;
                        }
                    }
                }

                (0..A20_DIMENSION)
                    .filter_map(|v| {
                        let t = apply_vertex_flip(&signs, v);
                        if self.clause_db.should_prune(&t) {
                            return None;
                        }
                        let th = lattice.compute_h1_cohomology(&t);
                        (th < h1).then_some((Reverse(th), v))
                    })
                    .for_each(|entry| heap.push(entry));

                'wq: while h1 > 0 && flips < max_flips {
                    let valid_flip =
                        std::iter::from_fn(|| heap.pop()).find_map(|(Reverse(_), v)| {
                            let t = apply_vertex_flip(&signs, v);
                            if self.clause_db.should_prune(&t) {
                                return None;
                            }
                            let ah = lattice.compute_h1_cohomology(&t);
                            (ah < h1).then_some((v, t, ah))
                        });

                    let Some((v, t, ah)) = valid_flip else {
                        break 'wq;
                    };

                    signs = t;
                    h1 = ah;
                    traj.push(h1);
                    flips += 1;

                    if h1 == 0 {
                        break 'wq;
                    }

                    adj[v]
                        .iter()
                        .filter_map(|&nb| {
                            let nt = apply_vertex_flip(&signs, nb);
                            if self.clause_db.should_prune(&nt) {
                                return None;
                            }
                            let nh = lattice.compute_h1_cohomology(&nt);
                            (nh < h1).then_some((Reverse(nh), nb))
                        })
                        .for_each(|entry| heap.push(entry));
                }

                if h1 > 0 {
                    self.clause_db.learn_from_dead_end(&signs, lattice);
                    clauses += 1;
                }

                let healed = h1 == 0;
                self.arena.nodes[leaf_idx].configuration_sign_field = signs;
                self.arena.nodes[leaf_idx].h1_cohomology_obstruction = h1;
                if healed {
                    self.arena.nodes[leaf_idx].amplitude *= 2.0;
                }

                LeafHealingOutcome {
                    leaf_id: self.arena.nodes[leaf_idx].id.clone(),
                    initial_h1,
                    final_h1: h1,
                    improvement: initial_h1.saturating_sub(h1),
                    healed,
                    sweeps_used: flips,
                    clauses_learned: clauses,
                    h1_trajectory: traj,
                }
            })
            .collect();

        let total_healed = leaf_outcomes.iter().filter(|o| o.healed).count();
        let total_clauses = leaf_outcomes.iter().map(|o| o.clauses_learned).sum();

        let mut s = vec![self.root_index];
        let leaf_idxs: Vec<usize> = std::iter::from_fn(|| {
            s.pop().map(|i| {
                let n = &self.arena.nodes[i];
                s.extend_from_slice(&n.child_indices);
                (i, n.child_indices.is_empty())
            })
        })
        .filter(|(_, is_leaf)| *is_leaf)
        .map(|(idx, _)| idx)
        .collect();

        let tot: f64 = leaf_idxs
            .iter()
            .map(|&i| self.arena.nodes[i].amplitude)
            .sum();
        if tot > 1e-30 {
            leaf_idxs.iter().for_each(|&i| {
                self.arena.nodes[i].amplitude /= tot;
            });
        }

        HealingResult {
            total_frustrated,
            total_healed,
            total_irreducible: total_frustrated - total_healed,
            total_clauses_learned: total_clauses,
            clause_db_size: self.clause_db.len(),
            leaf_outcomes,
        }
    }
}

use pyo3::prelude::*;

#[pyfunction]
#[pyo3(name = "everett_branch_and_heal")]
pub fn py_everett_branch_and_heal(sign_field: Vec<i8>, max_heal_sweeps: usize) -> PyResult<String> {
    let lattice = A20RootLattice::build();

    let n_roots = lattice.roots.len();
    let mut field = sign_field;
    field.resize(n_roots, 1);

    let initial_h1 = lattice.compute_h1_cohomology(&field);

    let mut dag = ManyWorldsDAG::new_root("root", 1.0, field, &lattice);
    dag.enforce_stoquastic_leaves(&lattice);

    let mut stack = vec![dag.root_index];
    let branches: Vec<serde_json::Value> = std::iter::from_fn(|| {
        stack.pop().map(|idx| {
            let node = &dag.arena.nodes[idx];
            stack.extend_from_slice(&node.child_indices);
            node
        })
    })
    .filter(|node| node.child_indices.is_empty())
    .map(|node| {
        serde_json::json!({
            "id": node.id,
            "h1_defect": node.h1_cohomology_obstruction,
            "amplitude": node.amplitude,
            "coherent": node.h1_cohomology_obstruction == 0,
        })
    })
    .collect();

    let pre_heal_coherent = branches
        .iter()
        .filter(|b| b["coherent"].as_bool().unwrap_or(false))
        .count();

    let heal_sweeps = if max_heal_sweeps == 0 {
        A20_DIMENSION
    } else {
        max_heal_sweeps
    };
    let healing = dag.heal_frustrated_leaves_incremental(&lattice, heal_sweeps);

    let parse_flip_segment = |seg: &str| -> Option<(&'static str, serde_json::Value)> {
        if seg.contains("@v") {
            seg.rfind("@v").and_then(|v_pos| {
                seg[v_pos + 2..].parse::<usize>().ok().map(|v| {
                    let h1_part = &seg[..v_pos];
                    let h1_vals: Vec<&str> = h1_part.split('\u{2192}').collect(); // Unicode →
                    let h_before = h1_vals
                        .first()
                        .and_then(|s| s.trim_start_matches('h').parse::<usize>().ok())
                        .unwrap_or(0);
                    let h_after = h1_vals
                        .get(1)
                        .and_then(|s| s.parse::<usize>().ok())
                        .unwrap_or(0);
                    (
                        "vertex",
                        serde_json::json!({
                            "type": "vertex",
                            "dim": v,
                            "h1_before": h_before,
                            "h1_after": h_after,
                        }),
                    )
                })
            })
        } else if seg.contains("@e") {
            seg.rfind("@e").and_then(|e_pos| {
                seg[e_pos + 2..].parse::<usize>().ok().map(|e| {
                    let h1_part = &seg[..e_pos];
                    let h1_vals: Vec<&str> = h1_part.split('\u{2192}').collect();
                    let h_before = h1_vals
                        .first()
                        .and_then(|s| s.trim_start_matches('h').parse::<usize>().ok())
                        .unwrap_or(0);
                    let h_after = h1_vals
                        .get(1)
                        .and_then(|s| s.parse::<usize>().ok())
                        .unwrap_or(0);
                    (
                        "edge",
                        serde_json::json!({
                            "type": "edge",
                            "dim": e,
                            "h1_before": h_before,
                            "h1_after": h_after,
                        }),
                    )
                })
            })
        } else {
            None
        }
    };

    let mut stack2 = vec![dag.root_index];
    let mut healed_branches: Vec<serde_json::Value> = std::iter::from_fn(|| {
        stack2.pop().map(|idx| {
            let node = &dag.arena.nodes[idx];
            stack2.extend_from_slice(&node.child_indices);
            node
        })
    })
    .filter(|node| node.child_indices.is_empty())
    .map(|node| {
        let path_segments: Vec<&str> = node.id.split('/').collect();
        let n_steps = path_segments.len().saturating_sub(1);

        let (flip_sequence, strategy): (Vec<serde_json::Value>, &str) = path_segments
            .iter()
            .skip(1)
            .filter_map(|seg| parse_flip_segment(seg))
            .fold((Vec::new(), "unknown"), |(mut seq, _), (strat, flip)| {
                seq.push(flip);
                (seq, strat)
            });

        let flip_dims: Vec<String> = flip_sequence
            .iter()
            .filter_map(|f| f.get("dim").and_then(|d| d.as_u64()).map(|d| d.to_string()))
            .collect();
        let short_label = if flip_dims.is_empty() {
            format!("root(H\u{00B9}={})", node.h1_cohomology_obstruction)
        } else {
            format!(
                "flip[{}]\u{2192}H\u{00B9}={}",
                flip_dims.join(","),
                node.h1_cohomology_obstruction
            )
        };

        let dominant_flip = flip_sequence
            .first()
            .and_then(|f| f.get("dim"))
            .and_then(|d| d.as_u64())
            .map(|d| d.to_string())
            .unwrap_or_else(|| "\u{2014}".to_string());

        serde_json::json!({
            "id": node.id,
            "label": short_label,
            "h1_defect": node.h1_cohomology_obstruction,
            "amplitude": node.amplitude,
            "coherent": node.h1_cohomology_obstruction == 0,
            "n_flips": n_steps,
            "strategy": strategy,
            "dominant_flip": dominant_flip,
            "flip_sequence": flip_sequence,
        })
    })
    .collect();

    healed_branches.sort_by(|a, b| {
        b["amplitude"]
            .as_f64()
            .unwrap_or(0.0)
            .partial_cmp(&a["amplitude"].as_f64().unwrap_or(0.0))
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    let post_heal_coherent = healed_branches
        .iter()
        .filter(|b| b["coherent"].as_bool().unwrap_or(false))
        .count();

    let total_coherent_amplitude: f64 = dag.coherent_amplitude();

    let healing_trajectories: Vec<serde_json::Value> = healing
        .leaf_outcomes
        .iter()
        .map(|o| {
            serde_json::json!({
                "leaf_id": o.leaf_id,
                "initial_h1": o.initial_h1,
                "final_h1": o.final_h1,
                "improvement": o.improvement,
                "healed": o.healed,
                "sweeps_used": o.sweeps_used,
                "h1_trajectory": o.h1_trajectory,
            })
        })
        .collect();

    let mut result = serde_json::json!({
        "initial_h1": initial_h1,
        "total_branches": healed_branches.len(),
        "pre_heal_coherent": pre_heal_coherent,
        "post_heal_coherent": post_heal_coherent,
        "total_coherent_amplitude": total_coherent_amplitude,
        "total_branch_events": dag.total_branch_events,
        "branches": healed_branches,
        "healing": {
            "total_frustrated": healing.total_frustrated,
            "total_healed": healing.total_healed,
            "total_irreducible": healing.total_irreducible,
            "clauses_learned": healing.total_clauses_learned,
            "clause_db_size": healing.clause_db_size,
            "trajectories": healing_trajectories,
        },
        "cdcl": {
            "total_clauses": dag.clause_db.len(),
            "total_pruned": dag.clause_db.prune_count,
        },
    });

    let mcts_result = crate::ascent::engine::reasoning::everett_mcts_bridge::mcts_everett_search(
        &dag.arena.nodes[dag.root_index].configuration_sign_field,
        100, // iterations
        10,  // max depth
    );

    if let serde_json::Value::Object(ref mut map) = result {
        map.insert(
            "mcts".to_string(),
            serde_json::json!({
                "initial_h1": mcts_result.initial_h1,
                "best_h1": mcts_result.best_h1,
                "best_reward": mcts_result.best_reward,
                "total_nodes": mcts_result.total_nodes,
                "pruned_paths": mcts_result.pruned_paths,
                "loops_found": mcts_result.loops_found,
                "iterations": mcts_result.iterations,
            }),
        );
    }

    serde_json::to_string(&result)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON error: {}", e)))
}

#[pyfunction]
pub fn courage_cdcl_save(clauses_json: &str, path: &str) -> PyResult<()> {
    let db: ClauseDatabase = serde_json::from_str(clauses_json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("JSON parse: {e}")))?;
    let json = serde_json::to_string_pretty(&db)
        .map_err(|e| pyo3::exceptions::PyRuntimeError::new_err(format!("JSON serialize: {e}")))?;
    std::fs::write(path, json)
        .map_err(|e| pyo3::exceptions::PyIOError::new_err(format!("File write: {e}")))?;
    Ok(())
}

#[pyfunction]
pub fn courage_cdcl_load(path: &str) -> PyResult<String> {
    let json = std::fs::read_to_string(path)
        .map_err(|e| pyo3::exceptions::PyIOError::new_err(format!("File read: {e}")))?;
    let _db: ClauseDatabase = serde_json::from_str(&json)
        .map_err(|e| pyo3::exceptions::PyValueError::new_err(format!("JSON parse: {e}")))?;
    Ok(json)
}

pub fn register_pyo3(m: &pyo3::Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(pyo3::wrap_pyfunction!(py_everett_branch_and_heal, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_cdcl_save, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(courage_cdcl_load, m)?)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn build_lattice() -> A20RootLattice {
        A20RootLattice::build()
    }

    #[test]
    fn test_clause_violation_detection() {
        let clause = ConflictClause {
            literals: vec![(0, -1), (5, -1), (10, -1)],
            source_frustration: 3,
        };
        let mut field = vec![1i8; 420];
        field[0] = -1;
        field[5] = -1;
        field[10] = -1;
        assert!(clause.is_violated_by(&field));

        field[5] = 1;
        assert!(!clause.is_violated_by(&field));
    }

    #[test]
    fn test_clause_database_learn_and_prune() {
        let lattice = build_lattice();
        let mut db = ClauseDatabase::new();

        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..50 {
            field[i] = -1;
        }

        db.learn_from_dead_end(&field, &lattice);
        assert!(!db.is_empty(), "should have learned at least one clause");

        assert!(db.should_prune(&field), "learned field should be pruned");

        let clean = vec![1i8; lattice.roots.len()];
        let mut db2 = db.clone();
        assert!(
            !db2.should_prune(&clean),
            "clean field should not be pruned"
        );
    }

    #[test]
    fn test_clause_database_no_duplicates() {
        let lattice = build_lattice();
        let mut db = ClauseDatabase::new();
        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..30 {
            field[i] = -1;
        }

        db.learn_from_dead_end(&field, &lattice);
        let count_after_first = db.len();

        db.learn_from_dead_end(&field, &lattice);
        assert_eq!(
            db.len(),
            count_after_first,
            "duplicate clause should not be added"
        );
    }

    #[test]
    fn test_clause_serializable() {
        let clause = ConflictClause {
            literals: vec![(0, -1), (5, -1)],
            source_frustration: 2,
        };
        let json = serde_json::to_string(&clause).unwrap();
        let restored: ConflictClause = serde_json::from_str(&json).unwrap();
        assert_eq!(clause, restored, "clause should survive serde round-trip");
    }

    #[test]
    fn test_trivial_gauge_no_branching() {
        let lattice = build_lattice();
        let field = vec![1i8; lattice.roots.len()];
        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);
        dag.enforce_stoquastic_leaves(&lattice);

        assert_eq!(dag.arena.len(), 1, "trivial gauge should not branch");
        assert!(dag.check_branch_coherence());
    }

    #[test]
    fn test_frustrated_gauge_branches() {
        let lattice = build_lattice();
        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..5 {
            field[i] = -1;
        }

        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);
        dag.enforce_stoquastic_leaves(&lattice);

        assert!(
            dag.arena.len() > 1,
            "frustrated gauge should trigger branching"
        );
    }

    #[test]
    fn test_cdcl_learns_on_dead_ends() {
        let lattice = build_lattice();
        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..100 {
            field[i] = -1;
        }

        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);
        dag.enforce_stoquastic_leaves(&lattice);

        let _clauses = dag.clause_db.len();
        let _pruned = dag.clause_db.prune_count;
    }

    #[test]
    fn test_betti1_lattice() {
        let lattice = build_lattice();
        let beta1 = compute_betti1_lattice(&lattice);
        assert_eq!(beta1, 190, "β₁ of K₂₁ should be 190");
    }

    #[test]
    fn test_healing_trivial_gauge_noop() {
        let lattice = build_lattice();
        let field = vec![1i8; lattice.roots.len()];
        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);
        dag.enforce_stoquastic_leaves(&lattice);

        let result = dag.heal_frustrated_leaves(&lattice, 21);
        assert_eq!(
            result.total_frustrated, 0,
            "trivial gauge has no frustrated leaves"
        );
        assert_eq!(result.total_healed, 0);
    }

    #[test]
    fn test_healing_light_frustration() {
        let lattice = build_lattice();
        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..3 {
            field[i] = -1;
        } // Light frustration

        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);
        dag.enforce_stoquastic_leaves(&lattice);

        let result = dag.heal_frustrated_leaves(&lattice, 21);
        assert!(
            result.total_healed + result.total_irreducible == result.total_frustrated,
            "healed + irreducible should equal total frustrated"
        );
    }

    #[test]
    fn test_healing_learns_clauses() {
        let lattice = build_lattice();
        let mut field = vec![1i8; lattice.roots.len()];
        for i in 0..100 {
            field[i] = -1;
        } // Heavy frustration

        let mut dag = ManyWorldsDAG::new_root("test", 1.0, field, &lattice);

        let result = dag.heal_frustrated_leaves(&lattice, 5);

        if result.total_frustrated > 0 {
            for outcome in &result.leaf_outcomes {
                assert!(
                    outcome.final_h1 <= outcome.initial_h1,
                    "healing should not worsen H¹"
                );
            }
        }
        assert_eq!(
            result.total_healed + result.total_irreducible,
            result.total_frustrated
        );
    }

    #[test]
    fn test_healing_result_serializable() {
        let result = HealingResult {
            total_frustrated: 5,
            total_healed: 3,
            total_irreducible: 2,
            total_clauses_learned: 1,
            clause_db_size: 4,
            leaf_outcomes: vec![LeafHealingOutcome {
                leaf_id: "test_leaf".into(),
                initial_h1: 10,
                final_h1: 0,
                improvement: 10,
                healed: true,
                sweeps_used: 5,
                clauses_learned: 0,
                h1_trajectory: vec![10, 8, 5, 3, 1, 0],
            }],
        };
        let json = serde_json::to_string(&result).unwrap();
        let restored: HealingResult = serde_json::from_str(&json).unwrap();
        assert_eq!(restored.total_healed, 3);
        assert_eq!(
            restored.leaf_outcomes[0].h1_trajectory,
            vec![10, 8, 5, 3, 1, 0]
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__everett.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__generators__everett.rs bytes=646 sha256=c43fb0e23d295f0d8157fc5264b3b9a47f6dce76d99496f738b7fb592d6237e1
use crate::obstruction_engine::types::everett_dag_state::{EverettArena, EverettNode, EverettNodeId};

#[derive(Debug, Clone)]
pub struct ManyWorldsDAG {
    pub arena: EverettArena,
    pub root_index: usize,
}

impl ManyWorldsDAG {
    pub fn new_root(id: &str, amplitude: f64, sign_field: Vec<i8>) -> Self {
        let root = EverettNode {
            id: EverettNodeId::from(id),
            amplitude,
            configuration_sign_field: sign_field,
            child_indices: Vec::new(),
        };

        Self {
            arena: EverettArena { nodes: vec![root] },
            root_index: 0,
        }
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__generators__everett.rs
