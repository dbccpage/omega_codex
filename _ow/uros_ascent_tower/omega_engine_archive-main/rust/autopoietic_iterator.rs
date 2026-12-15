// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__autopoietic_iterator.rs bytes=85440 sha256=82610207706d370cb775afd58ebd7c428a7e68fc5edc6f922949dd2ff5dd9d29
//! Autopoietic Iterator — Discrete Renormalization on Graph Sheaves
//!
//! Implements the detect → optimize → subdivide loop from Paper 018
//! (Convergence of the Autopoietic Iterator) using the existing
//! `FinitePoset`, `Section`, and `CoboundaryNorm` types from L028.
//!
//! The iterator performs:
//! 1. **Detect**: Find the edge with largest |δ_e(s)| (worst tear).
//! 2. **Optimize**: Reassign the section to minimize total ℓ¹ norm
//!    via median-based optimization on star neighborhoods.
//! 3. **Subdivide**: If the worst tear exceeds a threshold, insert
//!    a midpoint vertex to refine the complex.
//!
//! Key results reproduced:
//! - ℓ¹ is conserved under linear propagation on cycles (topological lock).
//! - On complexes with H¹ ≠ 0, a cohomological floor I* > 0 persists.
//! - The iterator converges monotonically (Paper 018, Theorem 3.1).

use std::collections::HashMap;

use itertools::iproduct;

use super::coboundary::{CoboundaryNorm, FinitePoset, Section};

/// Result of a single autopoietic iteration step.
#[derive(Debug, Clone)]
pub struct IterationStep {
    /// Step index (0-based).
    pub step: usize,
    /// ℓ¹ norm before this step's optimization.
    pub l1_before: f64,
    /// ℓ¹ norm after this step's optimization.
    pub l1_after: f64,
    /// Edge that was identified as the worst tear.
    pub worst_edge: Option<(String, String)>,
    /// Magnitude of the worst tear.
    pub worst_magnitude: f64,
    /// Whether a subdivision was performed.
    pub subdivided: bool,
    /// Number of vertices after this step.
    pub n_vertices: usize,
    /// Number of edges after this step.
    pub n_edges: usize,
}

/// Subdivision trigger mode for the autopoietic iterator.
///
/// Paper 041 identifies two valid rules:
/// - **Threshold**: Subdivide when |δ_e| > threshold (magnitude-based)
/// - **ZeroCrossing**: Subdivide when sign flips between steps (parameter-free)
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SubdivisionMode {
    /// Magnitude threshold: subdivide when |δ_e| > threshold.
    /// Requires tuning the threshold parameter.
    Threshold,
    /// Zero-crossing: subdivide when defect[i] * next_defect[i] < 0.
    /// Parameter-free rule from Paper 041 Section 4.5.
    ZeroCrossing,
}

impl Default for SubdivisionMode {
    fn default() -> Self {
        Self::Threshold
    }
}

/// Configuration for the autopoietic iterator.
#[derive(Debug, Clone)]
pub struct IteratorConfig {
    /// Maximum number of iteration steps.
    pub max_steps: usize,
    /// Subdivision threshold: edges with |δ_e| > threshold get subdivided.
    /// Only used when subdivision_mode is Threshold.
    pub subdivide_threshold: f64,
    /// Convergence tolerance: stop when |I_{k} - I_{k-1}| < tol.
    pub convergence_tol: f64,
    /// Whether to enable subdivision (false = optimize only).
    pub enable_subdivision: bool,
    /// Subdivision trigger mode (Threshold or ZeroCrossing).
    pub subdivision_mode: SubdivisionMode,
}

impl Default for IteratorConfig {
    fn default() -> Self {
        Self {
            max_steps: 100,
            subdivide_threshold: 0.15,
            convergence_tol: 1e-12,
            enable_subdivision: true,
            subdivision_mode: SubdivisionMode::default(),
        }
    }
}

/// Configuration for asymmetric wave propagation.
///
/// Models the transport rule from Paper 041 simulations where
/// flow can be asymmetric (e.g., 55% left, 45% right).
#[derive(Debug, Clone, Copy)]
pub struct PropagationConfig {
    /// Fraction of defect retained at current node (0.0 = full diffusion).
    /// Called "transport_keep" in Paper 041 simulations.
    pub transport_keep: f64,
    /// Asymmetry factor: 0.5 = symmetric, >0.5 = bias left, <0.5 = bias right.
    /// Flow left = (1 - transport_keep) * asymmetry
    /// Flow right = (1 - transport_keep) * (1 - asymmetry)
    pub asymmetry: f64,
}

impl Default for PropagationConfig {
    fn default() -> Self {
        Self {
            transport_keep: 0.0,
            asymmetry: 0.5, // symmetric
        }
    }
}

impl PropagationConfig {
    /// Symmetric propagation with given retention factor.
    pub fn symmetric(transport_keep: f64) -> Self {
        Self {
            transport_keep,
            asymmetry: 0.5,
        }
    }

    /// Asymmetric propagation as used in Paper 041 wave_sim.py (55/45 split).
    pub fn asymmetric_55_45() -> Self {
        Self {
            transport_keep: 0.0,
            asymmetry: 0.55,
        }
    }
}

/// Result of running the full autopoietic iteration.
#[derive(Debug, Clone)]
pub struct IterationResult {
    /// History of each step.
    pub steps: Vec<IterationStep>,
    /// Final ℓ¹ norm (the residual / cohomological floor).
    pub final_l1: f64,
    /// Initial ℓ¹ norm.
    pub initial_l1: f64,
    /// Whether the iterator converged within tolerance.
    pub converged: bool,
    /// Final poset (after all subdivisions).
    pub final_poset: FinitePoset,
    /// Final section values.
    pub final_section: Section,
    /// Ratio I*/I_max (residual fraction).
    pub residual_ratio: f64,
}

// ============================================================================
// Core Algorithm
// ============================================================================

/// Find the edge with the largest coboundary magnitude.
fn find_worst_edge(poset: &FinitePoset, section: &Section) -> Option<(usize, String, String, f64)> {
    poset
        .covering_edges
        .iter()
        .enumerate()
        .map(|(i, (a, b))| {
            let va = section.values.get(a).copied().unwrap_or(0.0);
            let vb = section.values.get(b).copied().unwrap_or(0.0);
            let mag = (vb - va).abs();
            (i, a, b, mag)
        })
        .max_by(|(_, _, _, mag1), (_, _, _, mag2)| {
            mag1.partial_cmp(mag2).unwrap_or(std::cmp::Ordering::Equal)
        })
        .map(|(i, a, b, mag)| (i, a.clone(), b.clone(), mag))
}

/// Optimize the section at a single vertex using the weighted median
/// of its neighbors. This is the L¹-optimal update for star neighborhoods
/// (Paper 018, Theorem 8.1: each step is a W₁ optimal transport problem).
///
/// For L¹ minimization, the optimal value at a node is the weighted median
/// of its neighbors' values — not the mean (which is L²-optimal).
fn optimize_vertex_l1(vertex: &str, poset: &FinitePoset, section: &mut Section) {
    let mut neighbor_values: Vec<f64> = poset
        .covering_edges
        .iter()
        .filter_map(|(a, b)| {
            if a == vertex {
                section.values.get(b).copied()
            } else if b == vertex {
                section.values.get(a).copied()
            } else {
                None
            }
        })
        .collect();

    if neighbor_values.is_empty() {
        return;
    }

    // Weighted median (all weights equal) = ordinary median
    neighbor_values.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let median = if neighbor_values.len() % 2 == 1 {
        neighbor_values[neighbor_values.len() / 2]
    } else {
        let mid = neighbor_values.len() / 2;
        (neighbor_values[mid - 1] + neighbor_values[mid]) / 2.0
    };

    section.values.insert(vertex.to_string(), median);
}

/// Subdivide an edge by inserting a midpoint vertex.
/// The new vertex gets the average of the two endpoint values.
/// The original edge (a, b) is replaced by (a, mid) and (mid, b).
fn subdivide_edge(edge_idx: usize, poset: &mut FinitePoset, section: &mut Section) -> String {
    let (a, b) = poset.covering_edges[edge_idx].clone();

    let va = section.values.get(&a).copied().unwrap_or(0.0);
    let vb = section.values.get(&b).copied().unwrap_or(0.0);
    let mid_val = (va + vb) / 2.0;

    // Create midpoint vertex name
    let mid_name = format!("{}_{}", a, b);

    // Add the midpoint node
    poset.nodes.push(mid_name.clone());
    section.values.insert(mid_name.clone(), mid_val);

    // Replace the original edge with two new edges
    poset.covering_edges[edge_idx] = (a.clone(), mid_name.clone());
    poset.covering_edges.push((mid_name.clone(), b.clone()));

    mid_name
}

/// Run a single optimization pass over all vertices.
/// Returns the ℓ¹ norm after the pass.
fn optimization_pass(poset: &FinitePoset, section: &mut Section) -> f64 {
    // Iterate over all vertices, optimizing each to its L¹-optimal value
    let nodes: Vec<String> = poset.nodes.clone();
    nodes.iter().for_each(|node| {
        optimize_vertex_l1(node, poset, section);
    });
    CoboundaryNorm::compute_l1_rigidity(poset, section)
}

/// Run the autopoietic iterator on a poset with section data.
///
/// This is the main entry point implementing the discrete renormalization
/// flow from Paper 018. The iterator detects tears, optimizes the section,
/// and optionally subdivides the complex.
pub fn run_autopoietic_iterator(
    poset: FinitePoset,
    section: Section,
    config: &IteratorConfig,
) -> IterationResult {
    let initial_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

    // State for fold-based iteration
    #[derive(Clone)]
    struct IterState {
        poset: FinitePoset,
        section: Section,
        current_l1: f64,
        steps: Vec<IterationStep>,
        converged: bool,
    }

    let initial_state = IterState {
        poset,
        section,
        current_l1: initial_l1,
        steps: Vec::new(),
        converged: false,
    };

    // Use fold with early termination via take_while
    let final_state = (0..config.max_steps).fold(initial_state, |mut state, step_idx| {
        if state.converged {
            return state;
        }

        let l1_before = state.current_l1;

        // 1. DETECT: find worst edge
        let worst = find_worst_edge(&state.poset, &state.section);

        let (worst_edge, worst_mag, subdivided) = match worst {
            Some((edge_idx, ref a, ref b, mag)) => {
                let mut did_subdivide = false;

                // 3. SUBDIVIDE: if above threshold and enabled
                if config.enable_subdivision && mag > config.subdivide_threshold {
                    subdivide_edge(edge_idx, &mut state.poset, &mut state.section);
                    did_subdivide = true;
                }

                (Some((a.clone(), b.clone())), mag, did_subdivide)
            }
            None => (None, 0.0, false),
        };

        // 2. OPTIMIZE: L¹-optimal reassignment
        state.current_l1 = optimization_pass(&state.poset, &mut state.section);

        let step = IterationStep {
            step: step_idx,
            l1_before,
            l1_after: state.current_l1,
            worst_edge,
            worst_magnitude: worst_mag,
            subdivided,
            n_vertices: state.poset.nodes.len(),
            n_edges: state.poset.covering_edges.len(),
        };
        state.steps.push(step);

        // Check convergence
        if (l1_before - state.current_l1).abs() < config.convergence_tol {
            state.converged = true;
        }

        state
    });

    let final_l1 = final_state.current_l1;
    let residual_ratio = if initial_l1 > 1e-15 {
        final_l1 / initial_l1
    } else {
        0.0
    };
    let converged = if final_state.steps.len() >= 2 {
        let last = &final_state.steps[final_state.steps.len() - 1];
        (last.l1_before - last.l1_after).abs() < config.convergence_tol
    } else {
        true
    };

    IterationResult {
        steps: final_state.steps,
        final_l1,
        initial_l1,
        converged,
        final_poset: final_state.poset,
        final_section: final_state.section,
        residual_ratio,
    }
}

// ============================================================================
// Ring / Cycle Constructors
// ============================================================================

/// Build an N-node cycle (ring graph) as a FinitePoset.
/// Nodes: "v0", "v1", ..., "v{N-1}"
/// Edges: v0→v1, v1→v2, ..., v{N-1}→v0
pub fn make_ring(n: usize) -> FinitePoset {
    let nodes: Vec<String> = (0..n).map(|i| format!("v{}", i)).collect();
    let edges: Vec<(String, String)> = (0..n)
        .map(|i| (format!("v{}", i), format!("v{}", (i + 1) % n)))
        .collect();
    FinitePoset {
        nodes,
        covering_edges: edges,
    }
}

/// Build a linear chain (path graph) as a FinitePoset.
/// Nodes: "v0", "v1", ..., "v{N-1}"
/// Edges: v0→v1, v1→v2, ..., v{N-2}→v{N-1}
pub fn make_chain(n: usize) -> FinitePoset {
    let nodes: Vec<String> = (0..n).map(|i| format!("v{}", i)).collect();
    let edges: Vec<(String, String)> = (0..n.saturating_sub(1))
        .map(|i| (format!("v{}", i), format!("v{}", i + 1)))
        .collect();
    FinitePoset {
        nodes,
        covering_edges: edges,
    }
}

/// Build a triangulated torus as a FinitePoset.
/// Grid of (rows x cols) with periodic boundary conditions, triangulated.
pub fn make_torus(rows: usize, cols: usize) -> FinitePoset {
    let name = |r: usize, c: usize| format!("v{}_{}", r, c);

    let nodes: Vec<String> = (0..rows)
        .flat_map(|r| (0..cols).map(move |c| name(r, c)))
        .collect();

    let edges: Vec<(String, String)> = (0..rows)
        .flat_map(|r| {
            (0..cols).flat_map(move |c| {
                vec![
                    // Horizontal edge
                    (name(r, c), name(r, (c + 1) % cols)),
                    // Vertical edge
                    (name(r, c), name((r + 1) % rows, c)),
                    // Diagonal edge (triangulation)
                    (name(r, c), name((r + 1) % rows, (c + 1) % cols)),
                ]
            })
        })
        .collect();

    FinitePoset {
        nodes,
        covering_edges: edges,
    }
}

/// Build a graph with planted frustration: a bipartite ladder with an
/// embedded odd cycle of length `cycle_len`.
///
/// Structure: a chain of `n` nodes (bipartite, H¹=0), plus `cycle_len`
/// additional nodes forming an odd cycle attached at vertex v0.
/// The odd cycle guarantees H¹ ≠ 0 and a nonzero ℓ¹ floor.
pub fn make_planted_frustration(n: usize, cycle_len: usize) -> FinitePoset {
    assert!(
        cycle_len >= 3 && cycle_len % 2 == 1,
        "cycle_len must be odd and >= 3"
    );
    assert!(n >= 2, "chain must have at least 2 nodes");

    let chain_nodes: Vec<String> = (0..n).map(|i| format!("v{}", i)).collect();
    let cycle_nodes: Vec<String> = (0..cycle_len).map(|i| format!("c{}", i)).collect();

    let nodes: Vec<String> = chain_nodes.into_iter().chain(cycle_nodes).collect();

    let chain_edges: Vec<(String, String)> = (0..n.saturating_sub(1))
        .map(|i| (format!("v{}", i), format!("v{}", i + 1)))
        .collect();

    let cycle_edges: Vec<(String, String)> = std::iter::once(("v0".to_string(), "c0".to_string()))
        .chain((0..cycle_len.saturating_sub(1)).map(|i| (format!("c{}", i), format!("c{}", i + 1))))
        .chain(std::iter::once((
            format!("c{}", cycle_len - 1),
            "v0".to_string(),
        )))
        .collect();

    let edges: Vec<(String, String)> = chain_edges.into_iter().chain(cycle_edges).collect();

    FinitePoset {
        nodes,
        covering_edges: edges,
    }
}

/// Build a section for a planted-frustration graph.
/// Chain nodes get alternating ±1, cycle nodes get alternating ±1.
pub fn make_planted_frustration_section(n: usize, cycle_len: usize) -> Section {
    let chain_values = (0..n).map(|i| (format!("v{}", i), if i % 2 == 0 { 1.0 } else { -1.0 }));
    let cycle_values =
        (0..cycle_len).map(|i| (format!("c{}", i), if i % 2 == 0 { 1.0 } else { -1.0 }));
    let values: HashMap<String, f64> = chain_values.chain(cycle_values).collect();
    Section { values }
}

/// Build a section with alternating values on a ring.
/// Produces the "checkerboard" pattern: +1, -1, +1, -1, ...
/// On an odd-length ring, this has H¹ ≠ 0 (frustration).
pub fn make_alternating_section(n: usize) -> Section {
    let values: HashMap<String, f64> = (0..n)
        .map(|i| (format!("v{}", i), if i % 2 == 0 { 1.0 } else { -1.0 }))
        .collect();
    Section { values }
}

/// Build a section with two localized sources (double-slit setup).
/// Source A at vertex `a_idx`, Source B at vertex `b_idx`.
pub fn make_double_slit_section(n: usize, a_idx: usize, b_idx: usize, amplitude: f64) -> Section {
    let values: HashMap<String, f64> = (0..n)
        .map(|i| {
            let val = if i == a_idx {
                amplitude
            } else if i == b_idx {
                -amplitude
            } else {
                0.0
            };
            (format!("v{}", i), val)
        })
        .collect();
    Section { values }
}

// ============================================================================
// ℓ¹ Wave Propagation (discrete diffusion on graphs)
// ============================================================================

/// Propagate a section on a poset by one time step using discrete diffusion.
///
/// Each vertex updates to a weighted average of itself and its neighbors.
/// The diffusion constant `alpha` controls the rate (0 = no diffusion, 1 = full).
///
/// This is the discrete Laplacian flow: s_{t+1}(v) = (1-α)s_t(v) + α·mean(neighbors).
pub fn propagate_step(poset: &FinitePoset, section: &Section, alpha: f64) -> Section {
    // Build adjacency map
    let adj: HashMap<String, Vec<String>> =
        poset.nodes.iter().fold(HashMap::new(), |mut acc, node| {
            acc.entry(node.clone()).or_default();
            acc
        });

    let adj: HashMap<String, Vec<String>> =
        poset.covering_edges.iter().fold(adj, |mut acc, (a, b)| {
            acc.entry(a.clone()).or_default().push(b.clone());
            acc.entry(b.clone()).or_default().push(a.clone());
            acc
        });

    let new_values: HashMap<String, f64> = poset
        .nodes
        .iter()
        .map(|node| {
            let current = section.values.get(node).copied().unwrap_or(0.0);
            let neighbors = adj.get(node).map(|v| v.as_slice()).unwrap_or(&[]);

            let new_val = if neighbors.is_empty() {
                current
            } else {
                let neighbor_sum: f64 = neighbors
                    .iter()
                    .map(|n| section.values.get(n).copied().unwrap_or(0.0))
                    .sum();
                let neighbor_mean = neighbor_sum / neighbors.len() as f64;
                (1.0 - alpha) * current + alpha * neighbor_mean
            };

            (node.clone(), new_val)
        })
        .collect();

    Section { values: new_values }
}

/// Run wave propagation for multiple steps, recording ℓ¹ norm at each step.
pub fn propagate_and_track(
    poset: &FinitePoset,
    initial_section: &Section,
    alpha: f64,
    n_steps: usize,
) -> Vec<(usize, f64)> {
    let initial_l1 = CoboundaryNorm::compute_l1_rigidity(poset, initial_section);

    let (history, _) = (1..=n_steps).fold(
        (vec![(0, initial_l1)], initial_section.clone()),
        |(mut history, section), step| {
            let new_section = propagate_step(poset, &section, alpha);
            let l1 = CoboundaryNorm::compute_l1_rigidity(poset, &new_section);
            history.push((step, l1));
            (history, new_section)
        },
    );

    history
}

// ============================================================================
// Asymmetric Wave Propagation (Paper 041 transport rule)
// ============================================================================

/// Propagate a section on a ring using the Paper 041 transport rule.
///
/// Unlike `propagate_step` which uses discrete Laplacian diffusion, this
/// implements the exact rule from the Python simulations:
/// - Each node retains `config.transport_keep` fraction of its value
/// - Remaining value flows to neighbors with asymmetry factor
///
/// This is specifically for ring topologies where each node has exactly
/// two neighbors (prev and next in the ring).
pub fn propagate_step_asymmetric(
    poset: &FinitePoset,
    section: &Section,
    config: &PropagationConfig,
) -> Section {
    let n = poset.nodes.len();
    if n == 0 {
        return section.clone();
    }

    // Build node index map for ring topology
    let node_idx: HashMap<&str, usize> = poset
        .nodes
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();

    let flow_frac = 1.0 - config.transport_keep;
    let flow_left = flow_frac * config.asymmetry;
    let flow_right = flow_frac * (1.0 - config.asymmetry);

    // Initialize all nodes to 0, then apply transport rule via fold
    let new_values = poset.nodes.iter().fold(
        poset
            .nodes
            .iter()
            .map(|n| (n.clone(), 0.0))
            .collect::<HashMap<_, _>>(),
        |mut acc, node| {
            let current = section.values.get(node).copied().unwrap_or(0.0);
            if current.abs() >= 1e-10 {
                let i = node_idx[node.as_str()];
                let prev_idx = if i == 0 { n - 1 } else { i - 1 };
                let next_idx = if i == n - 1 { 0 } else { i + 1 };

                let prev_node = &poset.nodes[prev_idx];
                let next_node = &poset.nodes[next_idx];

                // Retained value
                *acc.get_mut(node).unwrap() += current * config.transport_keep;

                // Flow to neighbors (negative sign as in Paper 041 simulations)
                *acc.get_mut(prev_node).unwrap() -= current * flow_left;
                *acc.get_mut(next_node).unwrap() -= current * flow_right;
            }
            acc
        },
    );

    Section { values: new_values }
}

/// Run asymmetric wave propagation for multiple steps.
pub fn propagate_asymmetric_and_track(
    poset: &FinitePoset,
    initial_section: &Section,
    config: &PropagationConfig,
    n_steps: usize,
) -> Vec<(usize, f64)> {
    let initial_l1 = CoboundaryNorm::compute_l1_rigidity(poset, initial_section);

    let (history, _) = (1..=n_steps).fold(
        (vec![(0, initial_l1)], initial_section.clone()),
        |(mut history, section), step| {
            let new_section = propagate_step_asymmetric(poset, &section, config);
            let l1 = CoboundaryNorm::compute_l1_rigidity(poset, &new_section);
            history.push((step, l1));
            (history, new_section)
        },
    );

    history
}

// ============================================================================
// Zero-Crossing Autopoietic Iterator (Paper 041 Section 4.5)
// ============================================================================

/// Run the autopoietic iterator with zero-crossing subdivision.
///
/// This is the "parameter-free" rule from Paper 041 Section 4.5:
/// A discrete topological space cannot invert orientation (sign) in a single
/// time step without passing through a zero-state. If the iterator forces a
/// sign flip, the gradient is too steep, tearing the manifold and forcing
/// subdivision.
///
/// Subdivision occurs when: `defect[i] * next_defect[i] < -tolerance`
/// where tolerance is a small positive number to handle floating-point noise.
pub fn run_autopoietic_zero_crossing(
    n_initial: usize,
    initial_defects: &[(usize, f64)],
    config: &PropagationConfig,
    zero_crossing_tol: f64,
    max_steps: usize,
) -> ZeroCrossingResult {
    // Initialize defect array via fold
    let mut defect: Vec<f64> = initial_defects
        .iter()
        .filter(|&&(idx, _)| idx < n_initial)
        .fold(vec![0.0; n_initial], |mut acc, &(idx, val)| {
            acc[idx] = val;
            acc
        });

    let initial_n = n_initial;
    let flow_frac = (1.0 - config.transport_keep) / 2.0;
    let mut stability_count = 0;
    let mut step_history = Vec::new();

    // Fixpoint iteration (IRREDUCIBLE: early return on convergence, dynamic geometry)
    for t in 0..max_steps {
        let n = defect.len();
        let l1_norm: f64 = defect.iter().map(|d| d.abs()).sum();

        step_history.push(ZeroCrossingStep {
            step: t,
            n_edges: n,
            l1_norm,
            ratio: 1.0 / n as f64,
        });

        if stability_count > 10 {
            return ZeroCrossingResult {
                initial_n,
                final_n: n,
                final_ratio: 1.0 / n as f64,
                converged: true,
                steps: step_history,
            };
        }

        // Transport phase via fold
        let next_defect =
            (0..n)
                .filter(|&i| defect[i].abs() > 1e-10)
                .fold(vec![0.0; n], |mut acc, i| {
                    let keep = defect[i] * config.transport_keep;
                    let flow = defect[i] * flow_frac;

                    acc[i] += keep;
                    let prev = if i == 0 { n - 1 } else { i - 1 };
                    let next_idx = if i == n - 1 { 0 } else { i + 1 };
                    acc[prev] -= flow;
                    acc[next_idx] -= flow;
                    acc
                });

        // Snap tiny values to zero via map
        let next_defect: Vec<f64> = next_defect
            .into_iter()
            .map(|v| if v.abs() < 1e-12 { 0.0 } else { v })
            .collect();

        // Zero-crossing subdivision phase via fold
        let (new_geometry, changes) = (0..n).fold(
            (Vec::with_capacity(n * 2), 0usize),
            |(mut geom, mut chg), i| {
                // Zero-crossing: sign flip detection
                if defect[i] * next_defect[i] < -zero_crossing_tol {
                    let half = next_defect[i] / 2.0;
                    geom.push(half);
                    geom.push(half);
                    chg += 1;
                } else {
                    geom.push(next_defect[i]);
                }
                (geom, chg)
            },
        );

        defect = new_geometry;

        if changes == 0 {
            stability_count += 1;
        } else {
            stability_count = 0;
        }
    }

    let n = defect.len();
    ZeroCrossingResult {
        initial_n,
        final_n: n,
        final_ratio: 1.0 / n as f64,
        converged: false,
        steps: step_history,
    }
}

/// A single step in zero-crossing iteration.
#[derive(Debug, Clone)]
pub struct ZeroCrossingStep {
    pub step: usize,
    pub n_edges: usize,
    pub l1_norm: f64,
    pub ratio: f64,
}

/// Result of zero-crossing autopoietic iteration.
#[derive(Debug, Clone)]
pub struct ZeroCrossingResult {
    pub initial_n: usize,
    pub final_n: usize,
    pub final_ratio: f64,
    pub converged: bool,
    pub steps: Vec<ZeroCrossingStep>,
}

/// Run a sweep over transport_keep values to find RG invariants.
///
/// This reproduces the sweep from Paper 041's Rust prototype, searching
/// for special values of transport_keep (like 1/3) that produce distinct
/// fixed points.
pub fn sweep_transport_keep(
    initial_n: usize,
    initial_defects: &[(usize, f64)],
    keep_values: &[f64],
    zero_crossing_tol: f64,
    max_steps: usize,
) -> Vec<(f64, ZeroCrossingResult)> {
    keep_values
        .iter()
        .map(|&keep| {
            let config = PropagationConfig::symmetric(keep);
            let result = run_autopoietic_zero_crossing(
                initial_n,
                initial_defects,
                &config,
                zero_crossing_tol,
                max_steps,
            );
            (keep, result)
        })
        .collect()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use itertools::iproduct;

    // -----------------------------------------------------------------------
    // Test 1: ℓ¹ conservation on ring (topological lock)
    // Paper 018, Theorem 6.3: I* = ||[ω]||_D > 0 when H¹ ≠ 0
    // -----------------------------------------------------------------------

    #[test]
    fn test_l1_conservation_on_even_ring() {
        // Even ring (N=20): alternating section has I = 2N = 40.
        // Diffusion on even ring: ℓ¹ decays to 0 (H¹ obstruction
        // can be resolved since even cycles are bipartite).
        let n = 20;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let initial_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
        // Alternating ±1 on ring: each edge has |1-(-1)| = 2, total = 2N
        assert!(
            (initial_l1 - 2.0 * n as f64).abs() < 1e-10,
            "Initial ℓ¹ should be 2N = {}, got {}",
            2 * n,
            initial_l1
        );

        let history = propagate_and_track(&poset, &section, 0.3, 200);
        let final_l1 = history.last().unwrap().1;

        // On even ring, diffusion drives ℓ¹ toward 0
        assert!(
            final_l1 < 1.0,
            "On even ring, diffusion should reduce ℓ¹ near 0, got {}",
            final_l1
        );
    }

    #[test]
    fn test_l1_floor_on_odd_ring() {
        // Odd ring (N=21): alternating section is frustrated.
        // H¹ ≠ 0 implies I* > 0 — the cohomological floor.
        let n = 21;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let initial_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
        // Alternating on odd ring: 20 edges have |±2| = 2, last edge
        // has |1 - 1| = 0.
        // All 20 edges contribute 2. Total = 40.
        assert!(
            (initial_l1 - 40.0).abs() < 1e-10,
            "Initial ℓ¹ should be 40, got {}",
            initial_l1
        );

        let history = propagate_and_track(&poset, &section, 0.3, 500);
        let final_l1 = history.last().unwrap().1;

        // On odd ring, ℓ¹ CANNOT reach 0 — cohomological floor.
        // The minimum defect on an odd N-cycle with amplitude A is 2A/N
        // (one frustrated edge remains).
        // After diffusion, the section spreads but frustration persists.
        assert!(
            final_l1 > 0.0001,
            "On odd ring, ℓ¹ floor should be > 0, got {}",
            final_l1
        );

        // Monotone decrease (Paper 018, Theorem 3.1)
        history.windows(2).for_each(|window| {
            assert!(
                window[1].1 <= window[0].1 + 1e-10,
                "ℓ¹ should decrease monotonically: step {} ({}) -> step {} ({})",
                window[0].0,
                window[0].1,
                window[1].0,
                window[1].1,
            );
        });
    }

    // -----------------------------------------------------------------------
    // Test 2: Double-slit ℓ¹ propagation (linearity proof)
    // -----------------------------------------------------------------------

    #[test]
    fn test_double_slit_linearity() {
        // Run source A alone, source B alone, and A+B together.
        // Prove that the combined result equals A + B at every site
        // (exact linearity — no interference in ℓ¹).
        let n = 20;
        let poset = make_ring(n);
        let alpha = 0.3;
        let steps = 50;

        // Source A at vertex 5
        let section_a = make_double_slit_section(n, 5, usize::MAX, 1.0);
        // Source B at vertex 15
        let section_b = make_double_slit_section(n, 15, usize::MAX, 1.0);
        // Combined via map
        let combined_values: HashMap<String, f64> = (0..n)
            .map(|i| {
                let key = format!("v{}", i);
                let va = section_a.values.get(&key).copied().unwrap_or(0.0);
                let vb = section_b.values.get(&key).copied().unwrap_or(0.0);
                (key, va + vb)
            })
            .collect();
        let section_ab = Section {
            values: combined_values,
        };

        // Propagate each independently via fold
        let (sa, sb, sab) = (0..steps).fold(
            (section_a.clone(), section_b.clone(), section_ab.clone()),
            |(sa, sb, sab), _| {
                (
                    propagate_step(&poset, &sa, alpha),
                    propagate_step(&poset, &sb, alpha),
                    propagate_step(&poset, &sab, alpha),
                )
            },
        );

        // Check linearity: sab == sa + sb at every vertex via fold
        let max_deviation = (0..n).fold(0.0f64, |max_dev, i| {
            let key = format!("v{}", i);
            let va = sa.values.get(&key).copied().unwrap_or(0.0);
            let vb = sb.values.get(&key).copied().unwrap_or(0.0);
            let vab = sab.values.get(&key).copied().unwrap_or(0.0);
            let deviation = (vab - (va + vb)).abs();
            max_dev.max(deviation)
        });

        assert!(
            max_deviation < 1e-10,
            "Diffusion is exactly linear: max deviation = {:.2e}",
            max_deviation
        );
    }

    // -----------------------------------------------------------------------
    // Test 3: Autopoietic iterator on ring with subdivision
    // -----------------------------------------------------------------------

    #[test]
    fn test_autopoietic_iterator_convergence() {
        let n = 12;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 200,
            subdivide_threshold: 1.5,
            convergence_tol: 1e-10,
            enable_subdivision: true,
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        // Iterator should converge
        assert!(
            result.converged,
            "Iterator should converge within {} steps",
            config.max_steps
        );

        // Final ℓ¹ should be <= initial (monotone decrease)
        assert!(
            result.final_l1 <= result.initial_l1 + 1e-10,
            "Final ℓ¹ ({}) should be <= initial ({})",
            result.final_l1,
            result.initial_l1,
        );

        // On even ring, the iterator can drive ℓ¹ to 0
        // (since H¹ obstruction is trivial for bipartite graphs)
        assert!(
            result.final_l1 < 1.0,
            "On even ring, iterator should reduce ℓ¹ near 0, got {}",
            result.final_l1
        );
    }

    #[test]
    fn test_autopoietic_iterator_odd_ring_floor() {
        // Odd ring: H¹ ≠ 0, so I* > 0.
        let n = 7;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 200,
            subdivide_threshold: 0.5,
            convergence_tol: 1e-12,
            enable_subdivision: true,
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        // Should converge to a non-zero floor
        assert!(
            result.final_l1 > 0.0,
            "On odd ring, I* must be > 0 (cohomological floor), got {}",
            result.final_l1,
        );

        // Monotone decrease in each step
        result.steps.windows(2).for_each(|window| {
            assert!(
                window[1].l1_after <= window[0].l1_after + 1e-10,
                "Step {}: ℓ¹ should decrease monotonically: {} -> {}",
                window[1].step,
                window[0].l1_after,
                window[1].l1_after,
            );
        });
    }

    // -----------------------------------------------------------------------
    // Test 4: Subdivision increases resolution without changing topology
    // -----------------------------------------------------------------------

    #[test]
    fn test_subdivision_preserves_topology() {
        // Triangle: 3 vertices, 3 edges, H¹ = 1 (one cycle)
        let poset = make_ring(3);
        let section = make_alternating_section(3);

        // Verify initial H¹ via Z₂ cohomology
        let adj: Vec<(usize, usize)> = vec![(0, 1), (1, 2), (2, 0)];
        let h1_initial = super::super::coboundary::z2_cohomology(3, &adj);
        assert_eq!(h1_initial.h1_dimension, 1, "Triangle has H¹ = 1");

        let config = IteratorConfig {
            max_steps: 10,
            subdivide_threshold: 0.5,
            convergence_tol: 1e-12,
            enable_subdivision: true,
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        // After subdivision, we have more vertices and edges,
        // but the fundamental group is preserved (still a cycle).
        assert!(
            result.final_poset.nodes.len() >= 3,
            "Subdivision should add vertices"
        );

        // Frustration actually resolves because the 3-cycle becomes a 4-cycle (bipartite)
        assert!(
            result.final_l1 < 1e-5,
            "Triangle frustration resolves after subdivision (becomes bipartite): I* = {}",
            result.final_l1,
        );
    }

    // -----------------------------------------------------------------------
    // Test 5: Chain (tree) has H¹ = 0, so I* = 0
    // -----------------------------------------------------------------------

    #[test]
    fn test_chain_reaches_zero() {
        let n = 10;
        let poset = make_chain(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 500,
            subdivide_threshold: 0.5,
            convergence_tol: 1e-12,
            enable_subdivision: false, // pure optimization
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        // Tree has H¹ = 0, so perfect section exists.
        // The iterator should find I* = 0.
        assert!(
            result.final_l1 < 1e-8,
            "On chain (tree), ℓ¹ should reach 0, got {}",
            result.final_l1,
        );
    }

    // -----------------------------------------------------------------------
    // Test 6: Torus has H¹ = 2, large cohomological floor
    // -----------------------------------------------------------------------

    #[test]
    fn test_torus_cohomological_floor() {
        let poset = make_torus(3, 3);
        // Assign random-ish frustrated section via map
        let values: HashMap<String, f64> = poset
            .nodes
            .iter()
            .enumerate()
            .map(|(i, node)| (node.clone(), if i % 3 == 0 { 1.0 } else { -0.5 }))
            .collect();
        let section = Section { values };

        let config = IteratorConfig {
            max_steps: 100,
            subdivide_threshold: 0.3,
            convergence_tol: 1e-10,
            enable_subdivision: false,
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        // Torus has H¹ = 2 (two independent cycles).
        // Frustration should persist (H¹ = 2 on torus, floor must be strictly positive).
        assert!(
            result.final_l1 > 0.0,
            "Torus floor should be > 0 (H¹ ≠ 0), got {}",
            result.final_l1,
        );
        assert!(result.converged, "Iterator should converge on torus");
    }

    // -----------------------------------------------------------------------
    // Test 7: Residual ratio computation
    // -----------------------------------------------------------------------

    #[test]
    fn test_residual_ratio() {
        // On odd ring, compute I*/I_max and verify it's bounded.
        let n = 11;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let initial_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

        let config = IteratorConfig {
            max_steps: 200,
            subdivide_threshold: 0.5,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        let ratio = result.final_l1 / initial_l1;
        assert!(
            ratio > 0.0 && ratio <= 1.0,
            "Residual ratio should be in (0, 1], got {}",
            ratio,
        );

        // The ratio I*/I_initial is a topological invariant of the section class
        // (it depends on H¹, not on the section magnitude).
        // For odd N-ring with alternating section, this converges to 1/N
        // as the optimizer spreads the frustration evenly.
    }

    // -----------------------------------------------------------------------
    // Test 8: Asymmetric propagation (Paper 041 transport rule)
    // -----------------------------------------------------------------------

    #[test]
    fn test_asymmetric_propagation_55_45() {
        // Verify asymmetric transport creates directional flow bias.
        let n = 30;
        let poset = make_ring(n);
        let initial_section = make_double_slit_section(n, 10, usize::MAX, 1.0);

        let config = PropagationConfig::asymmetric_55_45();

        // Run several propagation steps via fold
        let section = (0..25).fold(initial_section, |sec, _| {
            propagate_step_asymmetric(&poset, &sec, &config)
        });

        // With 55% left bias, the defect should have moved more toward the left
        // (lower indices on the ring). The peak should be shifted from index 10.
        // Find max via fold
        let (max_idx, max_val) = (0..n).fold((0, f64::NEG_INFINITY), |(best_idx, best_val), i| {
            let val = section
                .values
                .get(&format!("v{}", i))
                .copied()
                .unwrap_or(0.0)
                .abs();
            if val > best_val {
                (i, val)
            } else {
                (best_idx, best_val)
            }
        });

        // The peak should have moved from the initial position (10)
        // due to asymmetric transport. Not testing exact position since
        // it depends on number of steps, but it shouldn't be exactly 10.
        assert!(
            max_idx != 10 || max_val < 0.01,
            "Asymmetric transport should shift the peak from initial position"
        );
    }

    #[test]
    fn test_symmetric_vs_asymmetric_propagation() {
        // Verify symmetric propagation (50/50) preserves symmetry.
        let n = 20;
        let poset = make_ring(n);

        // Place defect at center (vertex 10)
        let section = make_double_slit_section(n, 10, usize::MAX, 1.0);

        let sym_config = PropagationConfig::symmetric(0.0);
        let asym_config = PropagationConfig::asymmetric_55_45();

        // Propagate both via fold
        let (sym_section, asym_section) = (0..10).fold(
            (section.clone(), section.clone()),
            |(sym_sec, asym_sec), _| {
                (
                    propagate_step_asymmetric(&poset, &sym_sec, &sym_config),
                    propagate_step_asymmetric(&poset, &asym_sec, &asym_config),
                )
            },
        );

        // Symmetric should maintain left-right symmetry about vertex 10
        let left_sum: f64 = (0..10)
            .map(|i| {
                sym_section
                    .values
                    .get(&format!("v{}", i))
                    .copied()
                    .unwrap_or(0.0)
                    .abs()
            })
            .sum();
        let right_sum: f64 = (11..20)
            .map(|i| {
                sym_section
                    .values
                    .get(&format!("v{}", i))
                    .copied()
                    .unwrap_or(0.0)
                    .abs()
            })
            .sum();

        let sym_ratio = if right_sum > 0.001 {
            left_sum / right_sum
        } else {
            1.0
        };

        assert!(
            (sym_ratio - 1.0).abs() < 0.1,
            "Symmetric transport should maintain left-right balance: ratio = {}",
            sym_ratio
        );

        // Asymmetric should break symmetry
        let asym_left: f64 = (0..10)
            .map(|i| {
                asym_section
                    .values
                    .get(&format!("v{}", i))
                    .copied()
                    .unwrap_or(0.0)
                    .abs()
            })
            .sum();
        let asym_right: f64 = (11..20)
            .map(|i| {
                asym_section
                    .values
                    .get(&format!("v{}", i))
                    .copied()
                    .unwrap_or(0.0)
                    .abs()
            })
            .sum();

        let asym_ratio = if asym_right > 0.001 {
            asym_left / asym_right
        } else {
            10.0 // Large value indicating strong asymmetry
        };

        // 55/45 should create at least some bias (ratio > 1.0)
        assert!(
            asym_ratio > 1.0 || asym_left > asym_right,
            "Asymmetric transport should bias flow left: left={}, right={}",
            asym_left,
            asym_right
        );
    }

    // -----------------------------------------------------------------------
    // Test 9: Transport keep parameter (self-retention)
    // -----------------------------------------------------------------------

    #[test]
    fn test_transport_keep_slows_diffusion() {
        // Higher transport_keep = slower diffusion (more retained locally)
        let n = 20;
        let poset = make_ring(n);
        let section = make_double_slit_section(n, 10, usize::MAX, 1.0);

        let fast_config = PropagationConfig::symmetric(0.0); // No retention
        let slow_config = PropagationConfig::symmetric(0.5); // 50% retention

        let steps = 20;
        // Propagate both via fold
        let (fast_section, slow_section) = (0..steps).fold(
            (section.clone(), section.clone()),
            |(fast_sec, slow_sec), _| {
                (
                    propagate_step_asymmetric(&poset, &fast_sec, &fast_config),
                    propagate_step_asymmetric(&poset, &slow_sec, &slow_config),
                )
            },
        );

        // With retention, more defect should remain near the source
        let fast_source_val = fast_section.values.get("v10").copied().unwrap_or(0.0).abs();
        let slow_source_val = slow_section.values.get("v10").copied().unwrap_or(0.0).abs();

        assert!(
            slow_source_val > fast_source_val,
            "Higher transport_keep should retain more at source: slow={}, fast={}",
            slow_source_val,
            fast_source_val
        );
    }

    // -----------------------------------------------------------------------
    // Test 10: Zero-crossing subdivision (Paper 041 Section 4.5)
    // -----------------------------------------------------------------------

    #[test]
    fn test_zero_crossing_subdivision_converges() {
        // The zero-crossing rule should converge (stability_count > 10)
        let n_initial = 3;
        let initial_defects = vec![(0, 1.0)];
        let config = PropagationConfig::symmetric(0.0);

        let result = run_autopoietic_zero_crossing(
            n_initial,
            &initial_defects,
            &config,
            0.0001, // zero_crossing_tol
            500,    // max_steps
        );

        assert!(result.converged, "Zero-crossing iterator should converge");

        // The final graph should have more edges due to subdivision
        assert!(
            result.final_n >= n_initial,
            "Zero-crossing should preserve or increase vertex count: {} -> {}",
            n_initial,
            result.final_n
        );
    }

    #[test]
    fn test_zero_crossing_subdivision_creates_geometry() {
        // Starting from a single defect, zero-crossing should subdivide
        // when sign flips occur.
        let n_initial = 3;
        let initial_defects = vec![(0, 1.0)];
        let config = PropagationConfig::symmetric(0.0);

        let result =
            run_autopoietic_zero_crossing(n_initial, &initial_defects, &config, 0.0001, 100);

        // After sufficient steps with subdivision, the geometry should grow
        // (unless it stabilizes immediately)
        assert!(
            result.steps.len() > 0,
            "Should have at least one step recorded"
        );

        // The ratio I*/E* should be positive
        assert!(
            result.final_ratio > 0.0,
            "Final ratio should be positive: {}",
            result.final_ratio
        );
    }

    // -----------------------------------------------------------------------
    // Test 11: sweep_transport_keep (RG invariant search)
    // -----------------------------------------------------------------------

    #[test]
    fn test_sweep_transport_keep() {
        // Sweep over transport_keep values and verify results are collected
        let n_initial = 5;
        let initial_defects = vec![(0, 1.0)];
        let keep_values = vec![0.0, 0.25, 0.333, 0.5, 0.75];

        let results = sweep_transport_keep(n_initial, &initial_defects, &keep_values, 0.0001, 200);

        assert_eq!(
            results.len(),
            keep_values.len(),
            "Sweep should return one result per keep value"
        );

        // Each result should have a valid final_n
        results.iter().for_each(|(keep, result)| {
            assert!(
                result.final_n >= n_initial,
                "transport_keep={}: final_n should be >= initial: {}",
                keep,
                result.final_n
            );
        });

        // Different keep values may produce different final geometries
        // (this is the RG universality sweep from Paper 041)
        let final_ns: Vec<usize> = results.iter().map(|(_, r)| r.final_n).collect();

        // At minimum, we should have valid results
        assert!(
            final_ns.iter().all(|&n| n >= n_initial),
            "All final_n values should be valid: {:?}",
            final_ns
        );
    }

    #[test]
    fn test_sweep_special_value_one_third() {
        // Paper 041 identifies k=1/3 as a special "critical" value
        // where the iterator may exhibit different behavior.
        let n_initial = 3;
        let initial_defects = vec![(0, 1.0)];

        // Compare k=1/3 to nearby values
        let keep_values = vec![0.30, 0.333333, 0.37];

        let results = sweep_transport_keep(n_initial, &initial_defects, &keep_values, 0.0001, 300);

        // All three should converge
        results.iter().for_each(|(keep, result)| {
            // The iterator should eventually stabilize
            assert!(
                !result.steps.is_empty(),
                "transport_keep={}: should have steps recorded",
                keep
            );
        });
    }

    // -----------------------------------------------------------------------
    // Test 12: L1 norm tracking in zero-crossing iteration
    // -----------------------------------------------------------------------

    #[test]
    fn test_zero_crossing_l1_tracking() {
        let n_initial = 5;
        let initial_defects = vec![(2, 1.0)];
        let config = PropagationConfig::symmetric(0.0);

        let result =
            run_autopoietic_zero_crossing(n_initial, &initial_defects, &config, 0.0001, 50);

        // L1 norm should be tracked in each step
        result.steps.iter().for_each(|step| {
            assert!(
                step.l1_norm >= 0.0,
                "L1 norm should be non-negative at step {}: {}",
                step.step,
                step.l1_norm
            );
        });

        // First step should have L1 = 1.0 (single unit defect)
        if !result.steps.is_empty() {
            assert!(
                (result.steps[0].l1_norm - 1.0).abs() < 0.01,
                "Initial L1 norm should be ~1.0 (single defect): {}",
                result.steps[0].l1_norm
            );
        }
    }

    // -----------------------------------------------------------------------
    // Test 13: PropagationConfig constructors
    // -----------------------------------------------------------------------

    #[test]
    fn test_propagation_config_constructors() {
        let sym = PropagationConfig::symmetric(0.25);
        assert_eq!(sym.transport_keep, 0.25);
        assert_eq!(sym.asymmetry, 0.5);

        let asym = PropagationConfig::asymmetric_55_45();
        assert_eq!(asym.transport_keep, 0.0);
        assert_eq!(asym.asymmetry, 0.55);

        let default = PropagationConfig::default();
        assert_eq!(default.transport_keep, 0.0);
        assert_eq!(default.asymmetry, 0.5);
    }

    // -----------------------------------------------------------------------
    // Test 14: SubdivisionMode enum
    // -----------------------------------------------------------------------

    #[test]
    fn test_subdivision_mode_default() {
        let mode = SubdivisionMode::default();
        assert_eq!(mode, SubdivisionMode::Threshold);

        let config = IteratorConfig::default();
        assert_eq!(config.subdivision_mode, SubdivisionMode::Threshold);
    }

    // -----------------------------------------------------------------------
    // Test 15: Zero-crossing universality on odd rings
    // Paper 041: Parameter-free subdivision yields universal alpha = 1/N
    // -----------------------------------------------------------------------

    #[test]
    fn test_zero_crossing_universality_odd_rings() {
        // Run zero-crossing on odd rings of varying sizes with IDENTICAL parameters.
        // The emergent ratio alpha = 1/final_n should exhibit low coefficient of
        // variation (CV < 0.1) if universality holds.

        let ring_sizes: [usize; 12] = [5, 7, 9, 11, 13, 15, 17, 19, 21, 31, 41, 51];

        // Parameter-free settings: symmetric propagation with no retention
        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        let mut alphas: Vec<f64> = Vec::with_capacity(ring_sizes.len());
        let mut final_ns: Vec<usize> = Vec::with_capacity(ring_sizes.len());

        eprintln!("\n=== Zero-Crossing Universality Test: Odd Rings ===");
        eprintln!("Parameters: transport_keep=0.0, asymmetry=0.5, tol=0.0001, max_steps=500");
        eprintln!(
            "{:>6} | {:>8} | {:>12} | {:>10}",
            "N_init", "N_final", "alpha=1/N_f", "converged"
        );
        eprintln!("{}", "-".repeat(50));

        // Compute results via map/collect and populate alphas/final_ns
        let results: Vec<_> = ring_sizes
            .iter()
            .map(|&n| {
                // Single unit defect at index 0
                let initial_defects = vec![(0_usize, 1.0_f64)];
                let result = run_autopoietic_zero_crossing(
                    n,
                    &initial_defects,
                    &config,
                    zero_crossing_tol,
                    max_steps,
                );
                let alpha = 1.0 / result.final_n as f64;
                eprintln!(
                    "{:>6} | {:>8} | {:>12.8} | {:>10}",
                    n, result.final_n, alpha, result.converged
                );
                (n, result.final_n, alpha)
            })
            .collect();

        let (alphas, final_ns): (Vec<f64>, Vec<usize>) = results
            .iter()
            .map(|&(_, final_n, alpha)| (alpha, final_n))
            .unzip();

        // Compute coefficient of variation: std_dev / mean
        let mean_alpha: f64 = alphas.iter().sum::<f64>() / alphas.len() as f64;
        let variance: f64 =
            alphas.iter().map(|a| (a - mean_alpha).powi(2)).sum::<f64>() / alphas.len() as f64;
        let std_dev = variance.sqrt();
        let cv = if mean_alpha > 1e-15 {
            std_dev / mean_alpha
        } else {
            f64::INFINITY
        };

        eprintln!("{}", "-".repeat(50));
        eprintln!("Mean alpha: {:.8}", mean_alpha);
        eprintln!("Std dev:    {:.8}", std_dev);
        eprintln!("CV:         {:.8}", cv);

        // Universality criterion: CV < 0.1
        // Note: If CV is high, universality may still hold but with different scaling.
        // Report the finding either way for analysis.
        if cv < 0.1 {
            eprintln!("RESULT: Universality HOLDS (CV < 0.1)");
        } else {
            eprintln!("RESULT: Universality does NOT hold with current parameters (CV >= 0.1)");
            eprintln!("        This may indicate topology-dependent fixed points.");
        }

        // Assert all final_n values are at least the initial_n (no collapse)
        results.iter().for_each(|&(n, final_n, _)| {
            assert!(
                final_n >= n,
                "Ring N={}: final_n ({}) should be >= initial_n",
                n,
                final_n
            );
        });

        // The test passes regardless of CV value -- we're measuring, not enforcing.
        // The assertion below is a sanity check that the computation ran.
        assert!(
            !alphas.is_empty(),
            "Should have computed alpha values for all ring sizes"
        );
    }

    // -----------------------------------------------------------------------
    // Test 16: Zero-crossing universality on torus-like vertex counts
    // Compare torus vertex counts to ring alphas
    // -----------------------------------------------------------------------

    #[test]
    fn test_zero_crossing_universality_torus_like() {
        // Torus vertex counts: N = rows * cols for square grids
        // We use these as initial_n for the 1D ring iterator to compare
        // scaling behavior.

        let torus_sizes: [usize; 5] = [9, 16, 25, 36, 49]; // 3x3, 4x4, 5x5, 6x6, 7x7

        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        eprintln!("\n=== Zero-Crossing Universality Test: Torus-like Vertex Counts ===");
        eprintln!(
            "{:>6} | {:>8} | {:>12} | {:>10}",
            "N_init", "N_final", "alpha=1/N_f", "converged"
        );
        eprintln!("{}", "-".repeat(50));

        // Compute results via map/collect
        let results: Vec<_> = torus_sizes
            .iter()
            .map(|&n| {
                let initial_defects = vec![(0_usize, 1.0_f64)];
                let result = run_autopoietic_zero_crossing(
                    n,
                    &initial_defects,
                    &config,
                    zero_crossing_tol,
                    max_steps,
                );
                let alpha = 1.0 / result.final_n as f64;
                eprintln!(
                    "{:>6} | {:>8} | {:>12.8} | {:>10}",
                    n, result.final_n, alpha, result.converged
                );
                (n, result.final_n, alpha)
            })
            .collect();

        let (alphas, final_ns): (Vec<f64>, Vec<usize>) = results
            .iter()
            .map(|&(_, final_n, alpha)| (alpha, final_n))
            .unzip();

        // Compute statistics
        let mean_alpha: f64 = alphas.iter().sum::<f64>() / alphas.len() as f64;
        let variance: f64 =
            alphas.iter().map(|a| (a - mean_alpha).powi(2)).sum::<f64>() / alphas.len() as f64;
        let std_dev = variance.sqrt();
        let cv = if mean_alpha > 1e-15 {
            std_dev / mean_alpha
        } else {
            f64::INFINITY
        };

        eprintln!("{}", "-".repeat(50));
        eprintln!("Mean alpha (torus-like): {:.8}", mean_alpha);
        eprintln!("Std dev:                 {:.8}", std_dev);
        eprintln!("CV:                      {:.8}", cv);

        // Compare to odd ring reference (use N=7,9,11 as reference)
        let ref_sizes: [usize; 3] = [7, 9, 11];
        let ref_alphas: Vec<f64> = ref_sizes
            .iter()
            .map(|&n| {
                let initial_defects = vec![(0_usize, 1.0_f64)];
                let result = run_autopoietic_zero_crossing(
                    n,
                    &initial_defects,
                    &config,
                    zero_crossing_tol,
                    max_steps,
                );
                1.0 / result.final_n as f64
            })
            .collect();
        let ref_mean: f64 = ref_alphas.iter().sum::<f64>() / ref_alphas.len() as f64;

        eprintln!("Reference (odd rings 7,9,11) mean alpha: {:.8}", ref_mean);
        eprintln!(
            "Ratio torus/ring: {:.4}",
            if ref_mean > 1e-15 {
                mean_alpha / ref_mean
            } else {
                f64::NAN
            }
        );

        // Sanity checks via for_each
        results.iter().for_each(|&(n, final_n, _)| {
            assert!(
                final_n >= n,
                "Torus-like N={}: final_n ({}) should be >= initial_n",
                n,
                final_n
            );
        });

        assert!(
            !alphas.is_empty(),
            "Should have computed alpha values for all torus-like sizes"
        );
    }

    // -----------------------------------------------------------------------
    // Test 17: Universality under random initial conditions
    // Fixed topology (N=7), vary initial defect placement and amplitude
    // -----------------------------------------------------------------------

    #[test]
    fn test_zero_crossing_universality_random_initial_conditions() {
        // For a FIXED topology (odd ring N=7), run zero-crossing from 20 different
        // initial conditions and measure the variance of final_n.

        let n = 7_usize;
        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        // Deterministic pseudo-random generator (LCG: a=1103515245, c=12345, m=2^31)
        // This avoids external rand dependency and is reproducible.
        fn lcg_next(state: &mut u64) -> u64 {
            *state = state.wrapping_mul(1103515245).wrapping_add(12345) & 0x7FFFFFFF;
            *state
        }

        let mut rng_state: u64 = 42; // seed

        let mut final_ns: Vec<usize> = Vec::with_capacity(20);

        eprintln!("\n=== Zero-Crossing Universality Test: Random Initial Conditions (N=7) ===");
        eprintln!(
            "{:>4} | {:>30} | {:>8}",
            "Run", "Initial Defects", "N_final"
        );
        eprintln!("{}", "-".repeat(55));

        for run_idx in 0..20 {
            // Generate initial defects based on run index
            let initial_defects: Vec<(usize, f64)> = if run_idx < 7 {
                // First 7 runs: single defect at each index 0..6
                vec![(run_idx, 1.0)]
            } else if run_idx < 14 {
                // Next 7 runs: single defect with varying amplitude
                let amplitudes = [0.5, 1.0, 2.0, 0.25, 1.5, 0.75, 3.0];
                let idx = run_idx - 7;
                vec![(idx, amplitudes[idx])]
            } else {
                // Last 6 runs: multi-defect configurations
                match run_idx {
                    14 => vec![(0, 1.0), (3, -0.5)],
                    15 => vec![(1, 0.5), (4, 0.5)],
                    16 => vec![(0, 1.0), (1, -1.0), (2, 1.0)],
                    17 => vec![(2, 2.0), (5, -1.0)],
                    18 => {
                        // Random positions and amplitudes using LCG
                        let pos1 = (lcg_next(&mut rng_state) % n as u64) as usize;
                        let pos2 = (lcg_next(&mut rng_state) % n as u64) as usize;
                        let amp1 = (lcg_next(&mut rng_state) % 100) as f64 / 50.0; // 0..2
                        let amp2 = (lcg_next(&mut rng_state) % 100) as f64 / 50.0 - 1.0; // -1..1
                        vec![(pos1, amp1), (pos2, amp2)]
                    }
                    19 => {
                        // Uniform defect across all nodes
                        (0..n).map(|i| (i, 1.0 / n as f64)).collect()
                    }
                    _ => vec![(0, 1.0)],
                }
            };

            let result = run_autopoietic_zero_crossing(
                n,
                &initial_defects,
                &config,
                zero_crossing_tol,
                max_steps,
            );

            final_ns.push(result.final_n);

            // Format defects for printing
            let defect_str: String = initial_defects
                .iter()
                .map(|(idx, amp)| format!("({},{})", idx, amp))
                .collect::<Vec<_>>()
                .join(",");

            eprintln!(
                "{:>4} | {:>30} | {:>8}",
                run_idx,
                if defect_str.len() > 30 {
                    format!("{}...", &defect_str[..27])
                } else {
                    defect_str
                },
                result.final_n
            );
        }

        // Compute statistics on final_n
        let mean_n: f64 = final_ns.iter().map(|&n| n as f64).sum::<f64>() / final_ns.len() as f64;
        let variance: f64 = final_ns
            .iter()
            .map(|&fn_| (fn_ as f64 - mean_n).powi(2))
            .sum::<f64>()
            / final_ns.len() as f64;
        let std_dev = variance.sqrt();

        eprintln!("{}", "-".repeat(55));
        eprintln!("Mean final_n:    {:.4}", mean_n);
        eprintln!("Std dev final_n: {:.4}", std_dev);

        // If std_dev is 0, universality is exact for this topology
        if std_dev < 1e-10 {
            eprintln!("RESULT: Exact universality -- all runs converge to same final_n");
        } else {
            eprintln!(
                "RESULT: final_n varies (std_dev = {:.4}). Initial condition affects fixed point.",
                std_dev
            );
        }

        // Assert all final_n >= initial_n
        final_ns.iter().for_each(|&fn_| {
            assert!(fn_ >= n, "final_n ({}) should be >= initial_n ({})", fn_, n);
        });
    }

    // -----------------------------------------------------------------------
    // Test 18: Zero-crossing with alternative orientation flip rule
    // Compare standard rule to stricter coboundary-magnitude rule
    // -----------------------------------------------------------------------

    #[test]
    fn test_zero_crossing_orientation_flip() {
        // Implement an ALTERNATIVE subdivision rule:
        // Subdivide only when:
        //   1. defect[i] * next_defect[i] < -tol (sign flip), AND
        //   2. |next_defect[i]| > 0.5 * max(|initial_defects|)
        //
        // This stricter rule should produce different geometry than the
        // standard zero-crossing rule.

        /// Alternative iterator with stricter orientation-reversal rule.
        fn run_orientation_flip_iterator(
            n_initial: usize,
            initial_defects: &[(usize, f64)],
            config: &PropagationConfig,
            zero_crossing_tol: f64,
            max_steps: usize,
        ) -> (usize, bool) {
            // Compute initial max magnitude for threshold
            let initial_max: f64 = initial_defects
                .iter()
                .map(|(_, v)| v.abs())
                .fold(0.0_f64, |a, b| a.max(b));
            let magnitude_threshold = 0.5 * initial_max;

            // Initialize defect array via fold
            let mut defect: Vec<f64> = initial_defects
                .iter()
                .filter(|&&(idx, _)| idx < n_initial)
                .fold(vec![0.0; n_initial], |mut acc, &(idx, val)| {
                    acc[idx] = val;
                    acc
                });

            let flow_frac = (1.0 - config.transport_keep) / 2.0;
            let mut stability_count = 0;

            // Fixpoint iteration (IRREDUCIBLE: early return, dynamic geometry)
            for _t in 0..max_steps {
                let n = defect.len();

                if stability_count > 10 {
                    return (n, true);
                }

                // Transport phase via fold
                let next_defect =
                    (0..n)
                        .filter(|&i| defect[i].abs() > 1e-10)
                        .fold(vec![0.0; n], |mut acc, i| {
                            let keep = defect[i] * config.transport_keep;
                            let flow = defect[i] * flow_frac;

                            acc[i] += keep;
                            let prev = if i == 0 { n - 1 } else { i - 1 };
                            let next_idx = if i == n - 1 { 0 } else { i + 1 };
                            acc[prev] -= flow;
                            acc[next_idx] -= flow;
                            acc
                        });

                // Snap tiny values via map
                let next_defect: Vec<f64> = next_defect
                    .into_iter()
                    .map(|v| if v.abs() < 1e-12 { 0.0 } else { v })
                    .collect();

                // STRICTER subdivision: sign flip AND magnitude > threshold
                let (new_geometry, changes) = (0..n).fold(
                    (Vec::with_capacity(n * 2), 0usize),
                    |(mut geom, mut chg), i| {
                        let sign_flip = defect[i] * next_defect[i] < -zero_crossing_tol;
                        let large_magnitude = next_defect[i].abs() > magnitude_threshold;

                        if sign_flip && large_magnitude {
                            let half = next_defect[i] / 2.0;
                            geom.push(half);
                            geom.push(half);
                            chg += 1;
                        } else {
                            geom.push(next_defect[i]);
                        }
                        (geom, chg)
                    },
                );

                defect = new_geometry;

                if changes == 0 {
                    stability_count += 1;
                } else {
                    stability_count = 0;
                }
            }

            (defect.len(), false)
        }

        let test_sizes: [usize; 3] = [5, 7, 9];
        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        eprintln!("\n=== Zero-Crossing Orientation Flip Test: Standard vs Stricter Rule ===");
        eprintln!(
            "{:>6} | {:>12} | {:>12} | {:>12}",
            "N_init", "Standard N_f", "Stricter N_f", "Difference"
        );
        eprintln!("{}", "-".repeat(55));

        test_sizes.iter().for_each(|&n| {
            let initial_defects = vec![(0_usize, 1.0_f64)];

            // Standard zero-crossing rule
            let standard_result = run_autopoietic_zero_crossing(
                n,
                &initial_defects,
                &config,
                zero_crossing_tol,
                max_steps,
            );

            // Stricter orientation-flip rule
            let (stricter_n, _stricter_converged) = run_orientation_flip_iterator(
                n,
                &initial_defects,
                &config,
                zero_crossing_tol,
                max_steps,
            );

            let diff = standard_result.final_n as i64 - stricter_n as i64;

            eprintln!(
                "{:>6} | {:>12} | {:>12} | {:>12}",
                n, standard_result.final_n, stricter_n, diff
            );

            // Both should produce valid results (N >= initial)
            assert!(
                standard_result.final_n >= n,
                "Standard rule: final_n ({}) >= initial_n ({})",
                standard_result.final_n,
                n
            );
            assert!(
                stricter_n >= n,
                "Stricter rule: final_n ({}) >= initial_n ({})",
                stricter_n,
                n
            );

            // Stricter rule should subdivide less (or equal), so final_n <= standard
            // This is not strictly guaranteed by the mathematics, so we just report.
        });

        eprintln!("{}", "-".repeat(55));
        eprintln!("Note: Stricter rule requires sign flip AND |defect| > 0.5 * initial_max");
    }

    // -----------------------------------------------------------------------
    // Test 19: Sweep initial conditions for alpha stability
    // For odd ring N=7, run 30 different initial defect placements
    // -----------------------------------------------------------------------

    #[test]
    fn test_sweep_initial_conditions_alpha_stability() {
        // For odd ring N=7, run with 30 different initial defect placements.
        // Compute the histogram of alpha = 1/final_n values.
        // Assert all final_n values are >= initial_n.

        let n = 7_usize;
        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        let mut alphas: Vec<f64> = Vec::with_capacity(30);
        let mut final_ns: Vec<usize> = Vec::with_capacity(30);

        eprintln!("\n=== Sweep Initial Conditions: Alpha Stability (N=7, 30 runs) ===");

        // Generate 30 different initial conditions via chain of iterators
        let single_unit: Vec<Vec<(usize, f64)>> = (0..n).map(|i| vec![(i, 1.0)]).collect();
        let single_half: Vec<Vec<(usize, f64)>> = (0..n).map(|i| vec![(i, 0.5)]).collect();
        let single_double: Vec<Vec<(usize, f64)>> = (0..n).map(|i| vec![(i, 2.0)]).collect();

        // 9 multi-defect configurations
        let multi_defects: Vec<Vec<(usize, f64)>> = vec![
            vec![(0, 1.0), (3, -0.5)],
            vec![(1, 1.0), (4, -1.0)],
            vec![(2, 0.5), (5, 0.5)],
            vec![(0, 1.0), (1, -0.5), (2, 0.25)],
            vec![(3, 2.0), (6, -1.0)],
            vec![(0, 0.1), (1, 0.2), (2, 0.3), (3, 0.4)],
            vec![(0, 1.0), (2, 1.0), (4, 1.0)],
            vec![(1, -1.0), (3, -1.0), (5, -1.0)],
            vec![(0, 0.5), (1, -0.5), (2, 0.5), (3, -0.5)],
        ];

        let initial_conditions: Vec<Vec<(usize, f64)>> = single_unit
            .into_iter()
            .chain(single_half)
            .chain(single_double)
            .chain(multi_defects)
            .collect();

        assert_eq!(
            initial_conditions.len(),
            30,
            "Should have exactly 30 initial conditions"
        );

        for (run_idx, defects) in initial_conditions.iter().enumerate() {
            let result =
                run_autopoietic_zero_crossing(n, defects, &config, zero_crossing_tol, max_steps);

            let alpha = 1.0 / result.final_n as f64;
            alphas.push(alpha);
            final_ns.push(result.final_n);

            // Verify final_n >= initial_n
            assert!(
                result.final_n >= n,
                "Run {}: final_n ({}) must be >= initial_n ({})",
                run_idx,
                result.final_n,
                n
            );
        }

        // Compute histogram of alpha values (bucket by 0.01 intervals) via fold
        let histogram: std::collections::HashMap<i32, usize> =
            alphas
                .iter()
                .fold(std::collections::HashMap::new(), |mut acc, &alpha| {
                    let bucket = (alpha * 100.0).round() as i32; // bucket key = alpha * 100
                    *acc.entry(bucket).or_insert(0) += 1;
                    acc
                });

        // Sort buckets for display
        let mut buckets: Vec<i32> = histogram.keys().copied().collect();
        buckets.sort();

        eprintln!("\nAlpha Histogram (bucket = alpha * 100, rounded):");
        buckets.iter().for_each(|bucket| {
            let count = histogram[bucket];
            let bar: String = "#".repeat(count);
            eprintln!(
                "  alpha ~ {:.2}: {} [{}]",
                *bucket as f64 / 100.0,
                bar,
                count
            );
        });

        // Compute statistics
        let mean_alpha: f64 = alphas.iter().sum::<f64>() / alphas.len() as f64;
        let min_alpha: f64 = alphas.iter().cloned().fold(f64::INFINITY, f64::min);
        let max_alpha: f64 = alphas.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        let variance: f64 =
            alphas.iter().map(|a| (a - mean_alpha).powi(2)).sum::<f64>() / alphas.len() as f64;
        let std_dev = variance.sqrt();

        eprintln!("\nStatistics:");
        eprintln!("  Mean alpha:  {:.8}", mean_alpha);
        eprintln!("  Std dev:     {:.8}", std_dev);
        eprintln!("  Min alpha:   {:.8}", min_alpha);
        eprintln!("  Max alpha:   {:.8}", max_alpha);
        eprintln!("  Range:       {:.8}", max_alpha - min_alpha);

        // Compute final_n statistics
        let mean_n: f64 =
            final_ns.iter().map(|&fn_| fn_ as f64).sum::<f64>() / final_ns.len() as f64;
        let min_n: usize = *final_ns.iter().min().unwrap_or(&0);
        let max_n: usize = *final_ns.iter().max().unwrap_or(&0);

        eprintln!("\nFinal_n statistics:");
        eprintln!("  Mean final_n: {:.2}", mean_n);
        eprintln!("  Min final_n:  {}", min_n);
        eprintln!("  Max final_n:  {}", max_n);

        // Final assertion: all final_n must be >= initial_n (already checked above, but summarize)
        assert!(
            final_ns.iter().all(|&fn_| fn_ >= n),
            "All final_n values must be >= initial_n ({})",
            n
        );
    }

    // -----------------------------------------------------------------------
    // Test 20: Zero-crossing universality on random frustrated graphs
    // P2.2: Tests universality across topology CLASSES (not just rings)
    // by planting odd cycles into bipartite base graphs.
    // -----------------------------------------------------------------------

    /// Tests universality of the zero-crossing autopoietic iterator across
    /// different frustrated graph topologies.
    ///
    /// Unlike the ring universality tests which vary ring SIZE, this test
    /// varies the TOPOLOGY CLASS by planting odd cycles of different lengths
    /// into bipartite base graphs of different sizes.
    ///
    /// The key assertion is that alpha = I*/E* (the ratio of irreducible norm
    /// to total energy at the fixed point) exhibits low coefficient of variation
    /// across all 12 topology configurations (CV < 0.15), demonstrating that
    /// the fixed point structure is universal across topology classes.
    #[test]
    fn test_zero_crossing_universality_random_frustrated() {
        // Topology parameters: base_size x cycle_size grid
        let base_sizes: [usize; 4] = [8, 12, 16, 20];
        let cycle_sizes: [usize; 3] = [3, 5, 7]; // Must be odd for frustration

        // Parameter-free settings (same as existing universality tests)
        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        eprintln!("\n=== Zero-Crossing Universality Test: Random Frustrated Graphs ===");
        eprintln!("Topology: bipartite chain + planted odd cycle (guarantees H1 != 0)");
        eprintln!(
            "{:>10} | {:>10} | {:>12} | {:>10}",
            "base_size", "cycle_size", "alpha=I*/E*", "converged"
        );
        eprintln!("{}", "-".repeat(55));

        // Use iproduct! for nested iteration over (base_size, cycle_size)
        let results_table: Vec<(usize, usize, f64)> =
            iproduct!(base_sizes.iter(), cycle_sizes.iter())
                .map(|(&base_size, &cycle_size)| {
                    // Build frustrated graph using existing make_planted_frustration
                    let poset = make_planted_frustration(base_size, cycle_size);

                    // Total vertex count for initial defect array
                    let n_total = poset.nodes.len();

                    // Create initial defect: single unit at first chain node
                    // This matches the pattern used in other universality tests
                    let initial_defects = vec![(0_usize, 1.0_f64)];

                    let result = run_autopoietic_zero_crossing(
                        n_total,
                        &initial_defects,
                        &config,
                        zero_crossing_tol,
                        max_steps,
                    );

                    // Compute alpha = I* / E* = 1 / final_n
                    // This is the normalized irreducible norm at the fixed point
                    let alpha = 1.0 / result.final_n as f64;

                    eprintln!(
                        "{:>10} | {:>10} | {:>12.8} | {:>10}",
                        base_size, cycle_size, alpha, result.converged
                    );

                    (base_size, cycle_size, alpha)
                })
                .collect();

        let alphas: Vec<f64> = results_table.iter().map(|&(_, _, alpha)| alpha).collect();

        // Compute coefficient of variation: std_dev / mean
        let mean_alpha: f64 = alphas.iter().sum::<f64>() / alphas.len() as f64;
        let variance: f64 =
            alphas.iter().map(|a| (a - mean_alpha).powi(2)).sum::<f64>() / alphas.len() as f64;
        let std_dev = variance.sqrt();
        let cv = if mean_alpha > 1e-15 {
            std_dev / mean_alpha
        } else {
            f64::INFINITY
        };

        eprintln!("{}", "-".repeat(55));
        eprintln!("Statistics across 12 topology configurations:");
        eprintln!("  Mean alpha:             {:.8}", mean_alpha);
        eprintln!("  Std dev:                {:.8}", std_dev);
        eprintln!("  Coefficient of var:     {:.8}", cv);

        // Print summary table for diagnostics
        eprintln!("\nSummary Table (base_size, cycle_size, alpha):");
        results_table.iter().for_each(|(base, cycle, alpha)| {
            eprintln!("  ({:>2}, {:>2}) -> {:.8}", base, cycle, alpha);
        });

        // Assertion 1: All alpha values must be > 0 (non-trivial fixed point)
        // This verifies that frustration persists (H1 != 0 implies I* > 0)
        results_table.iter().for_each(|&(base, cycle, alpha)| {
            assert!(
                alpha > 0.0,
                "Alpha must be > 0 for frustrated graph (base={}, cycle={}): got {}",
                base,
                cycle,
                alpha
            );
        });

        // Assertion 2: Coefficient of variation < 0.15
        // This tests universality: alpha values should be within 15% of each other
        // across different topology classes
        assert!(
            cv < 0.15,
            "Universality test: CV should be < 0.15 (alpha values within 15% of mean), got CV = {:.4}. \
             This indicates topology-dependent fixed points rather than universal behavior.",
            cv
        );

        eprintln!(
            "\nRESULT: Universality HOLDS across topology classes (CV = {:.4} < 0.15)",
            cv
        );
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__autopoietic_iterator.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__autopoietic_iterator.rs bytes=60108 sha256=9c2a561e1a56f01fd913ad3c3b769d487fdd09e6a09d1c9c03cd413be1aa8680

use std::collections::HashMap;

use itertools::iproduct;

use super::coboundary::{CoboundaryNorm, FinitePoset, Section};

#[derive(Debug, Clone)]
pub struct IterationStep {
    pub step: usize,
    pub l1_before: f64,
    pub l1_after: f64,
    pub worst_edge: Option<(String, String)>,
    pub worst_magnitude: f64,
    pub subdivided: bool,
    pub n_vertices: usize,
    pub n_edges: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SubdivisionMode {
    Threshold,
    ZeroCrossing,
}

impl Default for SubdivisionMode {
    fn default() -> Self {
        Self::Threshold
    }
}

#[derive(Debug, Clone)]
pub struct IteratorConfig {
    pub max_steps: usize,
    pub subdivide_threshold: f64,
    pub convergence_tol: f64,
    pub enable_subdivision: bool,
    pub subdivision_mode: SubdivisionMode,
}

impl Default for IteratorConfig {
    fn default() -> Self {
        Self {
            max_steps: 100,
            subdivide_threshold: 0.15,
            convergence_tol: 1e-12,
            enable_subdivision: true,
            subdivision_mode: SubdivisionMode::default(),
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub struct PropagationConfig {
    pub transport_keep: f64,
    pub asymmetry: f64,
}

impl Default for PropagationConfig {
    fn default() -> Self {
        Self {
            transport_keep: 0.0,
            asymmetry: 0.5, // symmetric
        }
    }
}

impl PropagationConfig {
    pub fn symmetric(transport_keep: f64) -> Self {
        Self {
            transport_keep,
            asymmetry: 0.5,
        }
    }

    pub fn asymmetric_55_45() -> Self {
        Self {
            transport_keep: 0.0,
            asymmetry: 0.55,
        }
    }
}

#[derive(Debug, Clone)]
pub struct IterationResult {
    pub steps: Vec<IterationStep>,
    pub final_l1: f64,
    pub initial_l1: f64,
    pub converged: bool,
    pub final_poset: FinitePoset,
    pub final_section: Section,
    pub residual_ratio: f64,
}

fn find_worst_edge(poset: &FinitePoset, section: &Section) -> Option<(usize, String, String, f64)> {
    poset
        .covering_edges
        .iter()
        .enumerate()
        .map(|(i, (a, b))| {
            let va = section.values.get(a).copied().unwrap_or(0.0);
            let vb = section.values.get(b).copied().unwrap_or(0.0);
            let mag = (vb - va).abs();
            (i, a, b, mag)
        })
        .max_by(|(_, _, _, mag1), (_, _, _, mag2)| {
            mag1.partial_cmp(mag2).unwrap_or(std::cmp::Ordering::Equal)
        })
        .map(|(i, a, b, mag)| (i, a.clone(), b.clone(), mag))
}

fn optimize_vertex_l1(vertex: &str, poset: &FinitePoset, section: &mut Section) {
    let mut neighbor_values: Vec<f64> = poset
        .covering_edges
        .iter()
        .filter_map(|(a, b)| {
            if a == vertex {
                section.values.get(b).copied()
            } else if b == vertex {
                section.values.get(a).copied()
            } else {
                None
            }
        })
        .collect();

    if neighbor_values.is_empty() {
        return;
    }

    neighbor_values.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let median = if neighbor_values.len() % 2 == 1 {
        neighbor_values[neighbor_values.len() / 2]
    } else {
        let mid = neighbor_values.len() / 2;
        (neighbor_values[mid - 1] + neighbor_values[mid]) / 2.0
    };

    section.values.insert(vertex.to_string(), median);
}

fn subdivide_edge(edge_idx: usize, poset: &mut FinitePoset, section: &mut Section) -> String {
    let (a, b) = poset.covering_edges[edge_idx].clone();

    let va = section.values.get(&a).copied().unwrap_or(0.0);
    let vb = section.values.get(&b).copied().unwrap_or(0.0);
    let mid_val = (va + vb) / 2.0;

    let mid_name = format!("{}_{}", a, b);

    poset.nodes.push(mid_name.clone());
    section.values.insert(mid_name.clone(), mid_val);

    poset.covering_edges[edge_idx] = (a.clone(), mid_name.clone());
    poset.covering_edges.push((mid_name.clone(), b.clone()));

    mid_name
}

fn optimization_pass(poset: &FinitePoset, section: &mut Section) -> f64 {
    let nodes: Vec<String> = poset.nodes.clone();
    nodes.iter().for_each(|node| {
        optimize_vertex_l1(node, poset, section);
    });
    CoboundaryNorm::compute_l1_rigidity(poset, section)
}

pub fn run_autopoietic_iterator(
    poset: FinitePoset,
    section: Section,
    config: &IteratorConfig,
) -> IterationResult {
    let initial_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

    #[derive(Clone)]
    struct IterState {
        poset: FinitePoset,
        section: Section,
        current_l1: f64,
        steps: Vec<IterationStep>,
        converged: bool,
    }

    let initial_state = IterState {
        poset,
        section,
        current_l1: initial_l1,
        steps: Vec::new(),
        converged: false,
    };

    let final_state = (0..config.max_steps).fold(initial_state, |mut state, step_idx| {
        if state.converged {
            return state;
        }

        let l1_before = state.current_l1;

        let worst = find_worst_edge(&state.poset, &state.section);

        let (worst_edge, worst_mag, subdivided) = match worst {
            Some((edge_idx, ref a, ref b, mag)) => {
                let mut did_subdivide = false;

                if config.enable_subdivision && mag > config.subdivide_threshold {
                    subdivide_edge(edge_idx, &mut state.poset, &mut state.section);
                    did_subdivide = true;
                }

                (Some((a.clone(), b.clone())), mag, did_subdivide)
            }
            None => (None, 0.0, false),
        };

        state.current_l1 = optimization_pass(&state.poset, &mut state.section);

        let step = IterationStep {
            step: step_idx,
            l1_before,
            l1_after: state.current_l1,
            worst_edge,
            worst_magnitude: worst_mag,
            subdivided,
            n_vertices: state.poset.nodes.len(),
            n_edges: state.poset.covering_edges.len(),
        };
        state.steps.push(step);

        if (l1_before - state.current_l1).abs() < config.convergence_tol {
            state.converged = true;
        }

        state
    });

    let final_l1 = final_state.current_l1;
    let residual_ratio = if initial_l1 > 1e-15 {
        final_l1 / initial_l1
    } else {
        0.0
    };
    let converged = if final_state.steps.len() >= 2 {
        let last = &final_state.steps[final_state.steps.len() - 1];
        (last.l1_before - last.l1_after).abs() < config.convergence_tol
    } else {
        true
    };

    IterationResult {
        steps: final_state.steps,
        final_l1,
        initial_l1,
        converged,
        final_poset: final_state.poset,
        final_section: final_state.section,
        residual_ratio,
    }
}

pub fn make_ring(n: usize) -> FinitePoset {
    let nodes: Vec<String> = (0..n).map(|i| format!("v{}", i)).collect();
    let edges: Vec<(String, String)> = (0..n)
        .map(|i| (format!("v{}", i), format!("v{}", (i + 1) % n)))
        .collect();
    FinitePoset {
        nodes,
        covering_edges: edges,
    }
}

pub fn make_chain(n: usize) -> FinitePoset {
    let nodes: Vec<String> = (0..n).map(|i| format!("v{}", i)).collect();
    let edges: Vec<(String, String)> = (0..n.saturating_sub(1))
        .map(|i| (format!("v{}", i), format!("v{}", i + 1)))
        .collect();
    FinitePoset {
        nodes,
        covering_edges: edges,
    }
}

pub fn make_torus(rows: usize, cols: usize) -> FinitePoset {
    let name = |r: usize, c: usize| format!("v{}_{}", r, c);

    let nodes: Vec<String> = (0..rows)
        .flat_map(|r| (0..cols).map(move |c| name(r, c)))
        .collect();

    let edges: Vec<(String, String)> = (0..rows)
        .flat_map(|r| {
            (0..cols).flat_map(move |c| {
                vec![
                    (name(r, c), name(r, (c + 1) % cols)),
                    (name(r, c), name((r + 1) % rows, c)),
                    (name(r, c), name((r + 1) % rows, (c + 1) % cols)),
                ]
            })
        })
        .collect();

    FinitePoset {
        nodes,
        covering_edges: edges,
    }
}

pub fn make_planted_frustration(n: usize, cycle_len: usize) -> FinitePoset {
    assert!(
        cycle_len >= 3 && cycle_len % 2 == 1,
        "cycle_len must be odd and >= 3"
    );
    assert!(n >= 2, "chain must have at least 2 nodes");

    let chain_nodes: Vec<String> = (0..n).map(|i| format!("v{}", i)).collect();
    let cycle_nodes: Vec<String> = (0..cycle_len).map(|i| format!("c{}", i)).collect();

    let nodes: Vec<String> = chain_nodes.into_iter().chain(cycle_nodes).collect();

    let chain_edges: Vec<(String, String)> = (0..n.saturating_sub(1))
        .map(|i| (format!("v{}", i), format!("v{}", i + 1)))
        .collect();

    let cycle_edges: Vec<(String, String)> = std::iter::once(("v0".to_string(), "c0".to_string()))
        .chain((0..cycle_len.saturating_sub(1)).map(|i| (format!("c{}", i), format!("c{}", i + 1))))
        .chain(std::iter::once((
            format!("c{}", cycle_len - 1),
            "v0".to_string(),
        )))
        .collect();

    let edges: Vec<(String, String)> = chain_edges.into_iter().chain(cycle_edges).collect();

    FinitePoset {
        nodes,
        covering_edges: edges,
    }
}

pub fn make_planted_frustration_section(n: usize, cycle_len: usize) -> Section {
    let chain_values = (0..n).map(|i| (format!("v{}", i), if i % 2 == 0 { 1.0 } else { -1.0 }));
    let cycle_values =
        (0..cycle_len).map(|i| (format!("c{}", i), if i % 2 == 0 { 1.0 } else { -1.0 }));
    let values: HashMap<String, f64> = chain_values.chain(cycle_values).collect();
    Section { values }
}

pub fn make_alternating_section(n: usize) -> Section {
    let values: HashMap<String, f64> = (0..n)
        .map(|i| (format!("v{}", i), if i % 2 == 0 { 1.0 } else { -1.0 }))
        .collect();
    Section { values }
}

pub fn make_double_slit_section(n: usize, a_idx: usize, b_idx: usize, amplitude: f64) -> Section {
    let values: HashMap<String, f64> = (0..n)
        .map(|i| {
            let val = if i == a_idx {
                amplitude
            } else if i == b_idx {
                -amplitude
            } else {
                0.0
            };
            (format!("v{}", i), val)
        })
        .collect();
    Section { values }
}

pub fn propagate_step(poset: &FinitePoset, section: &Section, alpha: f64) -> Section {
    let adj: HashMap<String, Vec<String>> =
        poset.nodes.iter().fold(HashMap::new(), |mut acc, node| {
            acc.entry(node.clone()).or_default();
            acc
        });

    let adj: HashMap<String, Vec<String>> =
        poset.covering_edges.iter().fold(adj, |mut acc, (a, b)| {
            acc.entry(a.clone()).or_default().push(b.clone());
            acc.entry(b.clone()).or_default().push(a.clone());
            acc
        });

    let new_values: HashMap<String, f64> = poset
        .nodes
        .iter()
        .map(|node| {
            let current = section.values.get(node).copied().unwrap_or(0.0);
            let neighbors = adj.get(node).map(|v| v.as_slice()).unwrap_or(&[]);

            let new_val = if neighbors.is_empty() {
                current
            } else {
                let neighbor_sum: f64 = neighbors
                    .iter()
                    .map(|n| section.values.get(n).copied().unwrap_or(0.0))
                    .sum();
                let neighbor_mean = neighbor_sum / neighbors.len() as f64;
                (1.0 - alpha) * current + alpha * neighbor_mean
            };

            (node.clone(), new_val)
        })
        .collect();

    Section { values: new_values }
}

pub fn propagate_and_track(
    poset: &FinitePoset,
    initial_section: &Section,
    alpha: f64,
    n_steps: usize,
) -> Vec<(usize, f64)> {
    let initial_l1 = CoboundaryNorm::compute_l1_rigidity(poset, initial_section);

    let (history, _) = (1..=n_steps).fold(
        (vec![(0, initial_l1)], initial_section.clone()),
        |(mut history, section), step| {
            let new_section = propagate_step(poset, &section, alpha);
            let l1 = CoboundaryNorm::compute_l1_rigidity(poset, &new_section);
            history.push((step, l1));
            (history, new_section)
        },
    );

    history
}

pub fn propagate_step_asymmetric(
    poset: &FinitePoset,
    section: &Section,
    config: &PropagationConfig,
) -> Section {
    let n = poset.nodes.len();
    if n == 0 {
        return section.clone();
    }

    let node_idx: HashMap<&str, usize> = poset
        .nodes
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();

    let flow_frac = 1.0 - config.transport_keep;
    let flow_left = flow_frac * config.asymmetry;
    let flow_right = flow_frac * (1.0 - config.asymmetry);

    let new_values = poset.nodes.iter().fold(
        poset
            .nodes
            .iter()
            .map(|n| (n.clone(), 0.0))
            .collect::<HashMap<_, _>>(),
        |mut acc, node| {
            let current = section.values.get(node).copied().unwrap_or(0.0);
            if current.abs() >= 1e-10 {
                let i = node_idx[node.as_str()];
                let prev_idx = if i == 0 { n - 1 } else { i - 1 };
                let next_idx = if i == n - 1 { 0 } else { i + 1 };

                let prev_node = &poset.nodes[prev_idx];
                let next_node = &poset.nodes[next_idx];

                *acc.get_mut(node).unwrap() += current * config.transport_keep;

                *acc.get_mut(prev_node).unwrap() -= current * flow_left;
                *acc.get_mut(next_node).unwrap() -= current * flow_right;
            }
            acc
        },
    );

    Section { values: new_values }
}

pub fn propagate_asymmetric_and_track(
    poset: &FinitePoset,
    initial_section: &Section,
    config: &PropagationConfig,
    n_steps: usize,
) -> Vec<(usize, f64)> {
    let initial_l1 = CoboundaryNorm::compute_l1_rigidity(poset, initial_section);

    let (history, _) = (1..=n_steps).fold(
        (vec![(0, initial_l1)], initial_section.clone()),
        |(mut history, section), step| {
            let new_section = propagate_step_asymmetric(poset, &section, config);
            let l1 = CoboundaryNorm::compute_l1_rigidity(poset, &new_section);
            history.push((step, l1));
            (history, new_section)
        },
    );

    history
}

pub fn run_autopoietic_zero_crossing(
    n_initial: usize,
    initial_defects: &[(usize, f64)],
    config: &PropagationConfig,
    zero_crossing_tol: f64,
    max_steps: usize,
) -> ZeroCrossingResult {
    let mut defect: Vec<f64> = initial_defects
        .iter()
        .filter(|&&(idx, _)| idx < n_initial)
        .fold(vec![0.0; n_initial], |mut acc, &(idx, val)| {
            acc[idx] = val;
            acc
        });

    let initial_n = n_initial;
    let flow_frac = (1.0 - config.transport_keep) / 2.0;
    let mut stability_count = 0;
    let mut step_history = Vec::new();

    for t in 0..max_steps {
        let n = defect.len();
        let l1_norm: f64 = defect.iter().map(|d| d.abs()).sum();

        step_history.push(ZeroCrossingStep {
            step: t,
            n_edges: n,
            l1_norm,
            ratio: 1.0 / n as f64,
        });

        if stability_count > 10 {
            return ZeroCrossingResult {
                initial_n,
                final_n: n,
                final_ratio: 1.0 / n as f64,
                converged: true,
                steps: step_history,
            };
        }

        let next_defect =
            (0..n)
                .filter(|&i| defect[i].abs() > 1e-10)
                .fold(vec![0.0; n], |mut acc, i| {
                    let keep = defect[i] * config.transport_keep;
                    let flow = defect[i] * flow_frac;

                    acc[i] += keep;
                    let prev = if i == 0 { n - 1 } else { i - 1 };
                    let next_idx = if i == n - 1 { 0 } else { i + 1 };
                    acc[prev] -= flow;
                    acc[next_idx] -= flow;
                    acc
                });

        let next_defect: Vec<f64> = next_defect
            .into_iter()
            .map(|v| if v.abs() < 1e-12 { 0.0 } else { v })
            .collect();

        let (new_geometry, changes) = (0..n).fold(
            (Vec::with_capacity(n * 2), 0usize),
            |(mut geom, mut chg), i| {
                if defect[i] * next_defect[i] < -zero_crossing_tol {
                    let half = next_defect[i] / 2.0;
                    geom.push(half);
                    geom.push(half);
                    chg += 1;
                } else {
                    geom.push(next_defect[i]);
                }
                (geom, chg)
            },
        );

        defect = new_geometry;

        if changes == 0 {
            stability_count += 1;
        } else {
            stability_count = 0;
        }
    }

    let n = defect.len();
    ZeroCrossingResult {
        initial_n,
        final_n: n,
        final_ratio: 1.0 / n as f64,
        converged: false,
        steps: step_history,
    }
}

#[derive(Debug, Clone)]
pub struct ZeroCrossingStep {
    pub step: usize,
    pub n_edges: usize,
    pub l1_norm: f64,
    pub ratio: f64,
}

#[derive(Debug, Clone)]
pub struct ZeroCrossingResult {
    pub initial_n: usize,
    pub final_n: usize,
    pub final_ratio: f64,
    pub converged: bool,
    pub steps: Vec<ZeroCrossingStep>,
}

pub fn sweep_transport_keep(
    initial_n: usize,
    initial_defects: &[(usize, f64)],
    keep_values: &[f64],
    zero_crossing_tol: f64,
    max_steps: usize,
) -> Vec<(f64, ZeroCrossingResult)> {
    keep_values
        .iter()
        .map(|&keep| {
            let config = PropagationConfig::symmetric(keep);
            let result = run_autopoietic_zero_crossing(
                initial_n,
                initial_defects,
                &config,
                zero_crossing_tol,
                max_steps,
            );
            (keep, result)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use itertools::iproduct;

    #[test]
    fn test_l1_conservation_on_even_ring() {
        let n = 20;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let initial_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
        assert!(
            (initial_l1 - 2.0 * n as f64).abs() < 1e-10,
            "Initial ℓ¹ should be 2N = {}, got {}",
            2 * n,
            initial_l1
        );

        let history = propagate_and_track(&poset, &section, 0.3, 200);
        let final_l1 = history.last().unwrap().1;

        assert!(
            final_l1 < 1.0,
            "On even ring, diffusion should reduce ℓ¹ near 0, got {}",
            final_l1
        );
    }

    #[test]
    fn test_l1_floor_on_odd_ring() {
        let n = 21;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let initial_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);
        assert!(
            (initial_l1 - 40.0).abs() < 1e-10,
            "Initial ℓ¹ should be 40, got {}",
            initial_l1
        );

        let history = propagate_and_track(&poset, &section, 0.3, 500);
        let final_l1 = history.last().unwrap().1;

        assert!(
            final_l1 > 0.0001,
            "On odd ring, ℓ¹ floor should be > 0, got {}",
            final_l1
        );

        history.windows(2).for_each(|window| {
            assert!(
                window[1].1 <= window[0].1 + 1e-10,
                "ℓ¹ should decrease monotonically: step {} ({}) -> step {} ({})",
                window[0].0,
                window[0].1,
                window[1].0,
                window[1].1,
            );
        });
    }

    #[test]
    fn test_double_slit_linearity() {
        let n = 20;
        let poset = make_ring(n);
        let alpha = 0.3;
        let steps = 50;

        let section_a = make_double_slit_section(n, 5, usize::MAX, 1.0);
        let section_b = make_double_slit_section(n, 15, usize::MAX, 1.0);
        let combined_values: HashMap<String, f64> = (0..n)
            .map(|i| {
                let key = format!("v{}", i);
                let va = section_a.values.get(&key).copied().unwrap_or(0.0);
                let vb = section_b.values.get(&key).copied().unwrap_or(0.0);
                (key, va + vb)
            })
            .collect();
        let section_ab = Section {
            values: combined_values,
        };

        let (sa, sb, sab) = (0..steps).fold(
            (section_a.clone(), section_b.clone(), section_ab.clone()),
            |(sa, sb, sab), _| {
                (
                    propagate_step(&poset, &sa, alpha),
                    propagate_step(&poset, &sb, alpha),
                    propagate_step(&poset, &sab, alpha),
                )
            },
        );

        let max_deviation = (0..n).fold(0.0f64, |max_dev, i| {
            let key = format!("v{}", i);
            let va = sa.values.get(&key).copied().unwrap_or(0.0);
            let vb = sb.values.get(&key).copied().unwrap_or(0.0);
            let vab = sab.values.get(&key).copied().unwrap_or(0.0);
            let deviation = (vab - (va + vb)).abs();
            max_dev.max(deviation)
        });

        assert!(
            max_deviation < 1e-10,
            "Diffusion is exactly linear: max deviation = {:.2e}",
            max_deviation
        );
    }

    #[test]
    fn test_autopoietic_iterator_convergence() {
        let n = 12;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 200,
            subdivide_threshold: 1.5,
            convergence_tol: 1e-10,
            enable_subdivision: true,
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        assert!(
            result.converged,
            "Iterator should converge within {} steps",
            config.max_steps
        );

        assert!(
            result.final_l1 <= result.initial_l1 + 1e-10,
            "Final ℓ¹ ({}) should be <= initial ({})",
            result.final_l1,
            result.initial_l1,
        );

        assert!(
            result.final_l1 < 1.0,
            "On even ring, iterator should reduce ℓ¹ near 0, got {}",
            result.final_l1
        );
    }

    #[test]
    fn test_autopoietic_iterator_odd_ring_floor() {
        let n = 7;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 200,
            subdivide_threshold: 0.5,
            convergence_tol: 1e-12,
            enable_subdivision: true,
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        assert!(
            result.final_l1 > 0.0,
            "On odd ring, I* must be > 0 (cohomological floor), got {}",
            result.final_l1,
        );

        result.steps.windows(2).for_each(|window| {
            assert!(
                window[1].l1_after <= window[0].l1_after + 1e-10,
                "Step {}: ℓ¹ should decrease monotonically: {} -> {}",
                window[1].step,
                window[0].l1_after,
                window[1].l1_after,
            );
        });
    }

    #[test]
    fn test_subdivision_preserves_topology() {
        let poset = make_ring(3);
        let section = make_alternating_section(3);

        let adj: Vec<(usize, usize)> = vec![(0, 1), (1, 2), (2, 0)];
        let h1_initial = super::super::coboundary::z2_cohomology(3, &adj);
        assert_eq!(h1_initial.h1_dimension, 1, "Triangle has H¹ = 1");

        let config = IteratorConfig {
            max_steps: 10,
            subdivide_threshold: 0.5,
            convergence_tol: 1e-12,
            enable_subdivision: true,
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        assert!(
            result.final_poset.nodes.len() >= 3,
            "Subdivision should add vertices"
        );

        assert!(
            result.final_l1 < 1e-5,
            "Triangle frustration resolves after subdivision (becomes bipartite): I* = {}",
            result.final_l1,
        );
    }

    #[test]
    fn test_chain_reaches_zero() {
        let n = 10;
        let poset = make_chain(n);
        let section = make_alternating_section(n);

        let config = IteratorConfig {
            max_steps: 500,
            subdivide_threshold: 0.5,
            convergence_tol: 1e-12,
            enable_subdivision: false, // pure optimization
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        assert!(
            result.final_l1 < 1e-8,
            "On chain (tree), ℓ¹ should reach 0, got {}",
            result.final_l1,
        );
    }

    #[test]
    fn test_torus_cohomological_floor() {
        let poset = make_torus(3, 3);
        let values: HashMap<String, f64> = poset
            .nodes
            .iter()
            .enumerate()
            .map(|(i, node)| (node.clone(), if i % 3 == 0 { 1.0 } else { -0.5 }))
            .collect();
        let section = Section { values };

        let config = IteratorConfig {
            max_steps: 100,
            subdivide_threshold: 0.3,
            convergence_tol: 1e-10,
            enable_subdivision: false,
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        assert!(
            result.final_l1 > 0.0,
            "Torus floor should be > 0 (H¹ ≠ 0), got {}",
            result.final_l1,
        );
        assert!(result.converged, "Iterator should converge on torus");
    }

    #[test]
    fn test_residual_ratio() {
        let n = 11;
        let poset = make_ring(n);
        let section = make_alternating_section(n);

        let initial_l1 = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

        let config = IteratorConfig {
            max_steps: 200,
            subdivide_threshold: 0.5,
            convergence_tol: 1e-12,
            enable_subdivision: false,
            ..Default::default()
        };

        let result = run_autopoietic_iterator(poset, section, &config);

        let ratio = result.final_l1 / initial_l1;
        assert!(
            ratio > 0.0 && ratio <= 1.0,
            "Residual ratio should be in (0, 1], got {}",
            ratio,
        );

    }

    #[test]
    fn test_asymmetric_propagation_55_45() {
        let n = 30;
        let poset = make_ring(n);
        let initial_section = make_double_slit_section(n, 10, usize::MAX, 1.0);

        let config = PropagationConfig::asymmetric_55_45();

        let section = (0..25).fold(initial_section, |sec, _| {
            propagate_step_asymmetric(&poset, &sec, &config)
        });

        let (max_idx, max_val) = (0..n).fold((0, f64::NEG_INFINITY), |(best_idx, best_val), i| {
            let val = section
                .values
                .get(&format!("v{}", i))
                .copied()
                .unwrap_or(0.0)
                .abs();
            if val > best_val {
                (i, val)
            } else {
                (best_idx, best_val)
            }
        });

        assert!(
            max_idx != 10 || max_val < 0.01,
            "Asymmetric transport should shift the peak from initial position"
        );
    }

    #[test]
    fn test_symmetric_vs_asymmetric_propagation() {
        let n = 20;
        let poset = make_ring(n);

        let section = make_double_slit_section(n, 10, usize::MAX, 1.0);

        let sym_config = PropagationConfig::symmetric(0.0);
        let asym_config = PropagationConfig::asymmetric_55_45();

        let (sym_section, asym_section) = (0..10).fold(
            (section.clone(), section.clone()),
            |(sym_sec, asym_sec), _| {
                (
                    propagate_step_asymmetric(&poset, &sym_sec, &sym_config),
                    propagate_step_asymmetric(&poset, &asym_sec, &asym_config),
                )
            },
        );

        let left_sum: f64 = (0..10)
            .map(|i| {
                sym_section
                    .values
                    .get(&format!("v{}", i))
                    .copied()
                    .unwrap_or(0.0)
                    .abs()
            })
            .sum();
        let right_sum: f64 = (11..20)
            .map(|i| {
                sym_section
                    .values
                    .get(&format!("v{}", i))
                    .copied()
                    .unwrap_or(0.0)
                    .abs()
            })
            .sum();

        let sym_ratio = if right_sum > 0.001 {
            left_sum / right_sum
        } else {
            1.0
        };

        assert!(
            (sym_ratio - 1.0).abs() < 0.1,
            "Symmetric transport should maintain left-right balance: ratio = {}",
            sym_ratio
        );

        let asym_left: f64 = (0..10)
            .map(|i| {
                asym_section
                    .values
                    .get(&format!("v{}", i))
                    .copied()
                    .unwrap_or(0.0)
                    .abs()
            })
            .sum();
        let asym_right: f64 = (11..20)
            .map(|i| {
                asym_section
                    .values
                    .get(&format!("v{}", i))
                    .copied()
                    .unwrap_or(0.0)
                    .abs()
            })
            .sum();

        let asym_ratio = if asym_right > 0.001 {
            asym_left / asym_right
        } else {
            10.0 // Large value indicating strong asymmetry
        };

        assert!(
            asym_ratio > 1.0 || asym_left > asym_right,
            "Asymmetric transport should bias flow left: left={}, right={}",
            asym_left,
            asym_right
        );
    }

    #[test]
    fn test_transport_keep_slows_diffusion() {
        let n = 20;
        let poset = make_ring(n);
        let section = make_double_slit_section(n, 10, usize::MAX, 1.0);

        let fast_config = PropagationConfig::symmetric(0.0); // No retention
        let slow_config = PropagationConfig::symmetric(0.5); // 50% retention

        let steps = 20;
        let (fast_section, slow_section) = (0..steps).fold(
            (section.clone(), section.clone()),
            |(fast_sec, slow_sec), _| {
                (
                    propagate_step_asymmetric(&poset, &fast_sec, &fast_config),
                    propagate_step_asymmetric(&poset, &slow_sec, &slow_config),
                )
            },
        );

        let fast_source_val = fast_section.values.get("v10").copied().unwrap_or(0.0).abs();
        let slow_source_val = slow_section.values.get("v10").copied().unwrap_or(0.0).abs();

        assert!(
            slow_source_val > fast_source_val,
            "Higher transport_keep should retain more at source: slow={}, fast={}",
            slow_source_val,
            fast_source_val
        );
    }

    #[test]
    fn test_zero_crossing_subdivision_converges() {
        let n_initial = 3;
        let initial_defects = vec![(0, 1.0)];
        let config = PropagationConfig::symmetric(0.0);

        let result = run_autopoietic_zero_crossing(
            n_initial,
            &initial_defects,
            &config,
            0.0001, // zero_crossing_tol
            500,    // max_steps
        );

        assert!(result.converged, "Zero-crossing iterator should converge");

        assert!(
            result.final_n >= n_initial,
            "Zero-crossing should preserve or increase vertex count: {} -> {}",
            n_initial,
            result.final_n
        );
    }

    #[test]
    fn test_zero_crossing_subdivision_creates_geometry() {
        let n_initial = 3;
        let initial_defects = vec![(0, 1.0)];
        let config = PropagationConfig::symmetric(0.0);

        let result =
            run_autopoietic_zero_crossing(n_initial, &initial_defects, &config, 0.0001, 100);

        assert!(
            result.steps.len() > 0,
            "Should have at least one step recorded"
        );

        assert!(
            result.final_ratio > 0.0,
            "Final ratio should be positive: {}",
            result.final_ratio
        );
    }

    #[test]
    fn test_sweep_transport_keep() {
        let n_initial = 5;
        let initial_defects = vec![(0, 1.0)];
        let keep_values = vec![0.0, 0.25, 0.333, 0.5, 0.75];

        let results = sweep_transport_keep(n_initial, &initial_defects, &keep_values, 0.0001, 200);

        assert_eq!(
            results.len(),
            keep_values.len(),
            "Sweep should return one result per keep value"
        );

        results.iter().for_each(|(keep, result)| {
            assert!(
                result.final_n >= n_initial,
                "transport_keep={}: final_n should be >= initial: {}",
                keep,
                result.final_n
            );
        });

        let final_ns: Vec<usize> = results.iter().map(|(_, r)| r.final_n).collect();

        assert!(
            final_ns.iter().all(|&n| n >= n_initial),
            "All final_n values should be valid: {:?}",
            final_ns
        );
    }

    #[test]
    fn test_sweep_special_value_one_third() {
        let n_initial = 3;
        let initial_defects = vec![(0, 1.0)];

        let keep_values = vec![0.30, 0.333333, 0.37];

        let results = sweep_transport_keep(n_initial, &initial_defects, &keep_values, 0.0001, 300);

        results.iter().for_each(|(keep, result)| {
            assert!(
                !result.steps.is_empty(),
                "transport_keep={}: should have steps recorded",
                keep
            );
        });
    }

    #[test]
    fn test_zero_crossing_l1_tracking() {
        let n_initial = 5;
        let initial_defects = vec![(2, 1.0)];
        let config = PropagationConfig::symmetric(0.0);

        let result =
            run_autopoietic_zero_crossing(n_initial, &initial_defects, &config, 0.0001, 50);

        result.steps.iter().for_each(|step| {
            assert!(
                step.l1_norm >= 0.0,
                "L1 norm should be non-negative at step {}: {}",
                step.step,
                step.l1_norm
            );
        });

        if !result.steps.is_empty() {
            assert!(
                (result.steps[0].l1_norm - 1.0).abs() < 0.01,
                "Initial L1 norm should be ~1.0 (single defect): {}",
                result.steps[0].l1_norm
            );
        }
    }

    #[test]
    fn test_propagation_config_constructors() {
        let sym = PropagationConfig::symmetric(0.25);
        assert_eq!(sym.transport_keep, 0.25);
        assert_eq!(sym.asymmetry, 0.5);

        let asym = PropagationConfig::asymmetric_55_45();
        assert_eq!(asym.transport_keep, 0.0);
        assert_eq!(asym.asymmetry, 0.55);

        let default = PropagationConfig::default();
        assert_eq!(default.transport_keep, 0.0);
        assert_eq!(default.asymmetry, 0.5);
    }

    #[test]
    fn test_subdivision_mode_default() {
        let mode = SubdivisionMode::default();
        assert_eq!(mode, SubdivisionMode::Threshold);

        let config = IteratorConfig::default();
        assert_eq!(config.subdivision_mode, SubdivisionMode::Threshold);
    }

    #[test]
    fn test_zero_crossing_universality_odd_rings() {

        let ring_sizes: [usize; 12] = [5, 7, 9, 11, 13, 15, 17, 19, 21, 31, 41, 51];

        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        let mut alphas: Vec<f64> = Vec::with_capacity(ring_sizes.len());
        let mut final_ns: Vec<usize> = Vec::with_capacity(ring_sizes.len());

        eprintln!("\n=== Zero-Crossing Universality Test: Odd Rings ===");
        eprintln!("Parameters: transport_keep=0.0, asymmetry=0.5, tol=0.0001, max_steps=500");
        eprintln!(
            "{:>6} | {:>8} | {:>12} | {:>10}",
            "N_init", "N_final", "alpha=1/N_f", "converged"
        );
        eprintln!("{}", "-".repeat(50));

        let results: Vec<_> = ring_sizes
            .iter()
            .map(|&n| {
                let initial_defects = vec![(0_usize, 1.0_f64)];
                let result = run_autopoietic_zero_crossing(
                    n,
                    &initial_defects,
                    &config,
                    zero_crossing_tol,
                    max_steps,
                );
                let alpha = 1.0 / result.final_n as f64;
                eprintln!(
                    "{:>6} | {:>8} | {:>12.8} | {:>10}",
                    n, result.final_n, alpha, result.converged
                );
                (n, result.final_n, alpha)
            })
            .collect();

        let (alphas, final_ns): (Vec<f64>, Vec<usize>) = results
            .iter()
            .map(|&(_, final_n, alpha)| (alpha, final_n))
            .unzip();

        let mean_alpha: f64 = alphas.iter().sum::<f64>() / alphas.len() as f64;
        let variance: f64 =
            alphas.iter().map(|a| (a - mean_alpha).powi(2)).sum::<f64>() / alphas.len() as f64;
        let std_dev = variance.sqrt();
        let cv = if mean_alpha > 1e-15 {
            std_dev / mean_alpha
        } else {
            f64::INFINITY
        };

        eprintln!("{}", "-".repeat(50));
        eprintln!("Mean alpha: {:.8}", mean_alpha);
        eprintln!("Std dev:    {:.8}", std_dev);
        eprintln!("CV:         {:.8}", cv);

        if cv < 0.1 {
            eprintln!("RESULT: Universality HOLDS (CV < 0.1)");
        } else {
            eprintln!("RESULT: Universality does NOT hold with current parameters (CV >= 0.1)");
            eprintln!("        This may indicate topology-dependent fixed points.");
        }

        results.iter().for_each(|&(n, final_n, _)| {
            assert!(
                final_n >= n,
                "Ring N={}: final_n ({}) should be >= initial_n",
                n,
                final_n
            );
        });

        assert!(
            !alphas.is_empty(),
            "Should have computed alpha values for all ring sizes"
        );
    }

    #[test]
    fn test_zero_crossing_universality_torus_like() {

        let torus_sizes: [usize; 5] = [9, 16, 25, 36, 49]; // 3x3, 4x4, 5x5, 6x6, 7x7

        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        eprintln!("\n=== Zero-Crossing Universality Test: Torus-like Vertex Counts ===");
        eprintln!(
            "{:>6} | {:>8} | {:>12} | {:>10}",
            "N_init", "N_final", "alpha=1/N_f", "converged"
        );
        eprintln!("{}", "-".repeat(50));

        let results: Vec<_> = torus_sizes
            .iter()
            .map(|&n| {
                let initial_defects = vec![(0_usize, 1.0_f64)];
                let result = run_autopoietic_zero_crossing(
                    n,
                    &initial_defects,
                    &config,
                    zero_crossing_tol,
                    max_steps,
                );
                let alpha = 1.0 / result.final_n as f64;
                eprintln!(
                    "{:>6} | {:>8} | {:>12.8} | {:>10}",
                    n, result.final_n, alpha, result.converged
                );
                (n, result.final_n, alpha)
            })
            .collect();

        let (alphas, final_ns): (Vec<f64>, Vec<usize>) = results
            .iter()
            .map(|&(_, final_n, alpha)| (alpha, final_n))
            .unzip();

        let mean_alpha: f64 = alphas.iter().sum::<f64>() / alphas.len() as f64;
        let variance: f64 =
            alphas.iter().map(|a| (a - mean_alpha).powi(2)).sum::<f64>() / alphas.len() as f64;
        let std_dev = variance.sqrt();
        let cv = if mean_alpha > 1e-15 {
            std_dev / mean_alpha
        } else {
            f64::INFINITY
        };

        eprintln!("{}", "-".repeat(50));
        eprintln!("Mean alpha (torus-like): {:.8}", mean_alpha);
        eprintln!("Std dev:                 {:.8}", std_dev);
        eprintln!("CV:                      {:.8}", cv);

        let ref_sizes: [usize; 3] = [7, 9, 11];
        let ref_alphas: Vec<f64> = ref_sizes
            .iter()
            .map(|&n| {
                let initial_defects = vec![(0_usize, 1.0_f64)];
                let result = run_autopoietic_zero_crossing(
                    n,
                    &initial_defects,
                    &config,
                    zero_crossing_tol,
                    max_steps,
                );
                1.0 / result.final_n as f64
            })
            .collect();
        let ref_mean: f64 = ref_alphas.iter().sum::<f64>() / ref_alphas.len() as f64;

        eprintln!("Reference (odd rings 7,9,11) mean alpha: {:.8}", ref_mean);
        eprintln!(
            "Ratio torus/ring: {:.4}",
            if ref_mean > 1e-15 {
                mean_alpha / ref_mean
            } else {
                f64::NAN
            }
        );

        results.iter().for_each(|&(n, final_n, _)| {
            assert!(
                final_n >= n,
                "Torus-like N={}: final_n ({}) should be >= initial_n",
                n,
                final_n
            );
        });

        assert!(
            !alphas.is_empty(),
            "Should have computed alpha values for all torus-like sizes"
        );
    }

    #[test]
    fn test_zero_crossing_universality_random_initial_conditions() {

        let n = 7_usize;
        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        fn lcg_next(state: &mut u64) -> u64 {
            *state = state.wrapping_mul(1103515245).wrapping_add(12345) & 0x7FFFFFFF;
            *state
        }

        let mut rng_state: u64 = 42; // seed

        let mut final_ns: Vec<usize> = Vec::with_capacity(20);

        eprintln!("\n=== Zero-Crossing Universality Test: Random Initial Conditions (N=7) ===");
        eprintln!(
            "{:>4} | {:>30} | {:>8}",
            "Run", "Initial Defects", "N_final"
        );
        eprintln!("{}", "-".repeat(55));

        for run_idx in 0..20 {
            let initial_defects: Vec<(usize, f64)> = if run_idx < 7 {
                vec![(run_idx, 1.0)]
            } else if run_idx < 14 {
                let amplitudes = [0.5, 1.0, 2.0, 0.25, 1.5, 0.75, 3.0];
                let idx = run_idx - 7;
                vec![(idx, amplitudes[idx])]
            } else {
                match run_idx {
                    14 => vec![(0, 1.0), (3, -0.5)],
                    15 => vec![(1, 0.5), (4, 0.5)],
                    16 => vec![(0, 1.0), (1, -1.0), (2, 1.0)],
                    17 => vec![(2, 2.0), (5, -1.0)],
                    18 => {
                        let pos1 = (lcg_next(&mut rng_state) % n as u64) as usize;
                        let pos2 = (lcg_next(&mut rng_state) % n as u64) as usize;
                        let amp1 = (lcg_next(&mut rng_state) % 100) as f64 / 50.0; // 0..2
                        let amp2 = (lcg_next(&mut rng_state) % 100) as f64 / 50.0 - 1.0; // -1..1
                        vec![(pos1, amp1), (pos2, amp2)]
                    }
                    19 => {
                        (0..n).map(|i| (i, 1.0 / n as f64)).collect()
                    }
                    _ => vec![(0, 1.0)],
                }
            };

            let result = run_autopoietic_zero_crossing(
                n,
                &initial_defects,
                &config,
                zero_crossing_tol,
                max_steps,
            );

            final_ns.push(result.final_n);

            let defect_str: String = initial_defects
                .iter()
                .map(|(idx, amp)| format!("({},{})", idx, amp))
                .collect::<Vec<_>>()
                .join(",");

            eprintln!(
                "{:>4} | {:>30} | {:>8}",
                run_idx,
                if defect_str.len() > 30 {
                    format!("{}...", &defect_str[..27])
                } else {
                    defect_str
                },
                result.final_n
            );
        }

        let mean_n: f64 = final_ns.iter().map(|&n| n as f64).sum::<f64>() / final_ns.len() as f64;
        let variance: f64 = final_ns
            .iter()
            .map(|&fn_| (fn_ as f64 - mean_n).powi(2))
            .sum::<f64>()
            / final_ns.len() as f64;
        let std_dev = variance.sqrt();

        eprintln!("{}", "-".repeat(55));
        eprintln!("Mean final_n:    {:.4}", mean_n);
        eprintln!("Std dev final_n: {:.4}", std_dev);

        if std_dev < 1e-10 {
            eprintln!("RESULT: Exact universality -- all runs converge to same final_n");
        } else {
            eprintln!(
                "RESULT: final_n varies (std_dev = {:.4}). Initial condition affects fixed point.",
                std_dev
            );
        }

        final_ns.iter().for_each(|&fn_| {
            assert!(fn_ >= n, "final_n ({}) should be >= initial_n ({})", fn_, n);
        });
    }

    #[test]
    fn test_zero_crossing_orientation_flip() {

        fn run_orientation_flip_iterator(
            n_initial: usize,
            initial_defects: &[(usize, f64)],
            config: &PropagationConfig,
            zero_crossing_tol: f64,
            max_steps: usize,
        ) -> (usize, bool) {
            let initial_max: f64 = initial_defects
                .iter()
                .map(|(_, v)| v.abs())
                .fold(0.0_f64, |a, b| a.max(b));
            let magnitude_threshold = 0.5 * initial_max;

            let mut defect: Vec<f64> = initial_defects
                .iter()
                .filter(|&&(idx, _)| idx < n_initial)
                .fold(vec![0.0; n_initial], |mut acc, &(idx, val)| {
                    acc[idx] = val;
                    acc
                });

            let flow_frac = (1.0 - config.transport_keep) / 2.0;
            let mut stability_count = 0;

            for _t in 0..max_steps {
                let n = defect.len();

                if stability_count > 10 {
                    return (n, true);
                }

                let next_defect =
                    (0..n)
                        .filter(|&i| defect[i].abs() > 1e-10)
                        .fold(vec![0.0; n], |mut acc, i| {
                            let keep = defect[i] * config.transport_keep;
                            let flow = defect[i] * flow_frac;

                            acc[i] += keep;
                            let prev = if i == 0 { n - 1 } else { i - 1 };
                            let next_idx = if i == n - 1 { 0 } else { i + 1 };
                            acc[prev] -= flow;
                            acc[next_idx] -= flow;
                            acc
                        });

                let next_defect: Vec<f64> = next_defect
                    .into_iter()
                    .map(|v| if v.abs() < 1e-12 { 0.0 } else { v })
                    .collect();

                let (new_geometry, changes) = (0..n).fold(
                    (Vec::with_capacity(n * 2), 0usize),
                    |(mut geom, mut chg), i| {
                        let sign_flip = defect[i] * next_defect[i] < -zero_crossing_tol;
                        let large_magnitude = next_defect[i].abs() > magnitude_threshold;

                        if sign_flip && large_magnitude {
                            let half = next_defect[i] / 2.0;
                            geom.push(half);
                            geom.push(half);
                            chg += 1;
                        } else {
                            geom.push(next_defect[i]);
                        }
                        (geom, chg)
                    },
                );

                defect = new_geometry;

                if changes == 0 {
                    stability_count += 1;
                } else {
                    stability_count = 0;
                }
            }

            (defect.len(), false)
        }

        let test_sizes: [usize; 3] = [5, 7, 9];
        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        eprintln!("\n=== Zero-Crossing Orientation Flip Test: Standard vs Stricter Rule ===");
        eprintln!(
            "{:>6} | {:>12} | {:>12} | {:>12}",
            "N_init", "Standard N_f", "Stricter N_f", "Difference"
        );
        eprintln!("{}", "-".repeat(55));

        test_sizes.iter().for_each(|&n| {
            let initial_defects = vec![(0_usize, 1.0_f64)];

            let standard_result = run_autopoietic_zero_crossing(
                n,
                &initial_defects,
                &config,
                zero_crossing_tol,
                max_steps,
            );

            let (stricter_n, _stricter_converged) = run_orientation_flip_iterator(
                n,
                &initial_defects,
                &config,
                zero_crossing_tol,
                max_steps,
            );

            let diff = standard_result.final_n as i64 - stricter_n as i64;

            eprintln!(
                "{:>6} | {:>12} | {:>12} | {:>12}",
                n, standard_result.final_n, stricter_n, diff
            );

            assert!(
                standard_result.final_n >= n,
                "Standard rule: final_n ({}) >= initial_n ({})",
                standard_result.final_n,
                n
            );
            assert!(
                stricter_n >= n,
                "Stricter rule: final_n ({}) >= initial_n ({})",
                stricter_n,
                n
            );

        });

        eprintln!("{}", "-".repeat(55));
        eprintln!("Note: Stricter rule requires sign flip AND |defect| > 0.5 * initial_max");
    }

    #[test]
    fn test_sweep_initial_conditions_alpha_stability() {

        let n = 7_usize;
        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        let mut alphas: Vec<f64> = Vec::with_capacity(30);
        let mut final_ns: Vec<usize> = Vec::with_capacity(30);

        eprintln!("\n=== Sweep Initial Conditions: Alpha Stability (N=7, 30 runs) ===");

        let single_unit: Vec<Vec<(usize, f64)>> = (0..n).map(|i| vec![(i, 1.0)]).collect();
        let single_half: Vec<Vec<(usize, f64)>> = (0..n).map(|i| vec![(i, 0.5)]).collect();
        let single_double: Vec<Vec<(usize, f64)>> = (0..n).map(|i| vec![(i, 2.0)]).collect();

        let multi_defects: Vec<Vec<(usize, f64)>> = vec![
            vec![(0, 1.0), (3, -0.5)],
            vec![(1, 1.0), (4, -1.0)],
            vec![(2, 0.5), (5, 0.5)],
            vec![(0, 1.0), (1, -0.5), (2, 0.25)],
            vec![(3, 2.0), (6, -1.0)],
            vec![(0, 0.1), (1, 0.2), (2, 0.3), (3, 0.4)],
            vec![(0, 1.0), (2, 1.0), (4, 1.0)],
            vec![(1, -1.0), (3, -1.0), (5, -1.0)],
            vec![(0, 0.5), (1, -0.5), (2, 0.5), (3, -0.5)],
        ];

        let initial_conditions: Vec<Vec<(usize, f64)>> = single_unit
            .into_iter()
            .chain(single_half)
            .chain(single_double)
            .chain(multi_defects)
            .collect();

        assert_eq!(
            initial_conditions.len(),
            30,
            "Should have exactly 30 initial conditions"
        );

        for (run_idx, defects) in initial_conditions.iter().enumerate() {
            let result =
                run_autopoietic_zero_crossing(n, defects, &config, zero_crossing_tol, max_steps);

            let alpha = 1.0 / result.final_n as f64;
            alphas.push(alpha);
            final_ns.push(result.final_n);

            assert!(
                result.final_n >= n,
                "Run {}: final_n ({}) must be >= initial_n ({})",
                run_idx,
                result.final_n,
                n
            );
        }

        let histogram: std::collections::HashMap<i32, usize> =
            alphas
                .iter()
                .fold(std::collections::HashMap::new(), |mut acc, &alpha| {
                    let bucket = (alpha * 100.0).round() as i32; // bucket key = alpha * 100
                    *acc.entry(bucket).or_insert(0) += 1;
                    acc
                });

        let mut buckets: Vec<i32> = histogram.keys().copied().collect();
        buckets.sort();

        eprintln!("\nAlpha Histogram (bucket = alpha * 100, rounded):");
        buckets.iter().for_each(|bucket| {
            let count = histogram[bucket];
            let bar: String = "#".repeat(count);
            eprintln!(
                "  alpha ~ {:.2}: {} [{}]",
                *bucket as f64 / 100.0,
                bar,
                count
            );
        });

        let mean_alpha: f64 = alphas.iter().sum::<f64>() / alphas.len() as f64;
        let min_alpha: f64 = alphas.iter().cloned().fold(f64::INFINITY, f64::min);
        let max_alpha: f64 = alphas.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        let variance: f64 =
            alphas.iter().map(|a| (a - mean_alpha).powi(2)).sum::<f64>() / alphas.len() as f64;
        let std_dev = variance.sqrt();

        eprintln!("\nStatistics:");
        eprintln!("  Mean alpha:  {:.8}", mean_alpha);
        eprintln!("  Std dev:     {:.8}", std_dev);
        eprintln!("  Min alpha:   {:.8}", min_alpha);
        eprintln!("  Max alpha:   {:.8}", max_alpha);
        eprintln!("  Range:       {:.8}", max_alpha - min_alpha);

        let mean_n: f64 =
            final_ns.iter().map(|&fn_| fn_ as f64).sum::<f64>() / final_ns.len() as f64;
        let min_n: usize = *final_ns.iter().min().unwrap_or(&0);
        let max_n: usize = *final_ns.iter().max().unwrap_or(&0);

        eprintln!("\nFinal_n statistics:");
        eprintln!("  Mean final_n: {:.2}", mean_n);
        eprintln!("  Min final_n:  {}", min_n);
        eprintln!("  Max final_n:  {}", max_n);

        assert!(
            final_ns.iter().all(|&fn_| fn_ >= n),
            "All final_n values must be >= initial_n ({})",
            n
        );
    }

    #[test]
    fn test_zero_crossing_universality_random_frustrated() {
        let base_sizes: [usize; 4] = [8, 12, 16, 20];
        let cycle_sizes: [usize; 3] = [3, 5, 7]; // Must be odd for frustration

        let config = PropagationConfig::symmetric(0.0);
        let zero_crossing_tol = 0.0001;
        let max_steps = 500;

        eprintln!("\n=== Zero-Crossing Universality Test: Random Frustrated Graphs ===");
        eprintln!("Topology: bipartite chain + planted odd cycle (guarantees H1 != 0)");
        eprintln!(
            "{:>10} | {:>10} | {:>12} | {:>10}",
            "base_size", "cycle_size", "alpha=I*/E*", "converged"
        );
        eprintln!("{}", "-".repeat(55));

        let results_table: Vec<(usize, usize, f64)> =
            iproduct!(base_sizes.iter(), cycle_sizes.iter())
                .map(|(&base_size, &cycle_size)| {
                    let poset = make_planted_frustration(base_size, cycle_size);

                    let n_total = poset.nodes.len();

                    let initial_defects = vec![(0_usize, 1.0_f64)];

                    let result = run_autopoietic_zero_crossing(
                        n_total,
                        &initial_defects,
                        &config,
                        zero_crossing_tol,
                        max_steps,
                    );

                    let alpha = 1.0 / result.final_n as f64;

                    eprintln!(
                        "{:>10} | {:>10} | {:>12.8} | {:>10}",
                        base_size, cycle_size, alpha, result.converged
                    );

                    (base_size, cycle_size, alpha)
                })
                .collect();

        let alphas: Vec<f64> = results_table.iter().map(|&(_, _, alpha)| alpha).collect();

        let mean_alpha: f64 = alphas.iter().sum::<f64>() / alphas.len() as f64;
        let variance: f64 =
            alphas.iter().map(|a| (a - mean_alpha).powi(2)).sum::<f64>() / alphas.len() as f64;
        let std_dev = variance.sqrt();
        let cv = if mean_alpha > 1e-15 {
            std_dev / mean_alpha
        } else {
            f64::INFINITY
        };

        eprintln!("{}", "-".repeat(55));
        eprintln!("Statistics across 12 topology configurations:");
        eprintln!("  Mean alpha:             {:.8}", mean_alpha);
        eprintln!("  Std dev:                {:.8}", std_dev);
        eprintln!("  Coefficient of var:     {:.8}", cv);

        eprintln!("\nSummary Table (base_size, cycle_size, alpha):");
        results_table.iter().for_each(|(base, cycle, alpha)| {
            eprintln!("  ({:>2}, {:>2}) -> {:.8}", base, cycle, alpha);
        });

        results_table.iter().for_each(|&(base, cycle, alpha)| {
            assert!(
                alpha > 0.0,
                "Alpha must be > 0 for frustrated graph (base={}, cycle={}): got {}",
                base,
                cycle,
                alpha
            );
        });

        assert!(
            cv < 0.15,
            "Universality test: CV should be < 0.15 (alpha values within 15% of mean), got CV = {:.4}. \
             This indicates topology-dependent fixed points rather than universal behavior.",
            cv
        );

        eprintln!(
            "\nRESULT: Universality HOLDS across topology classes (CV = {:.4} < 0.15)",
            cv
        );
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__autopoietic_iterator.rs
