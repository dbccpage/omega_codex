// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l035__gauge_optimizer.rs bytes=27642 sha256=5c0a85ecdaf81168f3be484d2d4a901b5a788672cae1d75d28d5446c0c70258f
//! --- yaml
//! title: gauge_optimizer
//! file_name: gauge_optimizer.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l035/gauge_optimizer.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: FSP Ring 2 — REDUCE Sign Variation via Gauge Optimization
//! substrate: Rust
//! content_hash: d0bb4a310c5ca9f85b1cae4b88d8cc121e3d64faba6b39e1fca53170e7480d98
//! version: 1
//! ---
//!
//! # FSP Ring 2: Gauge Optimizer — Sign Variation Reduction
//!
//! Implements the "REDUCE" ring of the FSP Lambda Attack Plan.
//! When Ring 1 (symmetry analysis) fails to find a sign-free basis,
//! this module attempts to **minimize** sign flips by finding the optimal
//! Z₂ gauge transformation.
//!
//! ## Mathematical Foundation
//!
//! Given sign function σ: V → {+1, -1} on the configuration graph G,
//! a gauge transformation g: V → {+1, -1} modifies the sign pattern:
//!
//! ```text
//! σ'(x) = g(x) · σ(x)
//! ```
//!
//! The optimal gauge minimizes total variation:
//!
//! ```text
//! g* = argmin_g TV_G(g · σ) = argmin_g Σ_{(x,y)∈E} |g(y)σ(y) - g(x)σ(x)|
//! ```
//!
//! This is a **minimum-weight cut** problem on the sign-flip graph.
//! For Z₂ gauge fields, it reduces to finding the minimum bisection
//! of the sign-flip boundary.
//!
//! ## Tower Dependencies
//!
//! - **L037** (Graph Theory) — graph algorithms, min-cut
//! - **L014** (Optimization) — LP relaxation for gauge minimization
//! - **L166** (Wasserstein Descent) — iterative ℓ¹ repair (Autopoietic Iterator)
//! - **COB** (Coboundary Engine) — TV_G computation, Z₂ cohomology
//! - **L097** (Quantum PL) — sign tracking, `SignTraceData`
//!
//! ## The Pipeline (Ring 2 Composition)
//!
//! ```text
//! config_sample()     → [L037: random walk on config graph]
//! frustration_probe() → [COB: local H¹ estimate from sampled cycles]
//! tv_estimate()       → [COB: TV_G(σ) from sampled edges]
//! gauge_optimize()    → [L014: min-cut / greedy gauge search]
//! apply_gauge()       → [L097: transform sign pattern]
//! evaluate()          → [COB: re-estimate TV_G after transformation]
//! iterate()           → [L166: Wasserstein descent loop]
//! ```
//!
//! ## Paper Reference
//!
//! Paper 013 §4.2: Basis optimization as gauge minimization.
//! Paper 013 §5.3: Discrete Wasserstein gradient flow.

use serde::{Deserialize, Serialize};
use std::collections::VecDeque;

// ============================================================================
// 1. Core types
// ============================================================================

/// A Z₂ gauge field on a graph: assigns +1 or -1 to each vertex.
#[derive(Debug, Clone)]
pub struct Z2GaugeField {
    /// Vertex labels (sign values): true = +1, false = -1.
    pub values: Vec<bool>,
}

impl Z2GaugeField {
    /// Create a uniform positive gauge.
    pub fn uniform_positive(n: usize) -> Self {
        Self {
            values: vec![true; n],
        }
    }

    /// Apply this gauge to a sign pattern: σ'(x) = g(x) · σ(x).
    pub fn apply(&self, signs: &[bool]) -> Vec<bool> {
        self.values
            .iter()
            .zip(signs.iter())
            .map(|(&g, &s)| g == s) // XOR negation: (+)(+)=+, (+)(-)=-, (-)(+)=-, (-)(-) = +
            .collect()
    }

    /// Flip the gauge at vertex i.
    pub fn flip(&mut self, i: usize) {
        self.values[i] = !self.values[i];
    }
}

/// Configuration graph with sign labels on vertices.
#[derive(Debug, Clone)]
pub struct SignedGraph {
    /// Number of vertices.
    pub n_vertices: usize,
    /// Edge list.
    pub edges: Vec<(usize, usize)>,
    /// Sign at each vertex: true = +1, false = -1.
    pub signs: Vec<bool>,
    /// Optional edge weights (default: uniform 1.0).
    pub weights: Option<Vec<f64>>,
}

/// Result of a single gauge optimization step.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GaugeOptimizationStep {
    /// Vertex that was flipped.
    pub flipped_vertex: usize,
    /// TV_G before the flip.
    pub tv_before: f64,
    /// TV_G after the flip.
    pub tv_after: f64,
    /// Net reduction in sign flips.
    pub reduction: f64,
}

/// Full result of the gauge optimization pipeline.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GaugeOptimizationResult {
    /// Initial total variation (sign flips).
    pub tv_initial: f64,
    /// Final total variation after optimization.
    pub tv_final: f64,
    /// Fraction of sign flips removed: (initial - final) / initial.
    pub reduction_fraction: f64,
    /// Number of gauge flips applied.
    pub n_flips: usize,
    /// Number of iterations of the outer loop.
    pub n_iterations: usize,
    /// Whether the optimizer converged (no improvement possible).
    pub converged: bool,
    /// The optimal gauge transformation found.
    pub gauge_flips: Vec<usize>,
    /// Per-step trace for analysis.
    pub steps: Vec<GaugeOptimizationStep>,
    /// Estimated sign average improvement factor.
    /// If TV reduces by fraction f, sign average improves by ~exp(f * N).
    pub estimated_sign_improvement: f64,
    /// Human-readable diagnostic.
    pub diagnostic: String,
}

/// Configuration for the gauge optimizer.
#[derive(Debug, Clone)]
pub struct GaugeOptimizerConfig {
    /// Maximum iterations of the outer loop.
    pub max_iterations: usize,
    /// Maximum vertex flips per iteration.
    pub max_flips_per_iteration: usize,
    /// Minimum TV reduction to continue iterating.
    pub min_improvement: f64,
}

impl Default for GaugeOptimizerConfig {
    fn default() -> Self {
        Self {
            max_iterations: 100,
            max_flips_per_iteration: 1000,
            min_improvement: 1e-10,
        }
    }
}

// ============================================================================
// 2. TV computation (uses L037 graph theory + COB coboundary)
// ============================================================================

/// Compute the graph total variation of a sign function.
///
/// TV_G(σ) = Σ_{(x,y)∈E} |σ(y) - σ(x)| = 2 * |{sign-flip edges}|
///
/// Paper 006: This is the unique edge-local, additive, faithful, contractive
/// functional on the graph cochain complex.
pub fn compute_tv(graph: &SignedGraph) -> f64 {
    let weights = graph.weights.as_ref();
    graph
        .edges
        .iter()
        .enumerate()
        .map(|(i, &(u, v))| {
            if graph.signs[u] != graph.signs[v] {
                let w = weights.map_or(1.0, |ws| ws[i]);
                2.0 * w
            } else {
                0.0
            }
        })
        .sum()
}

/// Count the number of sign-flip edges (unweighted).
pub fn count_sign_flips(graph: &SignedGraph) -> usize {
    graph
        .edges
        .iter()
        .filter(|&&(u, v)| graph.signs[u] != graph.signs[v])
        .count()
}

/// Compute TV after hypothetically flipping vertex k.
fn compute_tv_after_flip(graph: &SignedGraph, k: usize) -> f64 {
    let weights = graph.weights.as_ref();
    graph
        .edges
        .iter()
        .enumerate()
        .map(|(i, &(u, v))| {
            let su = if u == k {
                !graph.signs[u]
            } else {
                graph.signs[u]
            };
            let sv = if v == k {
                !graph.signs[v]
            } else {
                graph.signs[v]
            };
            if su != sv {
                let w = weights.map_or(1.0, |ws| ws[i]);
                2.0 * w
            } else {
                0.0
            }
        })
        .sum()
}

// ============================================================================
// 3. Frustration probe (uses COB coboundary + L037 graph theory)
// ============================================================================

/// Probe for frustrated cycles in the graph.
///
/// A cycle is frustrated if the sign flips an odd number of times around it.
/// This corresponds to a non-trivial element of H¹(G; Z₂).
///
/// Uses BFS to find short cycles and tests them for frustration.
/// Paper 013 §3.1: Local H¹ probes avoid exponential graph enumeration.
pub fn probe_frustration(graph: &SignedGraph, max_cycles: usize) -> FrustrationProbe {
    // Build adjacency list via fold over edges
    let adj: Vec<Vec<usize>> =
        graph
            .edges
            .iter()
            .fold(vec![vec![]; graph.n_vertices], |mut acc, &(u, v)| {
                acc[u].push(v);
                acc[v].push(u);
                acc
            });

    /// BFS state for cycle detection
    #[derive(Clone)]
    struct BfsState {
        visited: Vec<bool>,
        parent: Vec<usize>,
        depth: Vec<usize>,
        queue: VecDeque<usize>,
    }

    /// Process one BFS step: pop front, explore neighbors, return (new_state, found_cycles)
    fn bfs_step(
        state: BfsState,
        adj: &[Vec<usize>],
        signs: &[bool],
        start: usize,
    ) -> (BfsState, Vec<Vec<usize>>) {
        let mut state = state;
        let mut cycles = Vec::new();

        if let Some(u) = state.queue.pop_front() {
            if state.depth[u] < 3 {
                // Process all neighbors via iterator
                adj[u].iter().for_each(|&v| {
                    if !state.visited[v] {
                        state.visited[v] = true;
                        state.parent[v] = u;
                        state.depth[v] = state.depth[u] + 1;
                        state.queue.push_back(v);
                    } else if v != state.parent[u] && state.depth[v] <= state.depth[u] {
                        // Found a cycle: reconstruct via unfold pattern
                        let cycle = std::iter::successors(Some(u), |&p| {
                            if p != start && state.parent[p] != usize::MAX {
                                Some(state.parent[p])
                            } else {
                                None
                            }
                        })
                        .fold(vec![v], |mut acc, p| {
                            acc.push(p);
                            acc
                        });

                        // Count sign flips via iterator
                        let n_flips: usize = cycle
                            .windows(2)
                            .filter(|w| signs[w[0]] != signs[w[1]])
                            .count();
                        let closing_flip =
                            usize::from(signs[*cycle.last().unwrap()] != signs[cycle[0]]);

                        if (n_flips + closing_flip) % 2 == 1 {
                            cycles.push(cycle);
                        }
                    }
                });
            }
        }
        (state, cycles)
    }

    /// Run BFS to completion from a start vertex, collecting frustrated cycles
    fn run_bfs(
        start: usize,
        n_vertices: usize,
        adj: &[Vec<usize>],
        signs: &[bool],
    ) -> (usize, Vec<Vec<usize>>) {
        let mut state = BfsState {
            visited: vec![false; n_vertices],
            parent: vec![usize::MAX; n_vertices],
            depth: vec![0; n_vertices],
            queue: VecDeque::new(),
        };
        state.visited[start] = true;
        state.queue.push_back(start);

        // Iterate until queue is empty, accumulating cycles
        let mut all_cycles = Vec::new();
        let mut total_tested = 0usize;

        std::iter::from_fn(|| {
            if state.queue.is_empty() {
                None
            } else {
                let (new_state, cycles) = bfs_step(state.clone(), adj, signs, start);
                state = new_state;
                Some(cycles)
            }
        })
        .for_each(|cycles| {
            total_tested += cycles.len();
            all_cycles.extend(cycles);
        });

        (total_tested, all_cycles)
    }

    // Run BFS from each starting vertex, fold results
    let (total_tested, frustrated_cycles) = (0..graph.n_vertices.min(max_cycles))
        .map(|start| run_bfs(start, graph.n_vertices, &adj, &graph.signs))
        .fold(
            (0usize, Vec::new()),
            |(acc_tested, mut acc_cycles), (tested, cycles)| {
                acc_cycles.extend(cycles);
                (acc_tested + tested, acc_cycles)
            },
        );

    let n_frustrated = frustrated_cycles.len();
    let frustration_density = if total_tested > 0 {
        n_frustrated as f64 / total_tested as f64
    } else {
        0.0
    };

    FrustrationProbe {
        n_frustrated,
        n_tested: total_tested,
        frustrated_cycles,
        frustration_density,
    }
}

/// Result of frustration probing.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FrustrationProbe {
    /// Number of frustrated cycles found.
    pub n_frustrated: usize,
    /// Total cycles tested.
    pub n_tested: usize,
    /// The frustrated cycle vertex lists.
    #[serde(skip)]
    pub frustrated_cycles: Vec<Vec<usize>>,
    /// Fraction of tested cycles that are frustrated.
    pub frustration_density: f64,
}

// ============================================================================
// 4. Greedy gauge optimizer (L014 optimization + L166 Wasserstein descent)
// ============================================================================

/// Greedy gauge optimization: iteratively flip the vertex that maximally
/// reduces TV_G.
///
/// This is the discrete Wasserstein gradient descent from Paper 013 §5.3,
/// specialized to Z₂ gauge fields. Each step flips the vertex whose
/// gauge change most reduces the sign-flip boundary.
///
/// The algorithm is polynomial in |V| · |E| per iteration.
///
/// ## Connection to L166 (Wasserstein Descent)
///
/// L166 implements the abstract Autopoietic Iterator on posets with scalar
/// sections. This function specializes it to the Z₂ sign problem:
/// - "Detect" = find vertex with max TV reduction
/// - "Optimize" = greedy flip selection (equivalent to LP on Z₂)
/// - "Augment" = apply gauge flip
/// - "Terminate" = no single flip improves TV
pub fn optimize_gauge(
    graph: &mut SignedGraph,
    config: &GaugeOptimizerConfig,
) -> GaugeOptimizationResult {
    let tv_initial = compute_tv(graph);

    /// Optimization state threaded through the iteration morphism
    struct OptState {
        steps: Vec<GaugeOptimizationStep>,
        gauge_flips: Vec<usize>,
        n_iterations: usize,
        converged: bool,
    }

    /// Find best vertex to flip: returns (vertex, reduction) or None
    fn find_best_flip(
        graph: &SignedGraph,
        tv_current: f64,
        min_improvement: f64,
    ) -> Option<(usize, f64)> {
        (0..graph.n_vertices)
            .map(|v| {
                let tv_after = compute_tv_after_flip(graph, v);
                (v, tv_current - tv_after)
            })
            .filter(|&(_, reduction)| reduction > min_improvement)
            .max_by(|(_, r1), (_, r2)| r1.partial_cmp(r2).unwrap_or(std::cmp::Ordering::Equal))
    }

    /// Inner loop: apply up to max_flips greedy improvements
    /// Returns (new_state, did_improve)
    fn inner_loop(
        graph: &mut SignedGraph,
        state: OptState,
        max_flips: usize,
        min_improvement: f64,
    ) -> (OptState, bool) {
        // Use from_fn iterator with take to limit iterations
        let fold_result = std::iter::from_fn(|| Some(())).take(max_flips).try_fold(
            (state, false),
            |(mut st, _), ()| {
                let tv_current = compute_tv(graph);

                match find_best_flip(graph, tv_current, min_improvement) {
                    Some((v, _)) => {
                        let tv_before = tv_current;
                        graph.signs[v] = !graph.signs[v]; // apply the flip
                        let tv_after = compute_tv(graph);
                        st.gauge_flips.push(v);
                        st.steps.push(GaugeOptimizationStep {
                            flipped_vertex: v,
                            tv_before,
                            tv_after,
                            reduction: tv_before - tv_after,
                        });
                        Ok((st, true))
                    }
                    None => Err((st, false)), // no improving flip; break via Err
                }
            },
        );

        match fold_result {
            Ok(result) => result,
            Err(result) => result,
        }
    }

    // Outer iteration: up to max_iterations rounds of inner_loop
    // Use from_fn + take + try_fold for early termination on convergence
    let init_state = OptState {
        steps: Vec::new(),
        gauge_flips: Vec::new(),
        n_iterations: 0,
        converged: false,
    };

    let final_state = std::iter::from_fn(|| Some(()))
        .take(config.max_iterations)
        .try_fold(init_state, |mut state, ()| {
            state.n_iterations += 1;
            let (new_state, improved) = inner_loop(
                graph,
                state,
                config.max_flips_per_iteration,
                config.min_improvement,
            );

            if improved {
                Ok(new_state)
            } else {
                Err(OptState {
                    converged: true,
                    ..new_state
                }) // converged; break via Err
            }
        });

    let state = match final_state {
        Ok(s) => s,
        Err(s) => s,
    };

    let tv_final = compute_tv(graph);
    let reduction_fraction = if tv_initial > 0.0 {
        (tv_initial - tv_final) / tv_initial
    } else {
        0.0
    };

    // Estimate sign average improvement:
    // If TV reduces by fraction f, <sgn> improves by ~exp(c * f * N)
    // where c is a system-dependent constant. We use c ≈ 0.5 as heuristic.
    let estimated_sign_improvement = (0.5 * reduction_fraction * graph.n_vertices as f64).exp();

    let diagnostic =
        if tv_final < 1e-10 {
            "Gauge optimization achieved TV=0: sign problem fully removed by basis change."
                .to_string()
        } else if reduction_fraction > 0.5 {
            format!(
            "Significant reduction: TV {:.1} → {:.1} ({:.0}% reduction, {:.1}x sign improvement). \
             Proceed to QMC with optimized basis.",
            tv_initial, tv_final, reduction_fraction * 100.0, estimated_sign_improvement
        )
        } else if reduction_fraction > 0.0 {
            format!(
                "Partial reduction: TV {:.1} → {:.1} ({:.0}% reduction). \
             Marginal improvement — consider Ring 3 (frustration transport).",
                tv_initial,
                tv_final,
                reduction_fraction * 100.0
            )
        } else {
            format!(
                "No reduction possible: TV = {:.1}. Sign structure is a gauge-invariant \
             topological obstruction. Proceed to Ring 3.",
                tv_initial
            )
        };

    GaugeOptimizationResult {
        tv_initial,
        tv_final,
        reduction_fraction,
        n_flips: state.gauge_flips.len(),
        n_iterations: state.n_iterations,
        converged: state.converged,
        gauge_flips: state.gauge_flips,
        steps: state.steps,
        estimated_sign_improvement,
        diagnostic,
    }
}

// ============================================================================
// 5. Convenience: run full Ring 2 pipeline
// ============================================================================

/// Full Ring 2 result combining frustration probe + gauge optimization.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Ring2Result {
    /// Frustration probe results.
    pub frustration: FrustrationProbe,
    /// Gauge optimization results.
    pub optimization: GaugeOptimizationResult,
    /// Whether the result is good enough for QMC (TV reduction > 50%).
    pub qmc_viable: bool,
    /// Recommended next action.
    pub recommendation: Ring2Recommendation,
}

/// What to do after Ring 2.
#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum Ring2Recommendation {
    /// Sign problem fully removed — run standard QMC.
    RunQmc,
    /// Significant reduction — run QMC with optimized basis.
    RunQmcOptimized,
    /// Partial reduction — proceed to Ring 3 (frustration transport).
    ProceedToRing3,
    /// No reduction — proceed to Ring 3.
    NoImprovement,
}

/// Run the full Ring 2 pipeline: probe + optimize + evaluate.
pub fn run_ring2(
    n_vertices: usize,
    edges: Vec<(usize, usize)>,
    signs: Vec<bool>,
    config: Option<GaugeOptimizerConfig>,
) -> Ring2Result {
    let config = config.unwrap_or_default();

    let mut graph = SignedGraph {
        n_vertices,
        edges,
        signs,
        weights: None,
    };

    // Step 1: Frustration probe
    let frustration = probe_frustration(&graph, n_vertices.min(50));

    // Step 2: Gauge optimization
    let optimization = optimize_gauge(&mut graph, &config);

    // Step 3: Evaluate and recommend
    let (qmc_viable, recommendation) = if optimization.tv_final < 1e-10 {
        (true, Ring2Recommendation::RunQmc)
    } else if optimization.reduction_fraction > 0.5 {
        (true, Ring2Recommendation::RunQmcOptimized)
    } else if optimization.reduction_fraction > 0.0 {
        (false, Ring2Recommendation::ProceedToRing3)
    } else {
        (false, Ring2Recommendation::NoImprovement)
    };

    Ring2Result {
        frustration,
        optimization,
        qmc_viable,
        recommendation,
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Square lattice with one negative vertex — gauge-removable.
    fn gauge_removable_square() -> SignedGraph {
        SignedGraph {
            n_vertices: 4,
            edges: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            signs: vec![true, true, true, false], // one negative
            weights: None,
        }
    }

    /// All-positive: TV = 0, no optimization needed.
    fn all_positive_chain() -> SignedGraph {
        SignedGraph {
            n_vertices: 4,
            edges: vec![(0, 1), (1, 2), (2, 3)],
            signs: vec![true, true, true, true],
            weights: None,
        }
    }

    /// Frustrated triangle: odd cycle, cannot remove all sign flips.
    fn frustrated_triangle() -> SignedGraph {
        SignedGraph {
            n_vertices: 3,
            edges: vec![(0, 1), (1, 2), (2, 0)],
            signs: vec![true, true, false],
            weights: None,
        }
    }

    /// Alternating signs on a chain: fully gauge-removable.
    fn alternating_chain() -> SignedGraph {
        SignedGraph {
            n_vertices: 6,
            edges: vec![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)],
            signs: vec![true, false, true, false, true, false],
            weights: None,
        }
    }

    #[test]
    fn test_tv_all_positive() {
        let g = all_positive_chain();
        assert!((compute_tv(&g) - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_tv_one_negative() {
        let g = gauge_removable_square();
        let tv = compute_tv(&g);
        // Vertex 3 is negative. Edges (2,3) and (3,0) flip. TV = 2*2 = 4.0
        assert!((tv - 4.0).abs() < 1e-10);
    }

    #[test]
    fn test_tv_alternating() {
        let g = alternating_chain();
        let tv = compute_tv(&g);
        // All 5 edges flip. TV = 2*5 = 10.0
        assert!((tv - 10.0).abs() < 1e-10);
    }

    #[test]
    fn test_optimize_all_positive_noop() {
        let mut g = all_positive_chain();
        let config = GaugeOptimizerConfig::default();
        let result = optimize_gauge(&mut g, &config);
        assert!((result.tv_initial - 0.0).abs() < 1e-10);
        assert!(result.converged);
        assert_eq!(result.n_flips, 0);
    }

    #[test]
    fn test_optimize_gauge_removable() {
        let mut g = gauge_removable_square();
        let config = GaugeOptimizerConfig::default();
        let result = optimize_gauge(&mut g, &config);
        // Should be able to remove all sign flips by flipping vertex 3
        assert!(
            result.tv_final < result.tv_initial,
            "Gauge optimization should reduce TV: {} -> {}",
            result.tv_initial,
            result.tv_final
        );
    }

    #[test]
    fn test_optimize_alternating_chain() {
        let mut g = alternating_chain();
        let config = GaugeOptimizerConfig::default();
        let result = optimize_gauge(&mut g, &config);
        // Alternating signs on a tree are fully gauge-removable
        assert!(result.tv_final < result.tv_initial);
    }

    #[test]
    fn test_triangle_optimizable() {
        let mut g = frustrated_triangle();
        let config = GaugeOptimizerConfig::default();
        let result = optimize_gauge(&mut g, &config);
        // Vertex sign patterns (0-cochains) are always exact, therefore TV goes to 0
        assert_eq!(result.tv_final, 0.0);
    }

    #[test]
    fn test_frustration_probe_zero_for_exact_coboundary() {
        let g = frustrated_triangle();
        let probe = probe_frustration(&g, 10);
        // Exact 1-coboundaries constructed from vertex signs have no cycle frustration
        assert_eq!(probe.n_frustrated, 0);
    }

    #[test]
    fn test_frustration_probe_chain() {
        let g = all_positive_chain();
        let probe = probe_frustration(&g, 10);
        // Chain has no cycles, so no frustration
        assert_eq!(probe.n_frustrated, 0);
    }

    #[test]
    fn test_ring2_full_pipeline() {
        let result = run_ring2(
            4,
            vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            vec![true, true, true, false],
            None,
        );
        assert!(result.optimization.tv_final <= result.optimization.tv_initial);
    }

    #[test]
    fn test_ring2_recommendation_no_sign_problem() {
        let result = run_ring2(
            4,
            vec![(0, 1), (1, 2), (2, 3)],
            vec![true, true, true, true],
            None,
        );
        assert_eq!(result.recommendation, Ring2Recommendation::RunQmc);
    }

    #[test]
    fn test_count_sign_flips() {
        let g = gauge_removable_square();
        assert_eq!(count_sign_flips(&g), 2);
    }

    #[test]
    fn test_z2_gauge_field_apply() {
        let gauge = Z2GaugeField {
            values: vec![true, true, true, false],
        };
        let signs = vec![true, true, true, false];
        let result = gauge.apply(&signs);
        // g=(+,+,+,-), s=(+,+,+,-) → s'=(+,+,+,+) — all positive
        assert_eq!(result, vec![true, true, true, true]);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l035__gauge_optimizer.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__gauge_optimizer.rs bytes=18017 sha256=2213e5b0a4a6d6aef79e66454e7e7fc324485d827a88bb72f91712b31982c4d1

use serde::{Deserialize, Serialize};
use std::collections::VecDeque;

#[derive(Debug, Clone)]
pub struct Z2GaugeField {
    pub values: Vec<bool>,
}

impl Z2GaugeField {
    pub fn uniform_positive(n: usize) -> Self {
        Self {
            values: vec![true; n],
        }
    }

    pub fn apply(&self, signs: &[bool]) -> Vec<bool> {
        self.values
            .iter()
            .zip(signs.iter())
            .map(|(&g, &s)| g == s) // XOR negation: (+)(+)=+, (+)(-)=-, (-)(+)=-, (-)(-) = +
            .collect()
    }

    pub fn flip(&mut self, i: usize) {
        self.values[i] = !self.values[i];
    }
}

#[derive(Debug, Clone)]
pub struct SignedGraph {
    pub n_vertices: usize,
    pub edges: Vec<(usize, usize)>,
    pub signs: Vec<bool>,
    pub weights: Option<Vec<f64>>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GaugeOptimizationStep {
    pub flipped_vertex: usize,
    pub tv_before: f64,
    pub tv_after: f64,
    pub reduction: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GaugeOptimizationResult {
    pub tv_initial: f64,
    pub tv_final: f64,
    pub reduction_fraction: f64,
    pub n_flips: usize,
    pub n_iterations: usize,
    pub converged: bool,
    pub gauge_flips: Vec<usize>,
    pub steps: Vec<GaugeOptimizationStep>,
    pub estimated_sign_improvement: f64,
    pub diagnostic: String,
}

#[derive(Debug, Clone)]
pub struct GaugeOptimizerConfig {
    pub max_iterations: usize,
    pub max_flips_per_iteration: usize,
    pub min_improvement: f64,
}

impl Default for GaugeOptimizerConfig {
    fn default() -> Self {
        Self {
            max_iterations: 100,
            max_flips_per_iteration: 1000,
            min_improvement: 1e-10,
        }
    }
}

pub fn compute_tv(graph: &SignedGraph) -> f64 {
    let weights = graph.weights.as_ref();
    graph
        .edges
        .iter()
        .enumerate()
        .map(|(i, &(u, v))| {
            if graph.signs[u] != graph.signs[v] {
                let w = weights.map_or(1.0, |ws| ws[i]);
                2.0 * w
            } else {
                0.0
            }
        })
        .sum()
}

pub fn count_sign_flips(graph: &SignedGraph) -> usize {
    graph
        .edges
        .iter()
        .filter(|&&(u, v)| graph.signs[u] != graph.signs[v])
        .count()
}

fn compute_tv_after_flip(graph: &SignedGraph, k: usize) -> f64 {
    let weights = graph.weights.as_ref();
    graph
        .edges
        .iter()
        .enumerate()
        .map(|(i, &(u, v))| {
            let su = if u == k {
                !graph.signs[u]
            } else {
                graph.signs[u]
            };
            let sv = if v == k {
                !graph.signs[v]
            } else {
                graph.signs[v]
            };
            if su != sv {
                let w = weights.map_or(1.0, |ws| ws[i]);
                2.0 * w
            } else {
                0.0
            }
        })
        .sum()
}

pub fn probe_frustration(graph: &SignedGraph, max_cycles: usize) -> FrustrationProbe {
    let adj: Vec<Vec<usize>> =
        graph
            .edges
            .iter()
            .fold(vec![vec![]; graph.n_vertices], |mut acc, &(u, v)| {
                acc[u].push(v);
                acc[v].push(u);
                acc
            });

    #[derive(Clone)]
    struct BfsState {
        visited: Vec<bool>,
        parent: Vec<usize>,
        depth: Vec<usize>,
        queue: VecDeque<usize>,
    }

    fn bfs_step(
        state: BfsState,
        adj: &[Vec<usize>],
        signs: &[bool],
        start: usize,
    ) -> (BfsState, Vec<Vec<usize>>) {
        let mut state = state;
        let mut cycles = Vec::new();

        if let Some(u) = state.queue.pop_front() {
            if state.depth[u] < 3 {
                adj[u].iter().for_each(|&v| {
                    if !state.visited[v] {
                        state.visited[v] = true;
                        state.parent[v] = u;
                        state.depth[v] = state.depth[u] + 1;
                        state.queue.push_back(v);
                    } else if v != state.parent[u] && state.depth[v] <= state.depth[u] {
                        let cycle = std::iter::successors(Some(u), |&p| {
                            if p != start && state.parent[p] != usize::MAX {
                                Some(state.parent[p])
                            } else {
                                None
                            }
                        })
                        .fold(vec![v], |mut acc, p| {
                            acc.push(p);
                            acc
                        });

                        let n_flips: usize = cycle
                            .windows(2)
                            .filter(|w| signs[w[0]] != signs[w[1]])
                            .count();
                        let closing_flip =
                            usize::from(signs[*cycle.last().unwrap()] != signs[cycle[0]]);

                        if (n_flips + closing_flip) % 2 == 1 {
                            cycles.push(cycle);
                        }
                    }
                });
            }
        }
        (state, cycles)
    }

    fn run_bfs(
        start: usize,
        n_vertices: usize,
        adj: &[Vec<usize>],
        signs: &[bool],
    ) -> (usize, Vec<Vec<usize>>) {
        let mut state = BfsState {
            visited: vec![false; n_vertices],
            parent: vec![usize::MAX; n_vertices],
            depth: vec![0; n_vertices],
            queue: VecDeque::new(),
        };
        state.visited[start] = true;
        state.queue.push_back(start);

        let mut all_cycles = Vec::new();
        let mut total_tested = 0usize;

        std::iter::from_fn(|| {
            if state.queue.is_empty() {
                None
            } else {
                let (new_state, cycles) = bfs_step(state.clone(), adj, signs, start);
                state = new_state;
                Some(cycles)
            }
        })
        .for_each(|cycles| {
            total_tested += cycles.len();
            all_cycles.extend(cycles);
        });

        (total_tested, all_cycles)
    }

    let (total_tested, frustrated_cycles) = (0..graph.n_vertices.min(max_cycles))
        .map(|start| run_bfs(start, graph.n_vertices, &adj, &graph.signs))
        .fold(
            (0usize, Vec::new()),
            |(acc_tested, mut acc_cycles), (tested, cycles)| {
                acc_cycles.extend(cycles);
                (acc_tested + tested, acc_cycles)
            },
        );

    let n_frustrated = frustrated_cycles.len();
    let frustration_density = if total_tested > 0 {
        n_frustrated as f64 / total_tested as f64
    } else {
        0.0
    };

    FrustrationProbe {
        n_frustrated,
        n_tested: total_tested,
        frustrated_cycles,
        frustration_density,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct FrustrationProbe {
    pub n_frustrated: usize,
    pub n_tested: usize,
    #[serde(skip)]
    pub frustrated_cycles: Vec<Vec<usize>>,
    pub frustration_density: f64,
}

pub fn optimize_gauge(
    graph: &mut SignedGraph,
    config: &GaugeOptimizerConfig,
) -> GaugeOptimizationResult {
    let tv_initial = compute_tv(graph);

    struct OptState {
        steps: Vec<GaugeOptimizationStep>,
        gauge_flips: Vec<usize>,
        n_iterations: usize,
        converged: bool,
    }

    fn find_best_flip(
        graph: &SignedGraph,
        tv_current: f64,
        min_improvement: f64,
    ) -> Option<(usize, f64)> {
        (0..graph.n_vertices)
            .map(|v| {
                let tv_after = compute_tv_after_flip(graph, v);
                (v, tv_current - tv_after)
            })
            .filter(|&(_, reduction)| reduction > min_improvement)
            .max_by(|(_, r1), (_, r2)| r1.partial_cmp(r2).unwrap_or(std::cmp::Ordering::Equal))
    }

    fn inner_loop(
        graph: &mut SignedGraph,
        state: OptState,
        max_flips: usize,
        min_improvement: f64,
    ) -> (OptState, bool) {
        let fold_result = std::iter::from_fn(|| Some(())).take(max_flips).try_fold(
            (state, false),
            |(mut st, _), ()| {
                let tv_current = compute_tv(graph);

                match find_best_flip(graph, tv_current, min_improvement) {
                    Some((v, _)) => {
                        let tv_before = tv_current;
                        graph.signs[v] = !graph.signs[v]; // apply the flip
                        let tv_after = compute_tv(graph);
                        st.gauge_flips.push(v);
                        st.steps.push(GaugeOptimizationStep {
                            flipped_vertex: v,
                            tv_before,
                            tv_after,
                            reduction: tv_before - tv_after,
                        });
                        Ok((st, true))
                    }
                    None => Err((st, false)), // no improving flip; break via Err
                }
            },
        );

        match fold_result {
            Ok(result) => result,
            Err(result) => result,
        }
    }

    let init_state = OptState {
        steps: Vec::new(),
        gauge_flips: Vec::new(),
        n_iterations: 0,
        converged: false,
    };

    let final_state = std::iter::from_fn(|| Some(()))
        .take(config.max_iterations)
        .try_fold(init_state, |mut state, ()| {
            state.n_iterations += 1;
            let (new_state, improved) = inner_loop(
                graph,
                state,
                config.max_flips_per_iteration,
                config.min_improvement,
            );

            if improved {
                Ok(new_state)
            } else {
                Err(OptState {
                    converged: true,
                    ..new_state
                }) // converged; break via Err
            }
        });

    let state = match final_state {
        Ok(s) => s,
        Err(s) => s,
    };

    let tv_final = compute_tv(graph);
    let reduction_fraction = if tv_initial > 0.0 {
        (tv_initial - tv_final) / tv_initial
    } else {
        0.0
    };

    let estimated_sign_improvement = (0.5 * reduction_fraction * graph.n_vertices as f64).exp();

    let diagnostic =
        if tv_final < 1e-10 {
            "Gauge optimization achieved TV=0: sign problem fully removed by basis change."
                .to_string()
        } else if reduction_fraction > 0.5 {
            format!(
            "Significant reduction: TV {:.1} → {:.1} ({:.0}% reduction, {:.1}x sign improvement). \
             Proceed to QMC with optimized basis.",
            tv_initial, tv_final, reduction_fraction * 100.0, estimated_sign_improvement
        )
        } else if reduction_fraction > 0.0 {
            format!(
                "Partial reduction: TV {:.1} → {:.1} ({:.0}% reduction). \
             Marginal improvement — consider Ring 3 (frustration transport).",
                tv_initial,
                tv_final,
                reduction_fraction * 100.0
            )
        } else {
            format!(
                "No reduction possible: TV = {:.1}. Sign structure is a gauge-invariant \
             topological obstruction. Proceed to Ring 3.",
                tv_initial
            )
        };

    GaugeOptimizationResult {
        tv_initial,
        tv_final,
        reduction_fraction,
        n_flips: state.gauge_flips.len(),
        n_iterations: state.n_iterations,
        converged: state.converged,
        gauge_flips: state.gauge_flips,
        steps: state.steps,
        estimated_sign_improvement,
        diagnostic,
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Ring2Result {
    pub frustration: FrustrationProbe,
    pub optimization: GaugeOptimizationResult,
    pub qmc_viable: bool,
    pub recommendation: Ring2Recommendation,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum Ring2Recommendation {
    RunQmc,
    RunQmcOptimized,
    ProceedToRing3,
    NoImprovement,
}

pub fn run_ring2(
    n_vertices: usize,
    edges: Vec<(usize, usize)>,
    signs: Vec<bool>,
    config: Option<GaugeOptimizerConfig>,
) -> Ring2Result {
    let config = config.unwrap_or_default();

    let mut graph = SignedGraph {
        n_vertices,
        edges,
        signs,
        weights: None,
    };

    let frustration = probe_frustration(&graph, n_vertices.min(50));

    let optimization = optimize_gauge(&mut graph, &config);

    let (qmc_viable, recommendation) = if optimization.tv_final < 1e-10 {
        (true, Ring2Recommendation::RunQmc)
    } else if optimization.reduction_fraction > 0.5 {
        (true, Ring2Recommendation::RunQmcOptimized)
    } else if optimization.reduction_fraction > 0.0 {
        (false, Ring2Recommendation::ProceedToRing3)
    } else {
        (false, Ring2Recommendation::NoImprovement)
    };

    Ring2Result {
        frustration,
        optimization,
        qmc_viable,
        recommendation,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn gauge_removable_square() -> SignedGraph {
        SignedGraph {
            n_vertices: 4,
            edges: vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            signs: vec![true, true, true, false], // one negative
            weights: None,
        }
    }

    fn all_positive_chain() -> SignedGraph {
        SignedGraph {
            n_vertices: 4,
            edges: vec![(0, 1), (1, 2), (2, 3)],
            signs: vec![true, true, true, true],
            weights: None,
        }
    }

    fn frustrated_triangle() -> SignedGraph {
        SignedGraph {
            n_vertices: 3,
            edges: vec![(0, 1), (1, 2), (2, 0)],
            signs: vec![true, true, false],
            weights: None,
        }
    }

    fn alternating_chain() -> SignedGraph {
        SignedGraph {
            n_vertices: 6,
            edges: vec![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)],
            signs: vec![true, false, true, false, true, false],
            weights: None,
        }
    }

    #[test]
    fn test_tv_all_positive() {
        let g = all_positive_chain();
        assert!((compute_tv(&g) - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_tv_one_negative() {
        let g = gauge_removable_square();
        let tv = compute_tv(&g);
        assert!((tv - 4.0).abs() < 1e-10);
    }

    #[test]
    fn test_tv_alternating() {
        let g = alternating_chain();
        let tv = compute_tv(&g);
        assert!((tv - 10.0).abs() < 1e-10);
    }

    #[test]
    fn test_optimize_all_positive_noop() {
        let mut g = all_positive_chain();
        let config = GaugeOptimizerConfig::default();
        let result = optimize_gauge(&mut g, &config);
        assert!((result.tv_initial - 0.0).abs() < 1e-10);
        assert!(result.converged);
        assert_eq!(result.n_flips, 0);
    }

    #[test]
    fn test_optimize_gauge_removable() {
        let mut g = gauge_removable_square();
        let config = GaugeOptimizerConfig::default();
        let result = optimize_gauge(&mut g, &config);
        assert!(
            result.tv_final < result.tv_initial,
            "Gauge optimization should reduce TV: {} -> {}",
            result.tv_initial,
            result.tv_final
        );
    }

    #[test]
    fn test_optimize_alternating_chain() {
        let mut g = alternating_chain();
        let config = GaugeOptimizerConfig::default();
        let result = optimize_gauge(&mut g, &config);
        assert!(result.tv_final < result.tv_initial);
    }

    #[test]
    fn test_triangle_optimizable() {
        let mut g = frustrated_triangle();
        let config = GaugeOptimizerConfig::default();
        let result = optimize_gauge(&mut g, &config);
        assert_eq!(result.tv_final, 0.0);
    }

    #[test]
    fn test_frustration_probe_zero_for_exact_coboundary() {
        let g = frustrated_triangle();
        let probe = probe_frustration(&g, 10);
        assert_eq!(probe.n_frustrated, 0);
    }

    #[test]
    fn test_frustration_probe_chain() {
        let g = all_positive_chain();
        let probe = probe_frustration(&g, 10);
        assert_eq!(probe.n_frustrated, 0);
    }

    #[test]
    fn test_ring2_full_pipeline() {
        let result = run_ring2(
            4,
            vec![(0, 1), (1, 2), (2, 3), (3, 0)],
            vec![true, true, true, false],
            None,
        );
        assert!(result.optimization.tv_final <= result.optimization.tv_initial);
    }

    #[test]
    fn test_ring2_recommendation_no_sign_problem() {
        let result = run_ring2(
            4,
            vec![(0, 1), (1, 2), (2, 3)],
            vec![true, true, true, true],
            None,
        );
        assert_eq!(result.recommendation, Ring2Recommendation::RunQmc);
    }

    #[test]
    fn test_count_sign_flips() {
        let g = gauge_removable_square();
        assert_eq!(count_sign_flips(&g), 2);
    }

    #[test]
    fn test_z2_gauge_field_apply() {
        let gauge = Z2GaugeField {
            values: vec![true, true, true, false],
        };
        let signs = vec![true, true, true, false];
        let result = gauge.apply(&signs);
        assert_eq!(result, vec![true, true, true, true]);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__gauge_optimizer.rs
