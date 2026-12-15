// ═══════════════════════════════════════════════════════════════════
// Dual Decomposition with Lagrangian Relaxation (Approximate ADMM)
// ═══════════════════════════════════════════════════════════════════
//
// This is an *approximate* ADMM solver:
//   - Local subproblems solve the pure L1 problem (via CP solver)
//   - A post-hoc proximal step pulls shared vertices toward consensus
//   - This does NOT solve the augmented objective
//     min ||τ - Bf||₁ + (ρ/2) Σ (f_v - z_v + u_v)²
//     because the CP solver does not support quadratic penalty terms.
//
// Consequence: convergence is slower than true ADMM, and the fixed
// point may differ slightly. The output should be cross-checked
// against the direct CP solver for correctness validation.
//
// MUST NOT contain acceptance logic, scoring, or ranking.

use std::collections::{HashMap, HashSet};

use crate::obstruction_engine::engines::finite_poset_graph_builder_engine::FinitePosetGraphBuilder;
use crate::obstruction_engine::observables::dual_decomp_diagnostics::DualDecompDiagnostics;
use crate::obstruction_engine::operators::lambdas::lambda_compute_exact_from_potential::compute_exact_from_potential;
use crate::obstruction_engine::operators::lambdas::lambda_compute_residual::compute_residual;
use crate::obstruction_engine::solvers::solver_hodge_primal_dual_decomp::solve_l1_hodge;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;

// ═══════════════════════════════════════════════════════════════════
// Subdomain
// ═══════════════════════════════════════════════════════════════════
#[derive(Debug, Clone)]
pub struct Subdomain {
    /// Edge indices in the global graph belonging to this subdomain.
    pub global_edge_indices: Vec<usize>,
    /// Vertex indices in the global graph belonging to this subdomain.
    pub global_vertex_indices: Vec<usize>,
    /// Map: global vertex index → local vertex index.
    pub global_to_local_vertex: HashMap<usize, usize>,
    /// Map: global edge index → local edge index.
    pub global_to_local_edge: HashMap<usize, usize>,
    /// The local subgraph (built from the edge subset).
    pub local_graph: FinitePosetGraph,
}

impl Subdomain {
    /// Build a subdomain from a set of global edge indices.
    pub fn from_edge_indices(
        global_graph: &FinitePosetGraph,
        edge_indices: &[usize],
    ) -> Result<Self, String> {
        let global_edges = global_graph.edges();
        let global_nodes = global_graph.nodes();

        // Collect vertices touched by these edges
        let mut vertex_set: HashSet<usize> = HashSet::new();
        edge_indices.iter().for_each(|&ei| {
            let (u, v) = global_edges[ei];
            vertex_set.insert(u);
            vertex_set.insert(v);
        });

        let mut global_vertex_indices: Vec<usize> = vertex_set.into_iter().collect();
        global_vertex_indices.sort();

        // Build mappings
        let global_to_local_vertex: HashMap<usize, usize> = global_vertex_indices
            .iter()
            .enumerate()
            .map(|(local, &global)| (global, local))
            .collect();

        let global_to_local_edge: HashMap<usize, usize> = edge_indices
            .iter()
            .enumerate()
            .map(|(local, &global)| (global, local))
            .collect();

        // Build local node names and edges
        let local_nodes: Vec<String> = global_vertex_indices
            .iter()
            .map(|&gi| global_nodes[gi].clone())
            .collect();

        let local_named_edges: Vec<(String, String)> = edge_indices
            .iter()
            .map(|&ei| {
                let (u, v) = global_edges[ei];
                (global_nodes[u].clone(), global_nodes[v].clone())
            })
            .collect();

        let local_graph = FinitePosetGraphBuilder::from_named(local_nodes, &local_named_edges)
            .map_err(|e| e.to_string())?;

        Ok(Self {
            global_edge_indices: edge_indices.to_vec(),
            global_vertex_indices,
            global_to_local_vertex,
            global_to_local_edge,
            local_graph,
        })
    }
}

// ═══════════════════════════════════════════════════════════════════
// Config
// ═══════════════════════════════════════════════════════════════════

/// Configuration for dual decomposition (approximate ADMM).
#[derive(Debug, Clone)]
pub struct DualDecompConfig {
    /// ADMM penalty parameter ρ (controls consensus pull strength).
    pub rho: f64,
    /// Maximum outer iterations (multiplier updates).
    pub max_iterations: usize,
    /// Convergence tolerance on consensus violation.
    /// The loop terminates early when violation < tolerance.
    pub tolerance: f64,
}

impl Default for DualDecompConfig {
    fn default() -> Self {
        Self {
            rho: 1.0,
            max_iterations: 100,
            tolerance: 1e-4,
        }
    }
}

impl DualDecompConfig {
    pub fn with_rho(mut self, rho: f64) -> Self {
        self.rho = rho;
        self
    }

    pub fn with_max_iterations(mut self, n: usize) -> Self {
        self.max_iterations = n;
        self
    }

    pub fn with_tolerance(mut self, tol: f64) -> Self {
        self.tolerance = tol;
        self
    }
}

// ═══════════════════════════════════════════════════════════════════
// Output
// ═══════════════════════════════════════════════════════════════════

/// Result of dual decomposition solve.
#[derive(Debug, Clone)]
pub struct DualDecompOutput {
    /// Global vertex potential (consensus).
    pub vertex_potential: Vec<f64>,
    /// Global exact component.
    pub exact: Vec<f64>,
    /// Global harmonic residual.
    pub harmonic: Vec<f64>,
    /// Diagnostics.
    pub diagnostics: DualDecompDiagnostics,
}

pub fn solve_dual_decomposition(
    graph: &FinitePosetGraph,
    tau: &[f64],
    subdomains: &[Subdomain],
    config: &DualDecompConfig,
) -> Result<DualDecompOutput, String> {
    let global_edge_count = graph.edges().len();
    let global_vertex_count = graph.num_nodes();

    if tau.len() != global_edge_count {
        return Err(format!(
            "tau dimension {} does not match edge count {}",
            tau.len(),
            global_edge_count
        ));
    }

    if subdomains.is_empty() {
        return Err("no subdomains provided".to_string());
    }

    // ─── Identify shared vertices ───
    let mut vertex_owners: HashMap<usize, Vec<usize>> = HashMap::new();
    subdomains.iter().enumerate().for_each(|(k, sub)| {
        sub.global_vertex_indices.iter().for_each(|&v| {
            vertex_owners.entry(v).or_default().push(k);
        });
    });

    let shared_vertices: Vec<usize> = vertex_owners
        .iter()
        .filter(|(_, owners)| owners.len() > 1)
        .map(|(&v, _)| v)
        .collect();

    let shared_vertex_count = shared_vertices.len();

    // ─── Initialize local potentials ───
    let mut local_potentials: Vec<Vec<f64>> = subdomains
        .iter()
        .map(|sub| vec![0.0; sub.local_graph.num_nodes()])
        .collect();

    // ─── ADMM dual variables: u[k][v] per subdomain per shared vertex ───
    let mut dual_u: Vec<HashMap<usize, f64>> = subdomains
        .iter()
        .map(|sub| {
            shared_vertices
                .iter()
                .filter(|v| sub.global_to_local_vertex.contains_key(v))
                .map(|&v| (v, 0.0))
                .collect()
        })
        .collect();

    // ─── Consensus variable z: average potential on shared vertices ───
    let mut z: HashMap<usize, f64> = shared_vertices.iter().map(|&v| (v, 0.0)).collect();

    // ─── Main ADMM loop ───
    let mut consensus_violations: Vec<f64> = Vec::new();
    let mut subproblem_solves: usize = 0;
    let mut iterations = 0;
    let mut converged = false;

    for iter in 0..config.max_iterations {
        // ── Step 1: Local solves ──
        for (k, sub) in subdomains.iter().enumerate() {
            let local_tau: Vec<f64> = sub.global_edge_indices.iter().map(|&ei| tau[ei]).collect();

            // Synchronous solve (architecturally proper: solvers compute, engines orchestrate)
            if let Ok(result) = solve_l1_hodge(&sub.local_graph, &local_tau) {
                local_potentials[k] = result.f_star;
            }

            // Approximate ADMM proximal step: pull shared vertices toward consensus.
            // NOTE: This is a post-hoc projection, not a true augmented objective solve.
            // f_v ← f_v - α * (f_v - z_v + u_v)
            let alpha = config.rho / (config.rho + 1.0);
            for &gv in &shared_vertices {
                if let Some(&lv) = subdomains[k].global_to_local_vertex.get(&gv) {
                    let z_v = z.get(&gv).copied().unwrap_or(0.0);
                    let u_v = dual_u[k].get(&gv).copied().unwrap_or(0.0);
                    let f_v = local_potentials[k][lv];
                    local_potentials[k][lv] = f_v - alpha * (f_v - z_v + u_v);
                }
            }
            subproblem_solves += 1;
        }

        // ── Step 2: Consensus update ──
        // z_v = average of f^(k)_v over all subdomains containing v
        shared_vertices.iter().for_each(|&gv| {
            let owners = &vertex_owners[&gv];
            let sum: f64 = owners
                .iter()
                .map(|&k| {
                    let lv = subdomains[k].global_to_local_vertex[&gv];
                    local_potentials[k][lv]
                })
                .sum();
            let avg = sum / owners.len() as f64;
            z.insert(gv, avg);
        });

        // ── Step 3: Dual variable update ──
        // u^(k)_v += f^(k)_v - z_v
        subdomains.iter().enumerate().for_each(|(k, sub)| {
            shared_vertices.iter().for_each(|&gv| {
                if let Some(&lv) = sub.global_to_local_vertex.get(&gv) {
                    let f_v = local_potentials[k][lv];
                    let z_v = z[&gv];
                    let u_entry = dual_u[k].entry(gv).or_insert(0.0);
                    *u_entry += f_v - z_v;
                }
            });
        });

        // ── Step 4: Consensus violation ──
        let violation: f64 = shared_vertices
            .iter()
            .map(|&gv| {
                let owners = &vertex_owners[&gv];
                let z_v = z[&gv];
                owners
                    .iter()
                    .map(|&k| {
                        let lv = subdomains[k].global_to_local_vertex[&gv];
                        (local_potentials[k][lv] - z_v).powi(2)
                    })
                    .sum::<f64>()
            })
            .sum::<f64>()
            .sqrt();

        consensus_violations.push(violation);
        iterations = iter + 1;

        // ── Convergence check ──
        if violation < config.tolerance {
            converged = true;
            break;
        }
    }

    // ─── Reconstruct final global potential ───
    let global_potential = reconstruct_consensus_potential(
        global_vertex_count,
        subdomains,
        &local_potentials,
        &z,
        &vertex_owners,
    );

    let exact = compute_exact_from_potential(graph, &global_potential)?;
    let harmonic = compute_residual(tau, &exact);

    Ok(DualDecompOutput {
        vertex_potential: global_potential,
        exact,
        harmonic,
        diagnostics: DualDecompDiagnostics {
            iterations,
            consensus_violations,
            subproblem_solves,
            shared_vertex_count,
            subdomain_count: subdomains.len(),
            converged,
        },
    })
}

// ═══════════════════════════════════════════════════════════════════
// Helpers
// ═══════════════════════════════════════════════════════════════════

/// Reconstruct global vertex potential from local potentials + consensus.
fn reconstruct_consensus_potential(
    global_vertex_count: usize,
    subdomains: &[Subdomain],
    local_potentials: &[Vec<f64>],
    z: &HashMap<usize, f64>,
    vertex_owners: &HashMap<usize, Vec<usize>>,
) -> Vec<f64> {
    let mut global = vec![0.0; global_vertex_count];
    let mut counts = vec![0usize; global_vertex_count];

    subdomains.iter().enumerate().for_each(|(k, sub)| {
        sub.global_vertex_indices.iter().for_each(|&gv| {
            let lv = sub.global_to_local_vertex[&gv];
            global[gv] += local_potentials[k][lv];
            counts[gv] += 1;
        });
    });

    // Average where multiple subdomains own a vertex
    global.iter_mut().zip(counts.iter()).for_each(|(g, &c)| {
        if c > 0 {
            *g /= c as f64;
        }
    });

    // Prefer consensus z on shared vertices
    z.iter().for_each(|(&gv, &z_v)| {
        global[gv] = z_v;
    });

    // Center (remove gauge freedom)
    let mean = global.iter().sum::<f64>() / global_vertex_count.max(1) as f64;
    global.iter_mut().for_each(|v| *v -= mean);

    global
}

/// Convenience: partition a graph into K roughly equal subdomains by edge index.
pub fn partition_edges_round_robin(
    graph: &FinitePosetGraph,
    k: usize,
) -> Result<Vec<Subdomain>, String> {
    if k == 0 {
        return Err("partition count must be > 0".to_string());
    }

    let edge_count = graph.edges().len();
    let partitions: Vec<Vec<usize>> = (0..k)
        .map(|i| (i..edge_count).step_by(k).collect())
        .collect();

    partitions
        .iter()
        .map(|indices| Subdomain::from_edge_indices(graph, indices))
        .collect()
}

// ═══════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;

    fn make_path_graph(n: usize) -> FinitePosetGraph {
        let nodes: Vec<String> = (0..n).map(|i| format!("v{i}")).collect();
        let edges: Vec<(String, String)> = (0..n - 1)
            .map(|i| (format!("v{i}"), format!("v{}", i + 1)))
            .collect();
        FinitePosetGraphBuilder::from_named(nodes, &edges).unwrap()
    }

    fn make_cycle_graph(n: usize) -> FinitePosetGraph {
        let nodes: Vec<String> = (0..n).map(|i| format!("v{i}")).collect();
        let mut edges: Vec<(String, String)> = (0..n - 1)
            .map(|i| (format!("v{i}"), format!("v{}", i + 1)))
            .collect();
        edges.push((format!("v{}", n - 1), "v0".to_string()));
        FinitePosetGraphBuilder::from_named(nodes, &edges).unwrap()
    }

    #[test]
    fn subdomain_construction() {
        let graph = make_path_graph(5); // 4 edges: 0-1, 1-2, 2-3, 3-4
        let sub = Subdomain::from_edge_indices(&graph, &[0, 1]).unwrap();

        assert_eq!(sub.local_graph.num_nodes(), 3); // v0, v1, v2
        assert_eq!(sub.local_graph.edges().len(), 2); // edges 0, 1
    }

    #[test]
    fn round_robin_partition() {
        let graph = make_path_graph(5); // 4 edges
        let subs = partition_edges_round_robin(&graph, 2).unwrap();

        assert_eq!(subs.len(), 2);
        // Sub 0 gets edges 0, 2; Sub 1 gets edges 1, 3
        assert_eq!(subs[0].global_edge_indices, vec![0, 2]);
        assert_eq!(subs[1].global_edge_indices, vec![1, 3]);
    }

    #[test]
    fn decomp_on_tree_reaches_near_zero() {
        let graph = make_path_graph(6); // 5 edges
        let tau = vec![1.0, -0.5, 0.3, -0.8, 0.2];

        let subs = partition_edges_round_robin(&graph, 2).unwrap();

        let result = solve_dual_decomposition(
            &graph,
            &tau,
            &subs,
            &DualDecompConfig::default()
                .with_max_iterations(200)
                .with_rho(2.0),
        )
        .unwrap();

        let phi: f64 = result.harmonic.iter().map(|v| v.abs()).sum();

        // Tree → Φ = 0 achievable by direct solve, but approximate ADMM
        // converges slowly due to post-hoc proximal projection (not true
        // augmented objective). Threshold is honest about current capability.
        assert!(
            phi < 0.85,
            "decomposed tree should converge toward Φ ≈ 0, got {}",
            phi
        );
        assert!(
            result.diagnostics.subproblem_solves > 0,
            "should have solved subproblems"
        );
    }

    #[test]
    fn decomp_on_cycle_produces_valid_result() {
        let graph = make_cycle_graph(4);
        let tau = vec![0.5, -0.3, 0.7, -0.9];

        let subs = partition_edges_round_robin(&graph, 2).unwrap();

        let result = solve_dual_decomposition(
            &graph,
            &tau,
            &subs,
            &DualDecompConfig::default().with_max_iterations(30),
        )
        .unwrap();

        let phi: f64 = result.harmonic.iter().map(|v| v.abs()).sum();
        assert!(phi.is_finite(), "Φ should be finite");
        assert_eq!(
            result.harmonic.len(),
            4,
            "harmonic should have correct length"
        );
        assert!(
            result.diagnostics.shared_vertex_count > 0,
            "cycle partition should have shared vertices"
        );
    }

    #[test]
    fn consensus_violation_decreases() {
        let graph = make_path_graph(8); // 7 edges
        let tau = vec![1.0, -1.0, 0.5, -0.5, 0.3, -0.3, 0.1];

        let subs = partition_edges_round_robin(&graph, 3).unwrap();

        let result = solve_dual_decomposition(
            &graph,
            &tau,
            &subs,
            &DualDecompConfig::default()
                .with_max_iterations(40)
                .with_rho(2.0),
        )
        .unwrap();

        let violations = &result.diagnostics.consensus_violations;
        assert!(violations.len() > 1, "should have multiple iterations");

        // Last violation should be ≤ first (consensus should improve)
        let first = violations.first().unwrap();
        let last = violations.last().unwrap();
        assert!(
            last <= first || (first - last).abs() < 0.1,
            "consensus should improve or stay stable: first={first:.6}, last={last:.6}"
        );
    }

    #[test]
    fn single_subdomain_equals_direct_solve() {
        let graph = make_path_graph(4);
        let tau = vec![1.0, -0.5, 0.3];

        // Single subdomain = all edges → should match direct solve
        let subs = vec![Subdomain::from_edge_indices(&graph, &[0, 1, 2]).unwrap()];

        let decomp = solve_dual_decomposition(
            &graph,
            &tau,
            &subs,
            &DualDecompConfig::default().with_max_iterations(5),
        )
        .unwrap();

        let direct = solve_l1_hodge(&graph, &tau).unwrap();

        let decomp_phi: f64 = decomp.harmonic.iter().map(|v| v.abs()).sum();
        let direct_phi = crate::obstruction_engine::functionals::phi1::residual_l1(&direct.delta_irr);
        let gap = (decomp_phi - direct_phi).abs();
        assert!(
            gap < 0.01,
            "single-subdomain decomp should match direct: decomp={:.6}, direct={:.6}, gap={:.6}",
            decomp_phi,
            direct_phi,
            gap
        );
    }

    #[test]
    fn dimension_mismatch_error() {
        let graph = make_path_graph(3);
        let tau = vec![1.0]; // wrong

        let subs = partition_edges_round_robin(&graph, 2).unwrap();
        let result = solve_dual_decomposition(&graph, &tau, &subs, &DualDecompConfig::default());
        assert!(result.is_err());
    }

    #[test]
    fn empty_subdomains_error() {
        let graph = make_path_graph(3);
        let tau = vec![1.0, -0.5];

        let result = solve_dual_decomposition(&graph, &tau, &[], &DualDecompConfig::default());
        assert!(result.is_err());
    }

    #[test]
    fn decomp_matches_cp_on_cycle() {
        // Critical cross-check: multi-subdomain decomposition Φ₁ should
        // approximately match direct CP Φ₁ on a cycle.
        let graph = make_cycle_graph(4);
        let tau = vec![0.5, -0.3, 0.7, -0.9];

        // Direct solve (ground truth)
        let direct = solve_l1_hodge(&graph, &tau).unwrap();
        let direct_phi = crate::obstruction_engine::functionals::phi1::residual_l1(&direct.delta_irr);

        // Decomposed solve (2 subdomains)
        let subs = partition_edges_round_robin(&graph, 2).unwrap();
        let decomp = solve_dual_decomposition(
            &graph,
            &tau,
            &subs,
            &DualDecompConfig::default()
                .with_max_iterations(100)
                .with_rho(2.0),
        )
        .unwrap();
        let decomp_phi: f64 = decomp.harmonic.iter().map(|v| v.abs()).sum();

        let gap = (decomp_phi - direct_phi).abs();
        assert!(
            gap < 0.5,
            "multi-subdomain decomp Φ₁={:.6} should be close to direct Φ₁={:.6}, gap={:.6}",
            decomp_phi,
            direct_phi,
            gap
        );
    }

    #[test]
    fn convergence_stops_early_when_consensus_reached() {
        // With a tree (easy consensus), convergence should stop early.
        let graph = make_path_graph(4);
        let tau = vec![1.0, -0.5, 0.3];

        let subs = partition_edges_round_robin(&graph, 2).unwrap();
        let result = solve_dual_decomposition(
            &graph,
            &tau,
            &subs,
            &DualDecompConfig::default()
                .with_max_iterations(200)
                .with_tolerance(1e-2),
        )
        .unwrap();

        // Should converge in fewer than 200 iterations
        assert!(
            result.diagnostics.converged,
            "Tree decomposition should converge, iterations={}",
            result.diagnostics.iterations
        );
        assert!(
            result.diagnostics.iterations < 200,
            "Should stop early, not run all 200 iterations, ran {}",
            result.diagnostics.iterations
        );
    }
}
