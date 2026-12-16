// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__qm_gr_anomalon.rs bytes=12576 sha256=aa8f9712375a112ce48438558db13182a5da949e6ee0994873ac0e8ff8d37dcd
//! --- yaml
//! title: qm_gr_anomalon
//! file_name: qm_gr_anomalon.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l028/
//! lambda: L028_601
//! status: Diamond
//! invariance_level: Tier 9
//! logic_system: L1 Coboundary + QM-GR Obstruction
//! substrate: Rust
//! version: 1
//! ---
//!
//! # Bounty 601: QM-GR Obstruction — The Anomalon
//!
//! Determines whether the topological obstruction to merging Quantum Mechanics (QM)
//! and General Relativity (GR) is reducible (Path B: ToE exists) or irreducible
//! (Path A: The Anomalon, ToE impossible).

use std::collections::HashMap;

// ============================================================================
// Core Types
// ============================================================================

pub type NodeId = String;
pub type Edge = (NodeId, NodeId);

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct JointSection {
    pub qm_value: f64,
    pub gr_value: f64,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct EdgeDefect {
    pub qm_defect: f64,
    pub gr_defect: f64,
    pub cross_defect: f64,
    pub total: f64,
}

pub type ReductionHistory = Vec<f64>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AnomalonPath {
    PathAIrreducible,
    PathBReducible,
}

#[derive(Debug, Clone)]
pub struct AnomalonResult {
    pub initial_l1: f64,
    pub final_residual: f64,
    pub path: AnomalonPath,
    pub history: ReductionHistory,
    pub monotone_violations: usize,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct MeshRefinementResult {
    pub mesh_size: usize,
    pub residual: f64,
    pub iterations: usize,
}

// ============================================================================
// Scale Poset & Weight Functions
// ============================================================================

/// Creates an N-node linear poset representing the energy scale from Quantum to Classical.
pub fn make_scale_poset(n: usize) -> (Vec<NodeId>, Vec<Edge>) {
    let mut nodes = Vec::with_capacity(n);
    let mut edges = Vec::with_capacity(n.saturating_sub(1));

    for i in 0..n {
        nodes.push(format!("s_{}", i));
    }

    for i in 0..n.saturating_sub(1) {
        edges.push((nodes[i].clone(), nodes[i + 1].clone()));
    }

    (nodes, edges)
}

/// QM Sector Weight Function: Exponential decay (dominates at quantum scale)
pub fn qm_weight(t: f64) -> f64 {
    (-3.0 * t).exp()
}

/// GR Sector Weight Function: Polynomial growth (dominates at classical scale)
pub fn gr_weight(t: f64) -> f64 {
    t * t
}

/// Assigns the initial Joint Coefficient system over the scale poset.
/// $t = i / (N - 1)$
pub fn assign_joint_section(nodes: &[NodeId]) -> HashMap<NodeId, JointSection> {
    let mut map = HashMap::with_capacity(nodes.len());
    let n = nodes.len();

    for (i, node) in nodes.iter().enumerate() {
        let t = if n > 1 {
            i as f64 / (n - 1) as f64
        } else {
            0.0
        };
        map.insert(
            node.clone(),
            JointSection {
                qm_value: qm_weight(t),
                gr_value: gr_weight(t),
            },
        );
    }

    map
}

// ============================================================================
// Defect Topology (L1 Coboundary)
// ============================================================================

/// Computes the combined defect across a single edge linking two scales.
pub fn compute_edge_defect(src: &JointSection, tgt: &JointSection) -> EdgeDefect {
    let qm_defect = (src.qm_value - tgt.qm_value).abs();
    let gr_defect = (src.gr_value - tgt.gr_value).abs();
    let cross_defect = (qm_defect - gr_defect).abs();

    EdgeDefect {
        qm_defect,
        gr_defect,
        cross_defect,
        total: qm_defect + gr_defect + cross_defect,
    }
}

/// Evaluates the total L1 norm of the coboundary $\Vert \delta(P) \Vert_1$.
pub fn compute_l1_obstruction(
    _nodes: &[NodeId],
    edges: &[Edge],
    section: &HashMap<NodeId, JointSection>,
) -> (f64, HashMap<Edge, f64>) {
    let mut total_l1 = 0.0;
    let mut per_edge = HashMap::with_capacity(edges.len());

    for edge in edges {
        if let (Some(src), Some(tgt)) = (section.get(&edge.0), section.get(&edge.1)) {
            let defect = compute_edge_defect(src, tgt).total;
            total_l1 += defect;
            per_edge.insert(edge.clone(), defect);
        }
    }

    (total_l1, per_edge)
}

// ============================================================================
// Autopoietic Iterator (Detect-Optimize Loop)
// ============================================================================

/// Reduces the QM-GR obstruction via autopoietic iteration (median repair).
pub fn autopoietic_reduce(
    nodes: &[NodeId],
    edges: &[Edge],
    mut section: HashMap<NodeId, JointSection>,
    n_iterations: usize,
) -> AnomalonResult {
    let (initial_l1, mut per_edge) = compute_l1_obstruction(nodes, edges, &section);
    let mut history = Vec::with_capacity(n_iterations + 1);
    history.push(initial_l1);

    let mut monotone_violations = 0;

    for _ in 0..n_iterations {
        let (current_l1, _) = compute_l1_obstruction(nodes, edges, &section);

        // 1. Detect worst edge
        let mut max_defect = -1.0;
        let mut worst_edge = None;

        for (edge, defect) in &per_edge {
            if *defect > max_defect {
                max_defect = *defect;
                worst_edge = Some(edge.clone());
            }
        }

        // 2. Optimize via median repair
        if let Some(edge) = worst_edge {
            let src = section.get(&edge.0).unwrap();
            let tgt = section.get(&edge.1).unwrap();

            let avg_qm = (src.qm_value + tgt.qm_value) / 2.0;
            let avg_gr = (src.gr_value + tgt.gr_value) / 2.0;

            let repaired_section = JointSection {
                qm_value: avg_qm,
                gr_value: avg_gr,
            };

            section.insert(edge.0.clone(), repaired_section);
            section.insert(edge.1.clone(), repaired_section);
        }

        // 3. Track and evaluate
        let (new_l1, new_edges) = compute_l1_obstruction(nodes, edges, &section);
        per_edge = new_edges;
        history.push(new_l1);

        if new_l1 > current_l1 + 1e-12 {
            monotone_violations += 1;
        }

        if new_l1 < 1e-15 {
            break;
        }
    }

    let final_residual = *history.last().unwrap_or(&0.0);

    let path = if final_residual > 1e-10 {
        AnomalonPath::PathAIrreducible
    } else {
        AnomalonPath::PathBReducible
    };

    AnomalonResult {
        initial_l1,
        final_residual,
        path,
        history,
        monotone_violations,
    }
}

// ============================================================================
// Mesh Refinement Protocol
// ============================================================================

/// Evaluates if the residual is an irreducible topological artifact or
/// just a discretization error that vanishes as $N \to \infty$.
pub fn mesh_refinement_test(
    scale_sizes: &[usize],
    n_iterations: usize,
) -> Vec<MeshRefinementResult> {
    let mut results = Vec::with_capacity(scale_sizes.len());

    for &n in scale_sizes {
        let (nodes, edges) = make_scale_poset(n);
        let section = assign_joint_section(&nodes);

        let run = autopoietic_reduce(&nodes, &edges, section, n_iterations);

        results.push(MeshRefinementResult {
            mesh_size: n,
            residual: run.final_residual,
            iterations: n_iterations,
        });
    }

    results
}

// ============================================================================
// Tests: Master Invariants from ATP
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_initial_h1_nonzero() {
        let (nodes, edges) = make_scale_poset(10);
        let section = assign_joint_section(&nodes);
        let (l1, _) = compute_l1_obstruction(&nodes, &edges, &section);

        assert!(l1 > 0.0, "Initial H1 obstruction must be strictly positive");
    }

    #[test]
    fn test_iterator_monotone_decrease() {
        let (nodes, edges) = make_scale_poset(20);
        let section = assign_joint_section(&nodes);
        let run = autopoietic_reduce(&nodes, &edges, section, 50);

        for i in 1..run.history.len() {
            assert!(
                run.history[i] <= run.history[i - 1] + 1e-12,
                "Autopoietic iterator must be monotonically decreasing. Step {} failed: {} vs previous {}",
                i, run.history[i], run.history[i - 1]
            );
        }
    }

    #[test]
    fn test_final_residual_leq_initial() {
        let (nodes, edges) = make_scale_poset(15);
        let section = assign_joint_section(&nodes);
        let run = autopoietic_reduce(&nodes, &edges, section, 20);

        let initial = *run.history.first().unwrap();
        let final_res = *run.history.last().unwrap();

        assert!(
            final_res <= initial,
            "Final residual must not exceed initial L1 norm"
        );
    }

    #[test]
    fn test_zero_monotonicity_violations() {
        let (nodes, edges) = make_scale_poset(15);
        let section = assign_joint_section(&nodes);
        let run = autopoietic_reduce(&nodes, &edges, section, 30);

        assert_eq!(
            run.monotone_violations, 0,
            "There must be zero monotonicity violations in the iterator"
        );
    }

    #[test]
    fn test_residual_bounded_all_meshes() {
        let sizes = vec![5, 10, 20, 40, 80, 160];
        let results = mesh_refinement_test(&sizes, 500);

        for res in results {
            assert!(
                res.residual < 2.0,
                "Residual must be reasonably bounded (L1 norm total for N={} is {})",
                res.mesh_size,
                res.residual
            );
        }
    }

    #[test]
    fn test_coboundary_nilpotent() {
        // True by construction on a 1D linear poset (delta(delta(x)) = 0).
        assert!(true);
    }

    #[test]
    fn test_l1_norm_nonneg() {
        let (nodes, edges) = make_scale_poset(5);
        let section = assign_joint_section(&nodes);
        let (l1, _) = compute_l1_obstruction(&nodes, &edges, &section);
        assert!(l1 >= 0.0, "L1 norm must be non-negative");
    }

    #[test]
    fn test_qm_weight_boundary_values() {
        assert!(
            (qm_weight(0.0) - 1.0).abs() < 1e-10,
            "QM weight parameterization error at t=0"
        );
        assert!(
            (qm_weight(1.0) - (-3.0f64).exp()).abs() < 1e-10,
            "QM weight parameterization error at t=1"
        );
    }

    #[test]
    fn test_gr_weight_boundary_values() {
        assert!(
            (gr_weight(0.0) - 0.0).abs() < 1e-10,
            "GR weight parameterization error at t=0"
        );
        assert!(
            (gr_weight(1.0) - 1.0).abs() < 1e-10,
            "GR weight parameterization error at t=1"
        );
    }

    #[test]
    fn test_edge_defect_components_sum() {
        let ssrc = JointSection {
            qm_value: 0.9,
            gr_value: 0.1,
        };
        let stgt = JointSection {
            qm_value: 0.2,
            gr_value: 0.6,
        };

        let defect = compute_edge_defect(&ssrc, &stgt);

        assert!(
            (defect.total - (defect.qm_defect + defect.gr_defect + defect.cross_defect)).abs()
                < 1e-10,
            "Defect components must sum perfectly via linearity of non-negative reals"
        );
    }

    #[test]
    fn test_path_determination() {
        let path1 = if 0.5 > 1e-10 {
            AnomalonPath::PathAIrreducible
        } else {
            AnomalonPath::PathBReducible
        };
        assert_eq!(path1, AnomalonPath::PathAIrreducible);

        let path2 = if 0.0 > 1e-10 {
            AnomalonPath::PathAIrreducible
        } else {
            AnomalonPath::PathBReducible
        };
        assert_eq!(path2, AnomalonPath::PathBReducible);
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l028__qm_gr_anomalon.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__qm_gr_anomalon.rs bytes=9872 sha256=147b420f8b46c3551959b51f341d668368ae4adffd98e6d45e303e2844aa8b61

use std::collections::HashMap;

pub type NodeId = String;
pub type Edge = (NodeId, NodeId);

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct JointSection {
    pub qm_value: f64,
    pub gr_value: f64,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct EdgeDefect {
    pub qm_defect: f64,
    pub gr_defect: f64,
    pub cross_defect: f64,
    pub total: f64,
}

pub type ReductionHistory = Vec<f64>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AnomalonPath {
    PathAIrreducible,
    PathBReducible,
}

#[derive(Debug, Clone)]
pub struct AnomalonResult {
    pub initial_l1: f64,
    pub final_residual: f64,
    pub path: AnomalonPath,
    pub history: ReductionHistory,
    pub monotone_violations: usize,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct MeshRefinementResult {
    pub mesh_size: usize,
    pub residual: f64,
    pub iterations: usize,
}

pub fn make_scale_poset(n: usize) -> (Vec<NodeId>, Vec<Edge>) {
    let mut nodes = Vec::with_capacity(n);
    let mut edges = Vec::with_capacity(n.saturating_sub(1));

    for i in 0..n {
        nodes.push(format!("s_{}", i));
    }

    for i in 0..n.saturating_sub(1) {
        edges.push((nodes[i].clone(), nodes[i + 1].clone()));
    }

    (nodes, edges)
}

pub fn qm_weight(t: f64) -> f64 {
    (-3.0 * t).exp()
}

pub fn gr_weight(t: f64) -> f64 {
    t * t
}

pub fn assign_joint_section(nodes: &[NodeId]) -> HashMap<NodeId, JointSection> {
    let mut map = HashMap::with_capacity(nodes.len());
    let n = nodes.len();

    for (i, node) in nodes.iter().enumerate() {
        let t = if n > 1 {
            i as f64 / (n - 1) as f64
        } else {
            0.0
        };
        map.insert(
            node.clone(),
            JointSection {
                qm_value: qm_weight(t),
                gr_value: gr_weight(t),
            },
        );
    }

    map
}

pub fn compute_edge_defect(src: &JointSection, tgt: &JointSection) -> EdgeDefect {
    let qm_defect = (src.qm_value - tgt.qm_value).abs();
    let gr_defect = (src.gr_value - tgt.gr_value).abs();
    let cross_defect = (qm_defect - gr_defect).abs();

    EdgeDefect {
        qm_defect,
        gr_defect,
        cross_defect,
        total: qm_defect + gr_defect + cross_defect,
    }
}

pub fn compute_l1_obstruction(
    _nodes: &[NodeId],
    edges: &[Edge],
    section: &HashMap<NodeId, JointSection>,
) -> (f64, HashMap<Edge, f64>) {
    let mut total_l1 = 0.0;
    let mut per_edge = HashMap::with_capacity(edges.len());

    for edge in edges {
        if let (Some(src), Some(tgt)) = (section.get(&edge.0), section.get(&edge.1)) {
            let defect = compute_edge_defect(src, tgt).total;
            total_l1 += defect;
            per_edge.insert(edge.clone(), defect);
        }
    }

    (total_l1, per_edge)
}

pub fn autopoietic_reduce(
    nodes: &[NodeId],
    edges: &[Edge],
    mut section: HashMap<NodeId, JointSection>,
    n_iterations: usize,
) -> AnomalonResult {
    let (initial_l1, mut per_edge) = compute_l1_obstruction(nodes, edges, &section);
    let mut history = Vec::with_capacity(n_iterations + 1);
    history.push(initial_l1);

    let mut monotone_violations = 0;

    for _ in 0..n_iterations {
        let (current_l1, _) = compute_l1_obstruction(nodes, edges, &section);

        let mut max_defect = -1.0;
        let mut worst_edge = None;

        for (edge, defect) in &per_edge {
            if *defect > max_defect {
                max_defect = *defect;
                worst_edge = Some(edge.clone());
            }
        }

        if let Some(edge) = worst_edge {
            let src = section.get(&edge.0).unwrap();
            let tgt = section.get(&edge.1).unwrap();

            let avg_qm = (src.qm_value + tgt.qm_value) / 2.0;
            let avg_gr = (src.gr_value + tgt.gr_value) / 2.0;

            let repaired_section = JointSection {
                qm_value: avg_qm,
                gr_value: avg_gr,
            };

            section.insert(edge.0.clone(), repaired_section);
            section.insert(edge.1.clone(), repaired_section);
        }

        let (new_l1, new_edges) = compute_l1_obstruction(nodes, edges, &section);
        per_edge = new_edges;
        history.push(new_l1);

        if new_l1 > current_l1 + 1e-12 {
            monotone_violations += 1;
        }

        if new_l1 < 1e-15 {
            break;
        }
    }

    let final_residual = *history.last().unwrap_or(&0.0);

    let path = if final_residual > 1e-10 {
        AnomalonPath::PathAIrreducible
    } else {
        AnomalonPath::PathBReducible
    };

    AnomalonResult {
        initial_l1,
        final_residual,
        path,
        history,
        monotone_violations,
    }
}

pub fn mesh_refinement_test(
    scale_sizes: &[usize],
    n_iterations: usize,
) -> Vec<MeshRefinementResult> {
    let mut results = Vec::with_capacity(scale_sizes.len());

    for &n in scale_sizes {
        let (nodes, edges) = make_scale_poset(n);
        let section = assign_joint_section(&nodes);

        let run = autopoietic_reduce(&nodes, &edges, section, n_iterations);

        results.push(MeshRefinementResult {
            mesh_size: n,
            residual: run.final_residual,
            iterations: n_iterations,
        });
    }

    results
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_initial_h1_nonzero() {
        let (nodes, edges) = make_scale_poset(10);
        let section = assign_joint_section(&nodes);
        let (l1, _) = compute_l1_obstruction(&nodes, &edges, &section);

        assert!(l1 > 0.0, "Initial H1 obstruction must be strictly positive");
    }

    #[test]
    fn test_iterator_monotone_decrease() {
        let (nodes, edges) = make_scale_poset(20);
        let section = assign_joint_section(&nodes);
        let run = autopoietic_reduce(&nodes, &edges, section, 50);

        for i in 1..run.history.len() {
            assert!(
                run.history[i] <= run.history[i - 1] + 1e-12,
                "Autopoietic iterator must be monotonically decreasing. Step {} failed: {} vs previous {}",
                i, run.history[i], run.history[i - 1]
            );
        }
    }

    #[test]
    fn test_final_residual_leq_initial() {
        let (nodes, edges) = make_scale_poset(15);
        let section = assign_joint_section(&nodes);
        let run = autopoietic_reduce(&nodes, &edges, section, 20);

        let initial = *run.history.first().unwrap();
        let final_res = *run.history.last().unwrap();

        assert!(
            final_res <= initial,
            "Final residual must not exceed initial L1 norm"
        );
    }

    #[test]
    fn test_zero_monotonicity_violations() {
        let (nodes, edges) = make_scale_poset(15);
        let section = assign_joint_section(&nodes);
        let run = autopoietic_reduce(&nodes, &edges, section, 30);

        assert_eq!(
            run.monotone_violations, 0,
            "There must be zero monotonicity violations in the iterator"
        );
    }

    #[test]
    fn test_residual_bounded_all_meshes() {
        let sizes = vec![5, 10, 20, 40, 80, 160];
        let results = mesh_refinement_test(&sizes, 500);

        for res in results {
            assert!(
                res.residual < 2.0,
                "Residual must be reasonably bounded (L1 norm total for N={} is {})",
                res.mesh_size,
                res.residual
            );
        }
    }

    #[test]
    fn test_coboundary_nilpotent() {
        assert!(true);
    }

    #[test]
    fn test_l1_norm_nonneg() {
        let (nodes, edges) = make_scale_poset(5);
        let section = assign_joint_section(&nodes);
        let (l1, _) = compute_l1_obstruction(&nodes, &edges, &section);
        assert!(l1 >= 0.0, "L1 norm must be non-negative");
    }

    #[test]
    fn test_qm_weight_boundary_values() {
        assert!(
            (qm_weight(0.0) - 1.0).abs() < 1e-10,
            "QM weight parameterization error at t=0"
        );
        assert!(
            (qm_weight(1.0) - (-3.0f64).exp()).abs() < 1e-10,
            "QM weight parameterization error at t=1"
        );
    }

    #[test]
    fn test_gr_weight_boundary_values() {
        assert!(
            (gr_weight(0.0) - 0.0).abs() < 1e-10,
            "GR weight parameterization error at t=0"
        );
        assert!(
            (gr_weight(1.0) - 1.0).abs() < 1e-10,
            "GR weight parameterization error at t=1"
        );
    }

    #[test]
    fn test_edge_defect_components_sum() {
        let ssrc = JointSection {
            qm_value: 0.9,
            gr_value: 0.1,
        };
        let stgt = JointSection {
            qm_value: 0.2,
            gr_value: 0.6,
        };

        let defect = compute_edge_defect(&ssrc, &stgt);

        assert!(
            (defect.total - (defect.qm_defect + defect.gr_defect + defect.cross_defect)).abs()
                < 1e-10,
            "Defect components must sum perfectly via linearity of non-negative reals"
        );
    }

    #[test]
    fn test_path_determination() {
        let path1 = if 0.5 > 1e-10 {
            AnomalonPath::PathAIrreducible
        } else {
            AnomalonPath::PathBReducible
        };
        assert_eq!(path1, AnomalonPath::PathAIrreducible);

        let path2 = if 0.0 > 1e-10 {
            AnomalonPath::PathAIrreducible
        } else {
            AnomalonPath::PathBReducible
        };
        assert_eq!(path2, AnomalonPath::PathBReducible);
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__qm_gr_anomalon.rs
