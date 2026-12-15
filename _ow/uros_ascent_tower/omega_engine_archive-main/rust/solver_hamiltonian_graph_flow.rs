//! Hamiltonian Graph-Flow Solver — Pure Computation Layer.
//!
//! Provides the mathematical core for symplectic (energy-conserving)
//! evolution on graphs via Störmer-Verlet (leapfrog) integration.
//!
//! This is a SOLVER + FUNCTIONAL. It computes:
//!   - Leapfrog step (symplectic, time-reversible, second-order)
//!   - Kinetic / potential / total energy
//!   - Noether charge (translation symmetry → conserved total momentum)
//!   - Γ₂ instability metric (oscillation imbalance diagnostic)
//!
//! It does NOT:
//!   - Iterate or build trajectories (→ Engine)
//!   - Classify energy_conserved = true/false (→ Evaluator)
//!   - Manage convergence or stopping (→ Engine)
//!
//! ## Hamiltonian Formulation
//!
//! Given graph G=(V,E) with vertex potentials q: V→ℝ and conjugate momenta p: V→ℝ:
//!
//!   H(q,p) = T(p) + V(q) = ½Σ_v p_v² + ½Σ_e (q_tgt − q_src)²
//!
//! Hamilton's equations on the graph:
//!   dq_v/dt = ∂H/∂p_v = p_v
//!   dp_v/dt = −∂H/∂q_v = −(L·q)_v   (graph Laplacian)
//!
//! ## Leapfrog Integration (Symplectic)
//!
//!   p ← p − ½dt·L·q     (half kick)
//!   q ← q + dt·p         (drift)
//!   p ← p − ½dt·L·q     (half kick)
//!
//! ## Γ₂ Instability Metric
//!
//! Normalized Hamiltonian oscillation imbalance:
//!
//!   Γ₂(q,p) = |T(p) − V(q)| / (T(p) + V(q) + ε)
//!
//! Γ₂ ≈ 0 → balanced kinetic-potential exchange (stable oscillation)
//! Γ₂ ≈ 1 → energy concentrated in one mode (instability)
//!
//! ## Noether Charges
//!
//! Translation symmetry q→q+ε·1 ⟹ conserved total momentum Q = Σ_v p_v.

use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use serde::{Deserialize, Serialize};

// ════════════════════════════════════════════════════════════════
// Data types
// ════════════════════════════════════════════════════════════════

/// Immutable phase-space snapshot at time t.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct HamiltonianSnapshot {
    pub graph: FinitePosetGraph,
    /// Generalized positions (vertex potentials).
    pub positions: Vec<f64>,
    /// Conjugate momenta.
    pub momenta: Vec<f64>,
    /// Kinetic energy T = ½Σp².
    pub kinetic_energy: f64,
    /// Potential energy V = ½Σ(∇q)².
    pub potential_energy: f64,
    /// Total Hamiltonian H = T + V.
    pub hamiltonian: f64,
    /// Noether charge: total momentum Σp (translation symmetry).
    pub noether_momentum: f64,
    pub timestep: usize,
}

/// Γ₂ instability metrics — diagnostic output from the Hamiltonian functional.
///
/// Γ₂ measures the normalized oscillation imbalance between kinetic
/// and potential energy. It is the natural probe for instability
/// in the Hamiltonian regime, complementing Φ₁ (consistency) in
/// the dissipative regime.
#[derive(Debug, Clone)]
pub struct Gamma2Metrics {
    pub kinetic: f64,
    pub potential: f64,
    pub hamiltonian: f64,
    /// Γ₂ = |T − V| / (T + V + ε)
    pub gamma2: f64,
    /// |Γ₂(t+1) − Γ₂(t)| — rate of imbalance change.
    pub gamma2_delta: Option<f64>,
    /// Total momentum Σp (Noether charge).
    pub noether_momentum: f64,
    /// |Q(t) − Q(0)| — drift from initial Noether charge.
    pub noether_drift: Option<f64>,
}

// ════════════════════════════════════════════════════════════════
// Core: Hamiltonian components (pure computation)
// ════════════════════════════════════════════════════════════════

/// Kinetic energy: T(p) = ½Σ p_v².
pub fn kinetic_energy(momenta: &[f64]) -> f64 {
    0.5 * momenta.iter().map(|p| p * p).sum::<f64>()
}

/// Potential energy: V(q) = ½Σ_e (q_tgt − q_src)².
pub fn potential_energy(positions: &[f64], edges: &[(usize, usize)]) -> f64 {
    0.5 * edges
        .iter()
        .map(|&(s, t)| {
            let d = positions[t] - positions[s];
            d * d
        })
        .sum::<f64>()
}

/// Compute the graph Laplacian action: (L·q)_v.
pub fn laplacian_action(positions: &[f64], edges: &[(usize, usize)]) -> Vec<f64> {
    let n = positions.len();
    let mut lq = vec![0.0; n];
    for &(src, tgt) in edges {
        let diff = positions[src] - positions[tgt];
        lq[src] += diff;
        lq[tgt] -= diff;
    }
    lq
}

/// Noether charge for translation symmetry: Q = Σ p_v.
pub fn noether_total_momentum(momenta: &[f64]) -> f64 {
    momenta.iter().sum()
}

// ════════════════════════════════════════════════════════════════
// Core: Leapfrog (Störmer-Verlet) integrator
// ════════════════════════════════════════════════════════════════

/// One leapfrog step: symplectic, time-reversible, second-order.
///
/// Returns (q_new, p_new). This is the canonical solver primitive.
pub fn leapfrog_step(
    positions: &[f64],
    momenta: &[f64],
    edges: &[(usize, usize)],
    dt: f64,
) -> (Vec<f64>, Vec<f64>) {
    let n = positions.len();

    // Half kick: p ← p − ½dt·L·q
    let lq = laplacian_action(positions, edges);
    let p_half: Vec<f64> = (0..n).map(|i| momenta[i] - 0.5 * dt * lq[i]).collect();

    // Drift: q ← q + dt·p
    let q_new: Vec<f64> = (0..n).map(|i| positions[i] + dt * p_half[i]).collect();

    // Half kick: p ← p − ½dt·L·q_new
    let lq_new = laplacian_action(&q_new, edges);
    let p_new: Vec<f64> = (0..n).map(|i| p_half[i] - 0.5 * dt * lq_new[i]).collect();

    (q_new, p_new)
}

// ════════════════════════════════════════════════════════════════
// Functional: Γ₂ instability metric
// ════════════════════════════════════════════════════════════════

/// Compute Γ₂ instability metrics from energy components.
///
/// Γ₂ = |T − V| / (T + V + ε)
///
/// Range: Γ₂ ∈ [0, 1] for finite non-negative energies.
///
/// This is a FUNCTIONAL. It computes a diagnostic value from
/// state observables. It does not decide anything.
pub fn compute_gamma2(
    kinetic: f64,
    potential: f64,
    noether_momentum: f64,
    previous_gamma2: Option<f64>,
    initial_noether: Option<f64>,
    eps: f64,
) -> Gamma2Metrics {
    let h = kinetic + potential;

    // Guard: non-finite inputs produce NaN Γ₂ rather than propagating silently.
    let gamma2 = if !h.is_finite() || !kinetic.is_finite() || !potential.is_finite() {
        f64::NAN
    } else {
        let g = (kinetic - potential).abs() / (h + eps);
        debug_assert!(
            g >= 0.0 && g <= 1.0 + 1e-12,
            "Γ₂ out of bounds [0,1]: {g}"
        );
        g
    };

    let gamma2_delta = previous_gamma2.map(|g_prev| (gamma2 - g_prev).abs());
    let noether_drift = initial_noether.map(|q0| (noether_momentum - q0).abs());

    Gamma2Metrics {
        kinetic,
        potential,
        hamiltonian: h,
        gamma2,
        gamma2_delta,
        noether_momentum,
        noether_drift,
    }
}

// NOTE: evaluate_gamma2 and Gamma2Verdict have been moved to
// evaluators/evaluator_gamma2.rs per the architectural contract:
// solvers/ must NOT contain acceptance/classification logic.

// ════════════════════════════════════════════════════════════════
// Snapshot construction (pure, no side effects)
// ════════════════════════════════════════════════════════════════

/// Build an immutable phase-space snapshot.
pub fn build_hamiltonian_snapshot(
    graph: &FinitePosetGraph,
    positions: &[f64],
    momenta: &[f64],
    timestep: usize,
) -> HamiltonianSnapshot {
    let t = kinetic_energy(momenta);
    let v = potential_energy(positions, graph.edges());
    HamiltonianSnapshot {
        graph: graph.clone(),
        positions: positions.to_vec(),
        momenta: momenta.to_vec(),
        kinetic_energy: t,
        potential_energy: v,
        hamiltonian: t + v,
        noether_momentum: noether_total_momentum(momenta),
        timestep,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn chain_graph() -> FinitePosetGraph {
        FinitePosetGraph::from_pairs(&[(0, 1), (1, 2), (2, 3)])
    }

    #[test]
    fn leapfrog_preserves_energy() {
        let graph = chain_graph();
        let q = vec![0.0, 1.0, 3.0, 6.0];
        let p = vec![0.0, 0.0, 0.0, 0.0];

        let h0 = kinetic_energy(&p) + potential_energy(&q, graph.edges());

        let mut q_cur = q;
        let mut p_cur = p;
        for _ in 0..1000 {
            let (q_new, p_new) = leapfrog_step(&q_cur, &p_cur, graph.edges(), 0.01);
            q_cur = q_new;
            p_cur = p_new;
        }

        let h_final = kinetic_energy(&p_cur) + potential_energy(&q_cur, graph.edges());
        let drift = (h_final - h0).abs() / h0.abs();
        assert!(
            drift < 1e-4,
            "Leapfrog must conserve energy: relative drift = {drift}"
        );
    }

    #[test]
    fn leapfrog_preserves_total_momentum() {
        let graph = chain_graph();
        let q = vec![0.0, 1.0, 3.0, 6.0];
        let p = vec![1.0, -0.5, 0.3, 0.2]; // total = 1.0

        let q0_momentum = noether_total_momentum(&p);

        let mut q_cur = q;
        let mut p_cur = p;
        for _ in 0..500 {
            let (q_new, p_new) = leapfrog_step(&q_cur, &p_cur, graph.edges(), 0.01);
            q_cur = q_new;
            p_cur = p_new;
        }

        let q_final = noether_total_momentum(&p_cur);
        assert!(
            (q_final - q0_momentum).abs() < 1e-10,
            "Total momentum must be conserved: {} vs {}",
            q_final,
            q0_momentum
        );
    }

    #[test]
    fn zero_momenta_at_equilibrium_is_fixed_point() {
        let graph = chain_graph();
        let q = vec![1.0, 1.0, 1.0, 1.0]; // flat = equilibrium
        let p = vec![0.0, 0.0, 0.0, 0.0];

        let (q_new, p_new) = leapfrog_step(&q, &p, graph.edges(), 0.01);
        for i in 0..4 {
            assert!((q_new[i] - q[i]).abs() < 1e-14);
            assert!((p_new[i] - p[i]).abs() < 1e-14);
        }
    }

    #[test]
    fn time_reversibility() {
        let graph = chain_graph();
        let q0 = vec![0.0, 1.0, 3.0, 6.0];
        let p0 = vec![0.5, -0.3, 0.1, -0.3];
        let dt = 0.01;
        let steps = 100;

        // Forward.
        let mut q = q0.clone();
        let mut p = p0.clone();
        for _ in 0..steps {
            let (qn, pn) = leapfrog_step(&q, &p, graph.edges(), dt);
            q = qn;
            p = pn;
        }

        // Reverse momenta, integrate backward.
        p.iter_mut().for_each(|v| *v = -*v);
        for _ in 0..steps {
            let (qn, pn) = leapfrog_step(&q, &p, graph.edges(), dt);
            q = qn;
            p = pn;
        }
        p.iter_mut().for_each(|v| *v = -*v);

        // Should return to initial state.
        for i in 0..4 {
            assert!(
                (q[i] - q0[i]).abs() < 1e-10,
                "Position {i} not reversed: {} vs {}",
                q[i],
                q0[i]
            );
            assert!(
                (p[i] - p0[i]).abs() < 1e-10,
                "Momentum {i} not reversed: {} vs {}",
                p[i],
                p0[i]
            );
        }
    }

    // ── Γ₂ functional tests ──────────────────────────────────

    #[test]
    fn gamma2_balanced_exchange() {
        // Equal T and V → Γ₂ ≈ 0
        let m = compute_gamma2(5.0, 5.0, 0.0, None, None, 1e-12);
        assert!(m.gamma2 < 1e-10, "Balanced: Γ₂ = {}", m.gamma2);
    }

    #[test]
    fn gamma2_pure_kinetic() {
        // All kinetic, no potential → Γ₂ ≈ 1
        let m = compute_gamma2(10.0, 0.0, 0.0, None, None, 1e-12);
        assert!(
            (m.gamma2 - 1.0).abs() < 1e-6,
            "Pure kinetic: Γ₂ = {}",
            m.gamma2
        );
    }

    #[test]
    fn gamma2_delta_tracked() {
        let m = compute_gamma2(5.0, 5.0, 0.0, Some(0.8), None, 1e-12);
        assert!(m.gamma2_delta.is_some());
        // gamma2 ≈ 0, previous was 0.8, so delta ≈ 0.8
        assert!((m.gamma2_delta.unwrap() - 0.8).abs() < 0.01);
    }

    #[test]
    fn noether_drift_tracked() {
        let m = compute_gamma2(5.0, 5.0, 1.5, None, Some(1.0), 1e-12);
        assert!(m.noether_drift.is_some());
        assert!((m.noether_drift.unwrap() - 0.5).abs() < 1e-12);
    }

    #[test]
    fn gamma2_nan_on_non_finite_input() {
        let m = compute_gamma2(f64::INFINITY, 5.0, 0.0, None, None, 1e-12);
        assert!(m.gamma2.is_nan(), "Inf input must produce NaN Γ₂");

        let m2 = compute_gamma2(f64::NAN, 5.0, 0.0, None, None, 1e-12);
        assert!(m2.gamma2.is_nan(), "NaN input must produce NaN Γ₂");
    }
}
