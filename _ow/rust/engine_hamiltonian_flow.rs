//! Hamiltonian Graph-Flow Engine.
//!
//! Orchestrates symplectic evolution by wiring together:
//!   - **Solver**: `leapfrog_step` (symplectic integrator)
//!   - **Functional**: `compute_gamma2` (Γ₂ instability metric)
//!   - **Evaluator**: injected via `Gamma2Evaluator` trait
//!
//! This is an ENGINE. It owns the iteration loop, trajectory
//! construction, and diagnostic aggregation. It does not contain
//! math or evaluation logic.
//!
//! ## Architectural fixes (relative to first draft)
//!
//! 1. Evaluator injected via trait — no hard dependency on concrete evaluator.
//! 2. Observables gathered via `HamiltonianObservables` — no manual energy calls.
//! 3. Snapshot stores `graph_id` — graph stored once in result, not per-step.
//! 4. `energy_conserved` removed — that is an evaluator classification.
//! 5. `hamiltonian_engine_step` unified under `EngineStep` trait.
//! 6. Termination abstraction via `TerminationReason` enum.
//! 7. Per-step `StepDiagnostics` with Γ₂ metrics + verdict.

use crate::obstruction_engine::solvers::solver_hamiltonian_graph_flow::{
    compute_gamma2, kinetic_energy, leapfrog_step, noether_total_momentum, potential_energy,
    Gamma2Metrics,
};
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;

// ════════════════════════════════════════════════════════════════
// Fix #1: Evaluator trait — Engine depends on interface, not impl
// ════════════════════════════════════════════════════════════════

/// Γ₂ evaluator verdict — classification of Hamiltonian stability.
/// Defined here at the evaluator/engine boundary, NOT in the solver.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Gamma2Verdict {
    /// Balanced kinetic-potential exchange.
    Stable,
    /// Energy concentrated in one mode or rapidly changing imbalance.
    Oscillatory,
    /// Conserved quantity drift exceeds tolerance.
    NoetherViolation,
}

/// Trait for Γ₂ evaluation. Engine depends on this trait, not
/// on a concrete evaluator function.
pub trait Gamma2Evaluator {
    fn evaluate(&self, metrics: &Gamma2Metrics) -> Gamma2Verdict;
}

/// Default threshold-based evaluator.
#[derive(Debug, Clone)]
pub struct ThresholdGamma2Evaluator {
    pub gamma2_threshold: f64,
    pub gamma2_delta_threshold: f64,
    pub noether_drift_threshold: f64,
}

impl Default for ThresholdGamma2Evaluator {
    fn default() -> Self {
        Self {
            gamma2_threshold: 0.8,
            gamma2_delta_threshold: 0.3,
            noether_drift_threshold: 1e-6,
        }
    }
}

impl Gamma2Evaluator for ThresholdGamma2Evaluator {
    fn evaluate(&self, metrics: &Gamma2Metrics) -> Gamma2Verdict {
        if metrics
            .noether_drift
            .is_some_and(|d| d > self.noether_drift_threshold)
        {
            return Gamma2Verdict::NoetherViolation;
        }

        if metrics.gamma2 > self.gamma2_threshold
            || metrics
                .gamma2_delta
                .is_some_and(|d| d > self.gamma2_delta_threshold)
        {
            return Gamma2Verdict::Oscillatory;
        }

        Gamma2Verdict::Stable
    }
}

// ════════════════════════════════════════════════════════════════
// Fix #2: Observables struct — single computation boundary
// ════════════════════════════════════════════════════════════════

/// Gathered state observables from a (q, p, edges) triple.
/// Engine calls `compute_observables` once; never touches raw energy fns.
#[derive(Debug, Clone)]
pub struct HamiltonianObservables {
    pub kinetic: f64,
    pub potential: f64,
    pub noether: f64,
}

fn compute_observables(
    positions: &[f64],
    momenta: &[f64],
    edges: &[(usize, usize)],
) -> HamiltonianObservables {
    HamiltonianObservables {
        kinetic: kinetic_energy(momenta),
        potential: potential_energy(positions, edges),
        noether: noether_total_momentum(momenta),
    }
}

// ════════════════════════════════════════════════════════════════
// Fix #3: Lightweight snapshot — graph_id, not full clone
// ════════════════════════════════════════════════════════════════

/// Lightweight phase-space snapshot. Stores `graph_id` instead
/// of cloning the full graph at every timestep.
#[derive(Debug, Clone)]
pub struct EngineSnapshot {
    /// Identifies which graph version this snapshot belongs to.
    pub graph_id: u64,
    pub positions: Vec<f64>,
    pub momenta: Vec<f64>,
    pub kinetic_energy: f64,
    pub potential_energy: f64,
    pub hamiltonian: f64,
    pub noether_momentum: f64,
    pub timestep: usize,
}

// ════════════════════════════════════════════════════════════════
// Fix #6: Termination abstraction
// ════════════════════════════════════════════════════════════════

/// Why the engine loop terminated.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminationReason {
    /// Reached `max_steps`.
    MaxSteps,
    /// Evaluator issued a `NoetherViolation` verdict.
    NoetherViolation { step: usize },
}

// ════════════════════════════════════════════════════════════════
// Fix #7: Per-step diagnostics
// ════════════════════════════════════════════════════════════════

/// Γ₂ diagnostics computed at each engine step.
#[derive(Debug, Clone)]
pub struct StepDiagnostics {
    pub gamma2: Gamma2Metrics,
    pub verdict: Gamma2Verdict,
}

// ════════════════════════════════════════════════════════════════
// Configuration
// ════════════════════════════════════════════════════════════════

/// Configuration for the Hamiltonian evolution engine.
#[derive(Debug, Clone)]
pub struct HamiltonianEngineConfig {
    /// Integration timestep dt.
    pub dt: f64,
    /// Maximum number of leapfrog steps.
    pub max_steps: usize,
    /// Epsilon for Γ₂ denominator stability.
    pub gamma2_eps: f64,
}

impl Default for HamiltonianEngineConfig {
    fn default() -> Self {
        Self {
            dt: 0.01,
            max_steps: 1000,
            gamma2_eps: 1e-12,
        }
    }
}

// ════════════════════════════════════════════════════════════════
// Fix #4: Result — no `energy_conserved`, raw drift only
// ════════════════════════════════════════════════════════════════

/// Result of a Hamiltonian evolution run.
#[derive(Debug, Clone)]
pub struct HamiltonianEvolutionResult {
    /// The graph (stored once, not per-snapshot).
    pub graph: FinitePosetGraph,
    /// Graph identity token for snapshot cross-referencing.
    pub graph_id: u64,
    /// Full immutable trajectory of phase-space snapshots.
    pub trajectory: Vec<EngineSnapshot>,
    /// Per-step Γ₂ diagnostics and evaluator verdicts.
    pub diagnostics: Vec<StepDiagnostics>,
    /// Relative energy drift: |H_final − H_0| / |H_0|.
    pub relative_energy_drift: f64,
    /// Maximum Noether charge deviation: max|Q_t − Q_0|.
    pub max_noether_drift: f64,
    /// Why the engine loop terminated.
    pub termination: TerminationReason,
}

// ════════════════════════════════════════════════════════════════
// Fix #5: EngineStep trait — unifies single-step and loop
// ════════════════════════════════════════════════════════════════

/// Phase-space state for the Hamiltonian engine.
#[derive(Debug, Clone)]
pub struct HamiltonianState {
    pub positions: Vec<f64>,
    pub momenta: Vec<f64>,
}

/// Single-step engine interface.
pub trait EngineStep {
    type State;
    type Metrics;

    fn step(&self, state: &Self::State) -> (Self::State, Self::Metrics);
}

/// Concrete single-step engine wired to leapfrog + Γ₂.
pub struct HamiltonianStepEngine<'a, E: Gamma2Evaluator> {
    pub graph: &'a FinitePosetGraph,
    pub dt: f64,
    pub eps: f64,
    pub evaluator: &'a E,
    pub initial_noether: Option<f64>,
    pub previous_gamma2: Option<f64>,
}

impl<E: Gamma2Evaluator> EngineStep for HamiltonianStepEngine<'_, E> {
    type State = HamiltonianState;
    type Metrics = StepDiagnostics;

    fn step(&self, state: &HamiltonianState) -> (HamiltonianState, StepDiagnostics) {
        let edges = self.graph.edges();
        let (q_next, p_next) = leapfrog_step(&state.positions, &state.momenta, edges, self.dt);

        let obs = compute_observables(&q_next, &p_next, edges);
        let gamma2 = compute_gamma2(
            obs.kinetic,
            obs.potential,
            obs.noether,
            self.previous_gamma2,
            self.initial_noether,
            self.eps,
        );
        let verdict = self.evaluator.evaluate(&gamma2);

        let new_state = HamiltonianState {
            positions: q_next,
            momenta: p_next,
        };
        let diag = StepDiagnostics { gamma2, verdict };
        (new_state, diag)
    }
}

// ════════════════════════════════════════════════════════════════
// Main engine entry point
// ════════════════════════════════════════════════════════════════

/// Run Hamiltonian (energy-conserving) graph-flow evolution.
///
/// The engine:
/// 1. Owns the iteration loop
/// 2. Calls `leapfrog_step` (solver) each iteration
/// 3. Calls `compute_observables` → `compute_gamma2` (functional) each iteration
/// 4. Delegates classification to `evaluator` (injected trait)
/// 5. Records trajectory + per-step diagnostics
/// 6. Terminates on `max_steps` or `NoetherViolation`
pub fn run_hamiltonian_flow<E: Gamma2Evaluator>(
    graph: &FinitePosetGraph,
    initial_positions: &[f64],
    initial_momenta: &[f64],
    config: &HamiltonianEngineConfig,
    evaluator: &E,
) -> Result<HamiltonianEvolutionResult, String> {
    let n = graph.num_nodes();
    if initial_positions.len() != n || initial_momenta.len() != n {
        return Err(format!(
            "Position/momentum count must match vertex count {}",
            n
        ));
    }

    let graph_id = compute_graph_id(graph);
    let edges = graph.edges();

    let mut q = initial_positions.to_vec();
    let mut p = initial_momenta.to_vec();

    // ── Initial observables ──────────────────────────────────
    let obs0 = compute_observables(&q, &p, edges);
    let h0 = obs0.kinetic + obs0.potential;
    let initial_noether = obs0.noether;

    let mut trajectory = Vec::with_capacity(config.max_steps + 1);
    trajectory.push(make_snapshot(graph_id, &q, &p, &obs0, 0));

    let mut diagnostics = Vec::with_capacity(config.max_steps);
    let mut max_noether_drift = 0.0_f64;
    let mut previous_gamma2: Option<f64> = None;
    let mut termination = TerminationReason::MaxSteps;

    for step in 1..=config.max_steps {
        // ── Solver ────────────────────────────────────────────
        let (q_new, p_new) = leapfrog_step(&q, &p, edges, config.dt);
        q = q_new;
        p = p_new;

        // ── Functional: observables → Γ₂ ─────────────────────
        let obs = compute_observables(&q, &p, edges);
        let gamma2 = compute_gamma2(
            obs.kinetic,
            obs.potential,
            obs.noether,
            previous_gamma2,
            Some(initial_noether),
            config.gamma2_eps,
        );

        let noether_drift = gamma2.noether_drift.unwrap_or(0.0);
        if noether_drift > max_noether_drift {
            max_noether_drift = noether_drift;
        }

        // ── Evaluator (injected) ─────────────────────────────
        let verdict = evaluator.evaluate(&gamma2);

        previous_gamma2 = Some(gamma2.gamma2);
        diagnostics.push(StepDiagnostics {
            gamma2,
            verdict: verdict.clone(),
        });

        // ── Snapshot ─────────────────────────────────────────
        trajectory.push(make_snapshot(graph_id, &q, &p, &obs, step));

        // ── Termination check ────────────────────────────────
        if verdict == Gamma2Verdict::NoetherViolation {
            termination = TerminationReason::NoetherViolation { step };
            break;
        }
    }

    let h_final = {
        let last = trajectory.last().unwrap();
        last.kinetic_energy + last.potential_energy
    };
    let relative_drift = if h0.abs() > 1e-15 {
        (h_final - h0).abs() / h0.abs()
    } else {
        (h_final - h0).abs()
    };

    Ok(HamiltonianEvolutionResult {
        graph: graph.clone(),
        graph_id,
        trajectory,
        diagnostics,
        relative_energy_drift: relative_drift,
        max_noether_drift,
        termination,
    })
}

// ════════════════════════════════════════════════════════════════
// Internal helpers
// ════════════════════════════════════════════════════════════════

fn make_snapshot(
    graph_id: u64,
    positions: &[f64],
    momenta: &[f64],
    obs: &HamiltonianObservables,
    timestep: usize,
) -> EngineSnapshot {
    EngineSnapshot {
        graph_id,
        positions: positions.to_vec(),
        momenta: momenta.to_vec(),
        kinetic_energy: obs.kinetic,
        potential_energy: obs.potential,
        hamiltonian: obs.kinetic + obs.potential,
        noether_momentum: obs.noether,
        timestep,
    }
}

/// Stable hash of graph topology for identity tracking.
fn compute_graph_id(graph: &FinitePosetGraph) -> u64 {
    use std::collections::hash_map::DefaultHasher;
    use std::hash::{Hash, Hasher};
    let mut hasher = DefaultHasher::new();
    graph.edges().hash(&mut hasher);
    graph.num_nodes().hash(&mut hasher);
    hasher.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn chain_graph() -> FinitePosetGraph {
        FinitePosetGraph::from_pairs(&[(0, 1), (1, 2), (2, 3)])
    }

    fn diamond_graph() -> FinitePosetGraph {
        FinitePosetGraph::from_pairs(&[(0, 1), (0, 2), (1, 3), (2, 3)])
    }

    fn default_evaluator() -> ThresholdGamma2Evaluator {
        ThresholdGamma2Evaluator::default()
    }

    #[test]
    fn hamiltonian_flow_on_chain() {
        let graph = chain_graph();
        let q = vec![0.0, 1.0, 3.0, 6.0];
        let p = vec![0.0, 0.0, 0.0, 0.0];
        let config = HamiltonianEngineConfig {
            dt: 0.01,
            max_steps: 500,
            ..Default::default()
        };
        let eval = default_evaluator();

        let result = run_hamiltonian_flow(&graph, &q, &p, &config, &eval).unwrap();
        // Energy drift is raw — no `energy_conserved` boolean
        assert!(
            result.relative_energy_drift < 1e-4,
            "Energy must be conserved: drift = {}",
            result.relative_energy_drift
        );
        assert!(
            result.max_noether_drift < 1e-10,
            "Noether momentum must be conserved: max drift = {}",
            result.max_noether_drift
        );
        assert_eq!(result.termination, TerminationReason::MaxSteps);
    }

    #[test]
    fn hamiltonian_flow_on_diamond() {
        let graph = diamond_graph();
        let q = vec![0.0, 2.0, 1.0, 5.0];
        let p = vec![0.5, -0.3, 0.1, -0.3];
        let config = HamiltonianEngineConfig::default();
        let eval = default_evaluator();

        let result = run_hamiltonian_flow(&graph, &q, &p, &config, &eval).unwrap();
        assert!(result.relative_energy_drift < 1e-4);

        // Graph stored once, not per-snapshot
        assert_eq!(result.graph.num_nodes(), 4);
        // Every snapshot references same graph_id
        for snap in &result.trajectory {
            assert_eq!(snap.graph_id, result.graph_id);
        }
    }

    #[test]
    fn hamiltonian_rejects_dimension_mismatch() {
        let graph = chain_graph();
        let eval = default_evaluator();
        let result = run_hamiltonian_flow(
            &graph,
            &[1.0, 2.0],
            &[0.0, 0.0, 0.0, 0.0],
            &HamiltonianEngineConfig::default(),
            &eval,
        );
        assert!(result.is_err());
    }

    #[test]
    fn kinetic_potential_energy_exchange() {
        let graph = chain_graph();
        let q = vec![0.0, 1.0, 3.0, 6.0]; // V > 0
        let p = vec![0.0, 0.0, 0.0, 0.0]; // T = 0
        let config = HamiltonianEngineConfig {
            max_steps: 200,
            ..Default::default()
        };
        let eval = default_evaluator();

        let result = run_hamiltonian_flow(&graph, &q, &p, &config, &eval).unwrap();

        // After some steps, kinetic energy should be nonzero.
        let mid = result.trajectory.len() / 2;
        let t_mid = result.trajectory[mid].kinetic_energy;
        assert!(t_mid > 1e-6, "Energy must flow from V to T: T_mid = {t_mid}");
    }

    #[test]
    fn per_step_diagnostics_are_recorded() {
        let graph = chain_graph();
        let q = vec![0.0, 1.0, 3.0, 6.0];
        let p = vec![0.0, 0.0, 0.0, 0.0];
        let config = HamiltonianEngineConfig {
            max_steps: 50,
            ..Default::default()
        };
        let eval = default_evaluator();

        let result = run_hamiltonian_flow(&graph, &q, &p, &config, &eval).unwrap();

        // One diagnostic per step (not for t=0)
        assert_eq!(result.diagnostics.len(), 50);
        // trajectory includes t=0
        assert_eq!(result.trajectory.len(), 51);
    }

    #[test]
    fn custom_evaluator_is_respected() {
        /// Always returns NoetherViolation after first step.
        struct AlwaysViolation;
        impl Gamma2Evaluator for AlwaysViolation {
            fn evaluate(&self, _: &Gamma2Metrics) -> Gamma2Verdict {
                Gamma2Verdict::NoetherViolation
            }
        }

        let graph = chain_graph();
        let q = vec![0.0, 1.0, 3.0, 6.0];
        let p = vec![0.0, 0.0, 0.0, 0.0];
        let config = HamiltonianEngineConfig {
            max_steps: 100,
            ..Default::default()
        };

        let result = run_hamiltonian_flow(&graph, &q, &p, &config, &AlwaysViolation).unwrap();
        // Should terminate at step 1 due to NoetherViolation
        assert_eq!(
            result.termination,
            TerminationReason::NoetherViolation { step: 1 }
        );
        assert_eq!(result.trajectory.len(), 2); // t=0 + t=1
        assert_eq!(result.diagnostics.len(), 1);
    }

    #[test]
    fn final_verdict_is_stable_for_well_behaved_flow() {
        let graph = chain_graph();
        let q = vec![1.0, 1.1, 0.9, 1.0]; // near-flat
        let p = vec![0.01, -0.01, 0.01, -0.01]; // small momenta
        let config = HamiltonianEngineConfig {
            max_steps: 100,
            ..Default::default()
        };
        let eval = default_evaluator();

        let result = run_hamiltonian_flow(&graph, &q, &p, &config, &eval).unwrap();
        // Near-equilibrium flow should be stable at the last step
        let last_diag = result.diagnostics.last().unwrap();
        assert_eq!(last_diag.verdict, Gamma2Verdict::Stable);
    }

    #[test]
    fn engine_step_trait_produces_consistent_output() {
        let graph = chain_graph();
        let eval = default_evaluator();
        let engine = HamiltonianStepEngine {
            graph: &graph,
            dt: 0.01,
            eps: 1e-12,
            evaluator: &eval,
            initial_noether: None,
            previous_gamma2: None,
        };

        let state = HamiltonianState {
            positions: vec![0.0, 1.0, 3.0, 6.0],
            momenta: vec![0.0, 0.0, 0.0, 0.0],
        };

        let (next_state, diag) = engine.step(&state);
        // State must have changed (potentials had gradient)
        assert_ne!(next_state.positions, state.positions);
        // Γ₂ should be high (pure potential → oscillatory)
        assert!(diag.gamma2.gamma2 > 0.5);
    }
}
