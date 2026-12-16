//! Quantum-Kaggle Bridge — Dual analysis combining topological (ℓ¹ Hodge)
//! and quantum (density trajectory) diagnostics on reasoning traces.
//!
//! This module connects the KaggleSolver's structural obstruction analysis
//! with the QuantumDensityEngine's trajectory dynamics, providing a unified
//! diagnostic output for Kaggle competition reasoning evaluation.

use crate::obstruction_engine::engines::cot_diagnostic_dashboard_engine::CoTDiagnosticDashboard;
use crate::obstruction_engine::engines::kaggle_engine::{
    KaggleSolver, KaggleSolverError, KaggleSolverOutput,
};
use crate::obstruction_engine::engines::quantum_density_engine::QuantumDensityEngine;
use crate::obstruction_engine::types::quip::quantum_types::DensityMatrix;
use crate::obstruction_engine::types::trace_step::{TraceDependency, TraceStep};

/// Combined output from both the topological and quantum trajectory analyses.
#[derive(Debug)]
pub struct DualAnalysisOutput {
    /// ℓ¹ Hodge decomposition result (topological obstruction)
    pub hodge: KaggleSolverOutput,
    /// Quantum trajectory metrics across all reasoning steps
    pub dashboard: CoTDiagnosticDashboard,
    /// Step indices flagged as anomalous by the quantum trajectory
    pub anomalies: Vec<usize>,
    /// Combined anomaly score [0, 1]
    pub combined_score: f64,
}

/// Bridge engine that runs both topological and quantum analyses in parallel.
pub struct QuantumKaggleBridge {
    kaggle_solver: KaggleSolver,
    /// Default latent dimension for density matrices
    latent_dim: usize,
    /// Top-k semantic directions for sparse state construction
    top_k: usize,
    /// Fidelity threshold below which a step is flagged
    fidelity_floor: f64,
    /// Entropy threshold above which a step is flagged
    entropy_ceiling: f64,
}

impl QuantumKaggleBridge {
    pub fn new() -> Self {
        Self {
            kaggle_solver: KaggleSolver::new(),
            latent_dim: 64,
            top_k: 16,
            fidelity_floor: 0.3,
            entropy_ceiling: 2.0,
        }
    }

    pub fn with_latent_dim(mut self, dim: usize) -> Self {
        self.latent_dim = dim;
        self
    }

    pub fn with_top_k(mut self, k: usize) -> Self {
        self.top_k = k;
        self
    }

    pub fn with_anomaly_thresholds(mut self, fidelity_floor: f64, entropy_ceiling: f64) -> Self {
        self.fidelity_floor = fidelity_floor;
        self.entropy_ceiling = entropy_ceiling;
        self
    }

    /// Convert TraceStep embeddings into a sequence of density matrices.
    /// Each step's value is treated as a 1D embedding projected via √softmax.
    pub fn steps_to_density_trajectory(&self, steps: &[TraceStep]) -> Vec<DensityMatrix> {
        steps
            .iter()
            .filter_map(|step| {
                // Use the step's value as a simple 1D embedding signal.
                // In production, this would be replaced by a proper LLM embedding vector.
                let embedding = vec![step.score(); self.latent_dim];
                QuantumDensityEngine::from_prompt_embedding(&embedding, self.top_k)
            })
            .collect()
    }

    /// Run dual analysis: topological Hodge + quantum trajectory.
    pub fn dual_analysis(
        &self,
        steps: &[TraceStep],
        deps: &[TraceDependency],
    ) -> Result<DualAnalysisOutput, KaggleSolverError> {
        // 1. Topological analysis (ℓ¹ Hodge decomposition)
        let hodge = self.kaggle_solver.solve(steps, deps)?;

        // 2. Quantum trajectory analysis
        let density_trajectory = self.steps_to_density_trajectory(steps);
        let mut dashboard = CoTDiagnosticDashboard::new();

        if let Some(prompt_dm) = density_trajectory.first() {
            for (i, dm) in density_trajectory.iter().enumerate() {
                let prev = if i > 0 {
                    Some(&density_trajectory[i - 1])
                } else {
                    None
                };
                dashboard.log_step(dm, prev, prompt_dm);
            }
        }

        // 3. Detect anomalies from quantum trajectory
        let anomalies = dashboard.detect_anomalies(self.fidelity_floor, self.entropy_ceiling);

        // 4. Combined score: weight both analyses
        let topo_score = hodge.phi.min(1.0); // topological obstruction magnitude
        let traj_score = dashboard.trajectory_anomaly_score();
        let combined_score = (topo_score * 0.6 + traj_score * 0.4).clamp(0.0, 1.0);

        Ok(DualAnalysisOutput {
            hodge,
            dashboard,
            anomalies,
            combined_score,
        })
    }
}
