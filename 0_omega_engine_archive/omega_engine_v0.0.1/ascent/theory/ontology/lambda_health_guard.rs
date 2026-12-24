// --- yaml
// title: l000_guard
// file_name: guard.rs
// file_location: ~/anomalon_kernel/omega_core/src/ascent/lambdas/l000/guard.rs
// status: Coal
// invariance_level: Tier 0
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

//! # L000 — Guard Faculty Types
//!
//! Types produced by the Guard faculty of Pontius Pilate.
//! Structural health, audit results, and cohomological diagnostics.
//! These are the *output* types — the values the Guard generates.

use serde::{Deserialize, Serialize};

use super::lambda_hunter::{KolmogorovMetrics, MissingLambda, OrphanLambda};
use crate::ascent::theory::metas::meta_12::dgla_audit::DglaAuditResult;

// ============================================================================
// LambdaHealth — per-Lambda structural health
// ============================================================================

/// Health status of a single Lambda in the Ascent Tower.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LambdaHealth {
    pub id: String,
    pub numeric_id: u32,
    pub file_count: usize,
    pub total_loc: usize,
    pub test_count: usize,
    pub stub_count: usize,
    pub has_yaml_header: bool,
    pub is_registered: bool,
    /// Categorical markers found: impl Functor, impl Monad, etc.
    pub categorical_markers: Vec<String>,
    pub issues: Vec<String>,
}

impl LambdaHealth {
    pub fn is_healthy(&self) -> bool {
        self.stub_count == 0 && self.test_count > 0 && self.is_registered && self.issues.is_empty()
    }

    pub fn test_density(&self) -> f64 {
        if self.total_loc == 0 {
            return 0.0;
        }
        (self.test_count as f64 / self.total_loc as f64) * 100.0
    }
}

// ============================================================================
// TowerHealth — RG Stability Dashboard
// ============================================================================

/// Instrumentation for the Ascent Tower's structural stability.
/// Treating the Tower as a Renormalization Group (RG) flow over theory space.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TowerHealth {
    /// ℓ¹ coboundary residual: ε_δ = |δf|_1 (core SOT invariant)
    pub coboundary_residual: f64,
    /// Scale-independent entropy: H = log(|E| + 1)
    pub tower_entropy: f64,
    /// Longest depth path in the execution graph (DFS)
    pub max_dependency_depth: usize,
    /// Loop transformation topological drift: H_loop = |x_f - x_i|
    pub holonomy_drift: f64,
    /// Invocation ratio of derived lambdas vs generators: R = derived / generators
    pub generator_compression_ratio: f64,
    /// Speed of stabilization: C = |state_t+1 - state_t|
    pub convergence_rate: f64,
    /// Global Lambda activity ratio
    pub overall_lambda_utilization: f64,
}

// ============================================================================
// TowerAuditResult — the full Pontius Pilate audit
// ============================================================================

/// Complete Pontius Pilate audit of the UROS Ascent Tower.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct TowerAuditResult {
    // -- Guard --
    pub lambdas: Vec<LambdaHealth>,
    pub total_lambdas: usize,
    pub total_files: usize,
    pub total_loc: usize,
    pub total_tests: usize,
    pub total_stubs: usize,
    pub healthy_count: usize,
    pub unhealthy_count: usize,
    pub dead_count: usize,
    pub health_score: f64,

    // -- Guard: H^1 Cohomological Diagnostic --
    pub h1_diagnostic: Option<H1CohomologyDiagnostic>,

    // -- Guard: DGLA Enforcement --
    pub dgla_audit: Option<DglaAuditResult>,

    // -- Hunter --
    pub missing_lambdas: Vec<MissingLambda>,
    pub orphan_lambdas: Vec<OrphanLambda>,

    // -- Builder (Kolmogorov) --
    pub kolmogorov: KolmogorovMetrics,

    // -- Verdict --
    pub verdict: String,

    // -- Drift --
    pub drift: Vec<super::lambda_hunter::RegistryDrift>,

    // -- RG Stability Dashboard --
    pub stability_gauges: Option<TowerHealth>,
}

/// H^1 cohomological diagnostic from the coend_sign engine.
///
/// Treats the inter-Lambda dependency graph as a lattice and runs
/// `analyze_coend_obstruction` to detect sign-like inconsistencies.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct H1CohomologyDiagnostic {
    /// Dimension of H^1(G; Z_2) — number of independent sign cycles.
    pub h1_dimension: usize,
    /// Whether the tower is "stoquastic" (no sign contradictions).
    pub is_stoquastic: bool,
    /// Number of sign-inconsistent dependency cycles detected.
    pub n_sign_cycles: usize,
    /// Stabilizer entropy: how much of the sign structure is gauge-removable.
    pub stabilizer_entropy: f64,
    /// Classification: "Stoquastic", "GaugeRemovable", or "TopologicallyIrreducible"
    pub classification: String,
}
