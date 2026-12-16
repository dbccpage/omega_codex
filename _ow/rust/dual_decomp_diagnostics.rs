// ═══════════════════════════════════════════════════════════════════
// Dual Decomposition Diagnostics
// ═══════════════════════════════════════════════════════════════════

/// Rich diagnostics from the decomposition solve.
#[derive(Debug, Clone)]
pub struct DualDecompDiagnostics {
    /// Number of outer iterations executed.
    pub iterations: usize,
    /// Consensus violation per iteration (L2 disagreement on shared vertices).
    pub consensus_violations: Vec<f64>,
    /// Number of local subproblem solves.
    pub subproblem_solves: usize,
    /// Number of shared vertices.
    pub shared_vertex_count: usize,
    /// Number of subdomains.
    pub subdomain_count: usize,
    /// True if the consensus violation dropped below tolerance.
    pub converged: bool,
}
