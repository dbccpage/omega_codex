// ═══════════════════════════════════════════════════════════════════
// Flux Tube Witness
// ═══════════════════════════════════════════════════════════════════
//
// Named diagnostic wrapper over the L1 obstruction data.
//
// A flux tube is a structural witness: the harmonic h₁ concentrates
// on the critical graph edges. This struct packages that fact for
// diagnostic reporting.
//
// ⚠️ DIAGNOSTIC ONLY.
// MUST NOT be used for acceptance, ranking, reward, or descent.

use crate::obstruction_engine::algebra::homological::critical_graph::{
    extract_critical_graph, CriticalGraph,
};

/// Diagnostic witness: the harmonic obstruction concentrated on its
/// critical graph.
///
/// MUST NOT be used for candidate acceptance, ranking, or descent.
/// Descent is governed ONLY by Φ₁ and Ξ.
#[derive(Debug, Clone)]
pub struct FluxTubeWitness {
    /// The irreducible harmonic representative h₁.
    pub h1: Vec<f64>,
    /// The critical graph: support(h₁) ∪ saturated_dual(φ*).
    pub critical_graph: CriticalGraph,
    /// Φ₁ = ‖h₁‖₁.
    pub phi1: f64,
}

impl FluxTubeWitness {
    /// Construct from solved obstruction data.
    ///
    /// Diagnostic only. Does not evaluate, score, or rank.
    pub fn from_witness_data(h1: &[f64], dual_phi: &[f64], eps: f64) -> Self {
        let critical_graph = extract_critical_graph(h1, dual_phi, eps);
        let phi1: f64 = h1.iter().map(|x| x.abs()).sum();
        Self {
            h1: h1.to_vec(),
            critical_graph,
            phi1,
        }
    }
}

// ═══════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flux_tube_from_zero_h1() {
        let h1 = vec![0.0, 0.0, 0.0];
        let dual = vec![0.0, 0.0, 0.0];
        let ft = FluxTubeWitness::from_witness_data(&h1, &dual, 1e-10);
        assert!(ft.phi1 < 1e-15);
        assert!(ft.critical_graph.primal_support_edges.is_empty());
    }

    #[test]
    fn flux_tube_captures_localization() {
        let h1 = vec![0.0, 2.0, 0.0, -1.0];
        let dual = vec![1.0, -1.0, 0.0, 1.0];
        let ft = FluxTubeWitness::from_witness_data(&h1, &dual, 1e-10);
        assert!((ft.phi1 - 3.0).abs() < 1e-12);
        assert_eq!(ft.critical_graph.primal_support_edges, vec![1, 3]);
    }
}
