// ═══════════════════════════════════════════════════════════════════
// Critical Graph Extraction
// ═══════════════════════════════════════════════════════════════════
//
// Algebraic support extraction from the L1 Hodge decomposition.
//
//   CriticalGraph = support(h₁) ∪ saturated_dual(φ*)
//
// Where:
//   support(h₁) = { e : |h₁(e)| > ε }
//   saturated_dual(φ*) = { e : ||φ*(e)| − 1| ≤ ε }
//
// This is diagnostic/algebraic, NOT evaluation.
// MUST NOT be used for acceptance, ranking, scoring, or descent.

/// The critical graph: edges where the L1 obstruction concentrates.
///
/// Defined as `support(h₁) ∪ saturated_dual(φ*)`.
/// LP-minimal representatives may not be unique, so the critical
/// graph is a witness property, not a canonical invariant.
#[derive(Debug, Clone)]
pub struct CriticalGraph {
    /// Edges where |h₁(e)| > ε (primal support of the harmonic).
    pub primal_support_edges: Vec<usize>,
    /// Edges where |φ*(e)| ≈ 1 (dual certificate saturated).
    pub dual_saturated_edges: Vec<usize>,
}

/// Extract the critical graph from a solved L1 obstruction witness.
///
/// This is pure algebraic support extraction.
/// Does not score, rank, accept, or make descent decisions.
pub fn extract_critical_graph(h1: &[f64], dual_phi: &[f64], eps: f64) -> CriticalGraph {
    let primal_support_edges = h1
        .iter()
        .enumerate()
        .filter_map(|(i, x)| (x.abs() > eps).then_some(i))
        .collect();

    let dual_saturated_edges = dual_phi
        .iter()
        .enumerate()
        .filter_map(|(i, x)| ((x.abs() - 1.0).abs() <= eps).then_some(i))
        .collect();

    CriticalGraph {
        primal_support_edges,
        dual_saturated_edges,
    }
}

// ═══════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zero_h1_yields_empty_primal_support() {
        let h1 = vec![0.0, 0.0, 0.0];
        let dual = vec![0.5, -0.5, 0.0];
        let cg = extract_critical_graph(&h1, &dual, 1e-10);
        assert!(cg.primal_support_edges.is_empty());
        assert!(cg.dual_saturated_edges.is_empty());
    }

    #[test]
    fn nonzero_h1_yields_correct_support() {
        let h1 = vec![0.0, 1.0, 0.0, -0.5];
        let dual = vec![1.0, -1.0, 0.3, 0.99999999999];
        let cg = extract_critical_graph(&h1, &dual, 1e-8);
        assert_eq!(cg.primal_support_edges, vec![1, 3]);
        assert_eq!(cg.dual_saturated_edges, vec![0, 1, 3]);
    }

    #[test]
    fn eps_boundary_excludes_below() {
        let h1 = vec![1e-9];
        let dual = vec![0.999999999];
        let cg = extract_critical_graph(&h1, &dual, 1e-8);
        assert!(cg.primal_support_edges.is_empty());
        assert_eq!(cg.dual_saturated_edges, vec![0]);
    }
}
