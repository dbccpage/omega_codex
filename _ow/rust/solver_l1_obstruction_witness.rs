// ═══════════════════════════════════════════════════════════════════
// L1 Obstruction Witness
// ═══════════════════════════════════════════════════════════════════
//
// Certified witness object for the L1 Hodge decomposition.
//
//   (P, τ) → solve f* = argmin ‖d₀f − τ‖₁
//           → h₁ = τ − d₀f*
//           → Φ₁ = ‖h₁‖₁
//           → dual φ*: d₀ᵀφ = 0, ‖φ‖∞ ≤ 1, ⟨φ,τ⟩ = ⟨φ,h₁⟩ = Φ₁
//
// Construction is fallible: `try_from_core` verifies the dual certificate.
// The struct is the single source of truth ONLY because the constructor
// enforces all invariants. Without certificate verification, the name
// would need to be `UncertifiedL1ObstructionWitness`.
//
// Everything else (CriticalGraph, FluxTubeWitness) derives from it.
//
// MUST NOT contain acceptance logic, scoring, or ranking.

use crate::obstruction_engine::solvers::solver_hodge_primal_dual_decomp::solve_l1_hodge;
use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;
use crate::obstruction_engine::types::hodge_structs::L1HodgeCoreOutput;

#[derive(Debug, Clone, PartialEq)]
pub enum CertificationLevel {
    Numerical { epsilon: f64 },
}

/// The canonical certified L1 obstruction witness.
///
/// Computed from `solve_l1_hodge` and verified at construction time. The
/// input edge cochain is treated as target data `tau ∈ C¹(G, R)`, while the
/// graph coboundary remains the linear operator `d₀ = B`.
///
/// The constructor `try_from_core` checks:
///   1. d₀ᵀφ = 0   (divergence-free)
///   2. ‖φ‖∞ ≤ 1   (dual feasibility)
///   3. ⟨φ,h₁⟩ = Φ₁ (residual saturation)
///   4. ⟨φ,tau⟩ = Φ₁ (cycle-space dual certificate)
///
/// The tolerance used for certification is recorded in `certification`
/// so that downstream consumers know the precision guarantee.
///
/// If any check fails, construction returns `Err`.
#[derive(Debug, Clone)]
pub struct L1ObstructionWitness {
    /// Target 1-cochain data: tau ∈ C¹(G, R).
    pub tau: Vec<f64>,
    /// Vertex potential: f* = argmin ‖d₀f − tau‖₁
    pub f_star: Vec<f64>,
    /// Exact component: d₀f* = B f*
    pub exact: Vec<f64>,
    /// Irreducible harmonic representative: h₁ = tau − d₀f*
    pub h1: Vec<f64>,
    /// L1 obstruction norm: Φ₁ = ‖h₁‖₁
    pub phi1: f64,
    /// Dual LP certificate: d₀ᵀφ = 0, ‖φ‖∞ ≤ 1, ⟨φ,tau⟩ = Φ₁
    pub dual_phi: Vec<f64>,
    /// Pairing ⟨φ,tau⟩, the bounded cycle-space witness value.
    pub dual_tau_value: f64,
    /// Pairing ⟨φ,h₁⟩, equal to `dual_tau_value` because d₀ᵀφ = 0.
    pub dual_h1_value: f64,
    /// How the dual certificate was verified.
    pub certification: CertificationLevel,
}

/// Default tolerance for numerical certification.
const DEFAULT_EPSILON: f64 = 1e-9;

impl L1ObstructionWitness {
    /// Construct from an already-computed `L1HodgeCoreOutput`, verifying
    /// the dual certificate against the graph structure.
    ///
    /// Returns `Err` if the dual witness fails any of:
    ///   - dimension match with h₁
    ///   - ‖φ‖∞ ≤ 1 + ε
    ///   - d₀ᵀφ ≈ 0 within ε
    ///   - ⟨φ,h₁⟩ ≈ Φ₁ within ε
    ///
    /// The tolerance ε is recorded in the witness as `CertificationLevel::Numerical`.
    pub fn try_from_core(
        graph: &FinitePosetGraph,
        core: &L1HodgeCoreOutput,
    ) -> Result<Self, String> {
        Self::try_from_core_with_epsilon(graph, core, DEFAULT_EPSILON)
    }

    /// Construct with an explicit tolerance.
    pub fn try_from_core_with_epsilon(
        graph: &FinitePosetGraph,
        core: &L1HodgeCoreOutput,
        epsilon: f64,
    ) -> Result<Self, String> {
        let phi1: f64 = core.delta_irr.iter().map(|x| x.abs()).sum();

        let phi = &core.dual_witness;
        let h1 = &core.delta_irr;
        let exact = &core.delta_exact;

        if h1.len() != graph.num_edges() {
            return Err(format!(
                "h1 length ({}) does not match graph edge count ({})",
                h1.len(),
                graph.num_edges()
            ));
        }

        if exact.len() != h1.len() {
            return Err(format!(
                "exact length ({}) does not match h1 length ({})",
                exact.len(),
                h1.len()
            ));
        }

        let tau: Vec<f64> = exact
            .iter()
            .zip(h1.iter())
            .map(|(exact_value, h1_value)| exact_value + h1_value)
            .collect();

        // Dimension check
        if phi.len() != h1.len() {
            return Err(format!(
                "dual_phi length ({}) does not match h1 length ({})",
                phi.len(),
                h1.len()
            ));
        }

        // ‖φ‖∞ ≤ 1 + ε
        if phi.iter().any(|x| x.abs() > 1.0 + epsilon) {
            return Err(format!(
                "dual witness violates ||phi||_∞ ≤ 1 (epsilon={})",
                epsilon
            ));
        }

        // d₀ᵀφ ≈ 0 within ε
        let num_verts = graph.num_nodes();
        let mut div = vec![0.0; num_verts];
        for (e, &(u, v)) in graph.edges().iter().enumerate() {
            div[u] -= phi[e];
            div[v] += phi[e];
        }

        if div.iter().any(|x| x.abs() > epsilon) {
            return Err(format!(
                "dual witness violates d0^T phi = 0 (epsilon={})",
                epsilon
            ));
        }

        // ⟨φ,h₁⟩ ≈ Φ₁ within ε
        let residual_pairing: f64 = phi.iter().zip(h1.iter()).map(|(p, h)| p * h).sum();

        if (residual_pairing - phi1).abs() > epsilon {
            return Err(format!(
                "dual witness does not certify <phi,h1> = Phi1: pairing={}, Phi1={}, epsilon={}",
                residual_pairing, phi1, epsilon
            ));
        }

        // ⟨φ,tau⟩ ≈ Φ₁ within ε. This is the cycle-space dual identity:
        // Φ₁(tau) = max_{d₀ᵀφ=0, ||φ||∞≤1} ⟨φ,tau⟩.
        let target_pairing: f64 = phi.iter().zip(tau.iter()).map(|(p, t)| p * t).sum();

        if (target_pairing - phi1).abs() > epsilon {
            return Err(format!(
                "dual witness does not certify <phi,tau> = Phi1: pairing={}, Phi1={}, epsilon={}",
                target_pairing, phi1, epsilon
            ));
        }

        Ok(Self {
            tau,
            f_star: core.f_star.clone(),
            exact: exact.to_vec(),
            h1: h1.clone(),
            phi1,
            dual_phi: phi.clone(),
            dual_tau_value: target_pairing,
            dual_h1_value: residual_pairing,
            certification: CertificationLevel::Numerical { epsilon },
        })
    }
}

/// Compute the certified L1 obstruction witness for target data `tau`.
///
/// This is the entry point of the witness pipeline:
///   tau on (P, edges) → L1ObstructionWitness
///
/// Returns `Err` if the solver fails or the dual certificate is invalid.
pub fn compute_l1_obstruction_witness(
    graph: &FinitePosetGraph,
    tau: &[f64],
) -> Result<L1ObstructionWitness, String> {
    let core =
        solve_l1_hodge(graph, tau).map_err(|e| format!("L1 obstruction solver failed: {:?}", e))?;

    L1ObstructionWitness::try_from_core(graph, &core)
}

// ═══════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════

#[cfg(test)]
mod tests {
    use super::*;
    use crate::obstruction_engine::types::finite_poset_graph::FinitePosetGraph;

    fn make_path_graph(n: usize) -> FinitePosetGraph {
        let edges: Vec<(usize, usize)> = (0..n - 1).map(|i| (i, i + 1)).collect();
        FinitePosetGraph::from_pairs(&edges)
    }

    fn make_cycle_graph(n: usize) -> FinitePosetGraph {
        let mut edges: Vec<(usize, usize)> = (0..n - 1).map(|i| (i, i + 1)).collect();
        edges.push((n - 1, 0));
        FinitePosetGraph::from_pairs(&edges)
    }

    #[test]
    fn tree_witness_has_certified_zero_phi() {
        let g = make_path_graph(5);
        let tau = vec![1.0, -1.0, 0.5, 0.3];
        let w = compute_l1_obstruction_witness(&g, &tau).unwrap();

        // Certified zero via dual saturation: ⟨φ,h₁⟩ ≈ 0 implies Φ₁ ≈ 0
        let pairing: f64 = w.dual_phi.iter().zip(w.h1.iter()).map(|(p, h)| p * h).sum();
        let eps = match w.certification {
            CertificationLevel::Numerical { epsilon } => epsilon,
        };
        assert!(
            pairing.abs() < eps,
            "Dual saturation pairing should certify zero, got {}",
            pairing
        );
        assert_eq!(w.h1.len(), tau.len());
        assert_eq!(w.dual_phi.len(), tau.len());
    }

    #[test]
    fn cycle_with_circulation_has_nonzero_phi() {
        let g = make_cycle_graph(4);
        let tau = vec![1.0, 1.0, 1.0, 1.0];
        let w = compute_l1_obstruction_witness(&g, &tau).unwrap();
        assert!(
            w.phi1 > 0.1,
            "Cycle with circulation should have Φ₁ > 0, got {}",
            w.phi1
        );
    }

    #[test]
    fn witness_from_core_matches() {
        let g = make_cycle_graph(3);
        let tau = vec![1.0, 1.0, 1.0];
        let core = solve_l1_hodge(&g, &tau).unwrap();
        let w = L1ObstructionWitness::try_from_core(&g, &core).unwrap();
        let expected_phi: f64 = core.delta_irr.iter().map(|x| x.abs()).sum();
        assert!((w.phi1 - expected_phi).abs() < 1e-12);
        for (actual, expected) in w.tau.iter().zip(tau.iter()) {
            assert!(
                (actual - expected).abs() < 1e-8,
                "reconstructed tau {} != input tau {}",
                actual,
                expected
            );
        }
    }

    #[test]
    fn dual_certificate_saturates_phi1() {
        let g = make_cycle_graph(4);
        let tau = vec![1.0, 1.0, 1.0, 1.0];

        let w = compute_l1_obstruction_witness(&g, &tau).unwrap();

        let pairing: f64 = w.dual_phi.iter().zip(w.h1.iter()).map(|(p, h)| p * h).sum();

        assert!(
            (pairing - w.phi1).abs() < 1e-8,
            "<phi,h1>={} != Phi1={}",
            pairing,
            w.phi1
        );

        let target_pairing: f64 = w
            .dual_phi
            .iter()
            .zip(w.tau.iter())
            .map(|(p, t)| p * t)
            .sum();

        assert!(
            (target_pairing - w.phi1).abs() < 1e-8,
            "<phi,tau>={} != Phi1={}",
            target_pairing,
            w.phi1
        );
        assert!((w.dual_tau_value - target_pairing).abs() < 1e-12);
    }

    #[test]
    fn target_cochain_decomposes_as_exact_plus_obstruction() {
        let g = make_cycle_graph(4);
        let tau = vec![1.0, 2.0, 3.0, 4.0];

        let w = compute_l1_obstruction_witness(&g, &tau).unwrap();

        for edge in 0..tau.len() {
            let reconstructed = w.exact[edge] + w.h1[edge];
            assert!(
                (reconstructed - tau[edge]).abs() < 1e-8,
                "edge {}: exact + h1 = {}, tau = {}",
                edge,
                reconstructed,
                tau[edge]
            );
        }

        assert!(
            (w.dual_tau_value - w.phi1).abs() < 1e-8,
            "cycle-space dual value {} must certify Phi1 {}",
            w.dual_tau_value,
            w.phi1
        );
    }

    #[test]
    fn dual_certificate_is_feasible() {
        let g = make_cycle_graph(4);
        let tau = vec![1.0, 1.0, 1.0, 1.0];

        let w = compute_l1_obstruction_witness(&g, &tau).unwrap();

        // ‖φ‖∞ ≤ 1
        assert!(
            w.dual_phi.iter().all(|p| p.abs() <= 1.0 + 1e-9),
            "Dual witness violates ||phi||_∞ ≤ 1"
        );

        // d₀ᵀφ = 0
        let mut div = vec![0.0; g.num_nodes()];
        for (e, &(u, v)) in g.edges().iter().enumerate() {
            div[u] -= w.dual_phi[e];
            div[v] += w.dual_phi[e];
        }

        assert!(
            div.iter().all(|x| x.abs() < 1e-9),
            "Dual witness violates d0^T phi = 0, divergence = {:?}",
            div
        );
    }

    #[test]
    fn certification_level_is_surfaced() {
        let g = make_cycle_graph(3);
        let tau = vec![1.0, 1.0, 1.0];
        let w = compute_l1_obstruction_witness(&g, &tau).unwrap();
        match w.certification {
            CertificationLevel::Numerical { epsilon } => {
                assert!(epsilon > 0.0, "epsilon must be positive");
                assert!(epsilon < 1e-6, "default epsilon should be tight");
            }
        }
    }
}
