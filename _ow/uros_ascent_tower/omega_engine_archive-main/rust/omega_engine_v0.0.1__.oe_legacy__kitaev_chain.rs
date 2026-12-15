
use serde::{Deserialize, Serialize};

use crate::ascent::lambdas::l035::symmetry_analysis::{Filling, HamiltonianDescriptor};
use crate::ascent::lambdas::l105::fusion::{ising_category, FusionCategory};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct KitaevChainParams {
    pub n_sites: usize,
    pub hopping_t: f64,
    pub pairing_delta: f64,
    pub chemical_potential: f64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum TopologicalPhase {
    Topological,
    Trivial,
    Critical,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct KitaevChainAnalysis {
    pub params: KitaevChainParams,
    pub phase: TopologicalPhase,
    pub bulk_gap: f64,
    pub n_majorana_modes: usize,
    pub winding_number: u8,
    pub correlation_length: f64,
    pub coherence_estimate: f64,
}

pub fn classify_phase(params: &KitaevChainParams) -> TopologicalPhase {
    let mu_abs = params.chemical_potential.abs();
    let critical_mu = 2.0 * params.hopping_t;

    const TOL: f64 = 1e-12;

    if (mu_abs - critical_mu).abs() < TOL {
        TopologicalPhase::Critical
    } else if mu_abs < critical_mu && params.pairing_delta.abs() > TOL {
        TopologicalPhase::Topological
    } else {
        TopologicalPhase::Trivial
    }
}

pub fn compute_bulk_gap(params: &KitaevChainParams) -> f64 {
    let t = params.hopping_t;
    let mu = params.chemical_potential;
    let delta = params.pairing_delta;

    if delta.abs() < 1e-15 {
        (2.0 * t + mu).abs().min((2.0 * t - mu).abs())
    } else {
        let gap_k0 = (2.0 * t + mu).abs();
        let gap_kpi = (2.0 * t - mu).abs();
        let band_gap = gap_k0.min(gap_kpi);

        if band_gap < 1e-15 {
            0.0
        } else {
            band_gap
        }
    }
}

pub fn compute_correlation_length(params: &KitaevChainParams, gap: f64) -> f64 {
    if gap < 1e-15 {
        f64::INFINITY
    } else {
        let v_f = 2.0 * params.hopping_t;
        v_f / gap
    }
}

pub fn analyze_kitaev_chain(params: &KitaevChainParams) -> KitaevChainAnalysis {
    let phase = classify_phase(params);
    let bulk_gap = compute_bulk_gap(params);
    let correlation_length = compute_correlation_length(params, bulk_gap);

    let (n_majorana_modes, winding_number) = match phase {
        TopologicalPhase::Topological => (2, 1),
        TopologicalPhase::Trivial => (0, 0),
        TopologicalPhase::Critical => (0, 0), // gap closes, modes delocalize
    };

    let coherence_estimate = if bulk_gap > 1e-15 {
        1.0 / bulk_gap
    } else {
        0.0 // no coherence at critical point
    };

    KitaevChainAnalysis {
        params: params.clone(),
        phase,
        bulk_gap,
        n_majorana_modes,
        winding_number,
        correlation_length,
        coherence_estimate,
    }
}

pub fn to_fusion_category(analysis: &KitaevChainAnalysis) -> Option<FusionCategory> {
    match analysis.phase {
        TopologicalPhase::Topological => Some(ising_category()),
        _ => None,
    }
}

pub fn to_hamiltonian_descriptor(params: &KitaevChainParams) -> HamiltonianDescriptor {
    let adjacency: Vec<(usize, usize)> = (0..params.n_sites.saturating_sub(1))
        .map(|i| (i, i + 1))
        .collect();

    HamiltonianDescriptor {
        n_sites: params.n_sites,
        adjacency,
        edge_signs: None,             // all-positive hopping
        filling: Filling::HalfFilled, // Kitaev chain at half-filling
        hopping: None,                // uniform t
        interaction_u: -(params.pairing_delta.abs()),
        has_spin_orbit: false,
        name: format!(
            "kitaev_chain_N{}_t{:.2}_d{:.2}_mu{:.2}",
            params.n_sites, params.hopping_t, params.pairing_delta, params.chemical_potential
        ),
    }
}

pub fn chern_simons_partition_function() -> f64 {
    crate::ascent::lambdas::l066::tqft::cs_partition_s3(2)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::omega_engine::omega_engine_symmetry_analysis::HamiltonianSymmetry;

    fn topological_chain() -> KitaevChainParams {
        KitaevChainParams {
            n_sites: 100,
            hopping_t: 1.0,
            pairing_delta: 0.5,
            chemical_potential: 0.0, // sweet spot: μ = 0
        }
    }

    fn trivial_chain() -> KitaevChainParams {
        KitaevChainParams {
            n_sites: 100,
            hopping_t: 1.0,
            pairing_delta: 0.5,
            chemical_potential: 3.0, // |μ| = 3 > 2t = 2
        }
    }

    fn critical_chain() -> KitaevChainParams {
        KitaevChainParams {
            n_sites: 100,
            hopping_t: 1.0,
            pairing_delta: 0.5,
            chemical_potential: 2.0, // |μ| = 2t exactly
        }
    }

    fn csic_delft_chain() -> KitaevChainParams {
        KitaevChainParams {
            n_sites: 2,
            hopping_t: 1.0,
            pairing_delta: 1.0, // Δ = t (sweet spot)
            chemical_potential: 0.0,
        }
    }

    #[test]
    fn test_topological_phase_classification() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        assert_eq!(analysis.phase, TopologicalPhase::Topological);
        assert_eq!(analysis.n_majorana_modes, 2);
        assert_eq!(analysis.winding_number, 1);
    }

    #[test]
    fn test_trivial_phase_classification() {
        let analysis = analyze_kitaev_chain(&trivial_chain());
        assert_eq!(analysis.phase, TopologicalPhase::Trivial);
        assert_eq!(analysis.n_majorana_modes, 0);
        assert_eq!(analysis.winding_number, 0);
    }

    #[test]
    fn test_critical_point() {
        let analysis = analyze_kitaev_chain(&critical_chain());
        assert_eq!(analysis.phase, TopologicalPhase::Critical);
        assert!(
            analysis.bulk_gap < 1e-10,
            "Gap must close at critical point"
        );
    }

    #[test]
    fn test_topological_has_bulk_gap() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        assert!(analysis.bulk_gap > 0.0, "Topological phase must be gapped");
    }

    #[test]
    fn test_correlation_length_finite_in_topological() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        assert!(analysis.correlation_length.is_finite());
        assert!(analysis.correlation_length > 0.0);
    }

    #[test]
    fn test_correlation_length_diverges_at_critical() {
        let analysis = analyze_kitaev_chain(&critical_chain());
        assert!(analysis.correlation_length.is_infinite());
    }

    #[test]
    fn test_fusion_category_bridge_topological() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        let cat = to_fusion_category(&analysis);
        assert!(cat.is_some(), "Topological chain must yield Ising MTC");
        let cat = cat.unwrap();
        assert_eq!(cat.name, "Ising");
        assert_eq!(cat.rules.rank(), 3); // {1, ψ, σ}
        assert!(cat.is_modular());
    }

    #[test]
    fn test_fusion_category_bridge_trivial() {
        let analysis = analyze_kitaev_chain(&trivial_chain());
        assert!(to_fusion_category(&analysis).is_none());
    }

    #[test]
    fn test_hamiltonian_descriptor_bridge() {
        let params = topological_chain();
        let desc = to_hamiltonian_descriptor(&params);
        assert_eq!(desc.n_sites, 100);
        assert_eq!(desc.adjacency.len(), 99); // chain has N-1 edges
        assert!(desc.interaction_u < 0.0, "Effective U must be attractive");
    }

    #[test]
    fn test_hamiltonian_descriptor_triggers_majorana_positivity() {
        use crate::ascent::lambdas::l035::symmetry_analysis::analyze_symmetries;

        let params = topological_chain();
        let desc = to_hamiltonian_descriptor(&params);
        let verdict = analyze_symmetries(&desc);

        assert!(
            verdict.is_sign_free,
            "Kitaev chain must be sign-free via Majorana positivity"
        );
        assert!(
            verdict
                .symmetries
                .contains(&HamiltonianSymmetry::MajoranaPositivity),
            "Must detect Majorana positivity symmetry"
        );
    }

    #[test]
    fn test_chern_simons_ising_level() {
        let z = chern_simons_partition_function();
        assert!((z - 0.5).abs() < 1e-10);
    }

    #[test]
    fn test_csic_delft_minimal_chain() {
        let analysis = analyze_kitaev_chain(&csic_delft_chain());
        assert_eq!(analysis.phase, TopologicalPhase::Topological);
        assert_eq!(analysis.n_majorana_modes, 2);
        assert_eq!(analysis.params.n_sites, 2);
    }

    #[test]
    fn test_sweet_spot_mu_zero_delta_equals_t() {
        let params = KitaevChainParams {
            n_sites: 10,
            hopping_t: 1.0,
            pairing_delta: 1.0,
            chemical_potential: 0.0,
        };
        let analysis = analyze_kitaev_chain(&params);
        assert_eq!(analysis.phase, TopologicalPhase::Topological);
        assert!(analysis.bulk_gap > 0.0);
    }

    #[test]
    fn test_ising_associativity_from_kitaev() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        let cat = to_fusion_category(&analysis).unwrap();
        assert!(cat.rules.verify_associativity().is_ok());
    }

    #[test]
    fn test_ising_sigma_fusion() {
        let analysis = analyze_kitaev_chain(&topological_chain());
        let cat = to_fusion_category(&analysis).unwrap();
        let fused = cat.rules.fuse("σ", "σ");
        assert_eq!(fused.len(), 2);
        assert!(fused.iter().any(|(c, n)| c == "1" && *n == 1));
        assert!(fused.iter().any(|(c, n)| c == "ψ" && *n == 1));
    }
}
