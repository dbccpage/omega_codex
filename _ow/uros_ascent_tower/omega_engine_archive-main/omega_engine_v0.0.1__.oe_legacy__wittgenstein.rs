
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ComputationalManifoldRegion {
    pub l1_defect_density: f64,
    pub kolmogorov_complexity: f64,
    pub step_depth: usize,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq)]
pub enum TopologyState {
    ComputableFlat,
    CurvedFrustrated,
    CauchyHorizon, // The deterministic boundary: multiple minimal continuations exist. Triggers Everett.
    EventHorizon(f64), // Contains the Bekenstein-Hawking Entropy bounding the singularity
}

pub struct ChandrasekharLimit {
    pub base_defect_density: f64,
    pub base_kolmogorov_complexity: f64,
}

impl Default for ChandrasekharLimit {
    fn default() -> Self {
        Self {
            base_defect_density: 3.14159 * 1e4, // Base threshold for structural collapse
            base_kolmogorov_complexity: 1e6,    // Base incompressibility limit signal
        }
    }
}

pub fn evaluate_wittgenstein_horizon(
    region: &ComputationalManifoldRegion,
    limit: &ChandrasekharLimit,
) -> TopologyState {
    let depth_penalty = 1.0 + (region.step_depth as f64).ln().max(1.0);

    let scaled_density_limit = limit.base_defect_density / depth_penalty;
    let scaled_complexity_limit = limit.base_kolmogorov_complexity / depth_penalty;

    let combined_threshold = scaled_density_limit * scaled_complexity_limit;
    let combined_metric = region.l1_defect_density * region.kolmogorov_complexity;

    if combined_metric > combined_threshold {
        let bounded_entropy = combined_metric.ln();
        TopologyState::EventHorizon(bounded_entropy)
    } else if combined_metric > (combined_threshold * 0.5) {
        TopologyState::CauchyHorizon
    } else if region.l1_defect_density > 0.1 {
        TopologyState::CurvedFrustrated
    } else {
        TopologyState::ComputableFlat
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_wittgenstein_collapse() {
        let limit = ChandrasekharLimit::default();

        let safe_region = ComputationalManifoldRegion {
            l1_defect_density: 0.05,
            kolmogorov_complexity: 500.0,
            step_depth: 10,
        };
        assert_eq!(
            evaluate_wittgenstein_horizon(&safe_region, &limit),
            TopologyState::ComputableFlat
        );

        let branching_surface = ComputationalManifoldRegion {
            l1_defect_density: 5000.0,
            kolmogorov_complexity: 1e6,
            step_depth: 1, // depth_penalty = 2.0. Threshold will be ~ 7.85e9. Metric = 5e9.
        };
        assert_eq!(
            evaluate_wittgenstein_horizon(&branching_surface, &limit),
            TopologyState::CauchyHorizon
        );

        let singularity = ComputationalManifoldRegion {
            l1_defect_density: 1e6,     // Infinite curvature
            kolmogorov_complexity: 1e8, // Completely incompressible random noise
            step_depth: 1000,
        };

        let state = evaluate_wittgenstein_horizon(&singularity, &limit);
        match state {
            TopologyState::EventHorizon(entropy) => {
                assert!(entropy > 10.0);
            }
            _ => panic!("Expected Event Horizon collapse!"),
        }
    }
}
