use crate::ascent::FspClassification;

pub struct PlanckScale {
    pub g_n: f64,
}

impl Default for PlanckScale {
    fn default() -> Self {
        Self { g_n: 1.0 }
    }
}

pub struct BoundaryTheory {
    pub sign_oscillation: f64,
    pub entropy_bits: f64,
    pub l1_coherence: f64,
}

pub struct BulkGeometry {
    pub average_curvature: f64,
    pub minimal_surface_area: f64,
    pub planck_scale: PlanckScale,
}

impl BulkGeometry {
    pub fn new(
        average_curvature: f64,
        minimal_surface_area: f64,
        planck_scale: PlanckScale,
    ) -> Self {
        Self {
            average_curvature,
            minimal_surface_area,
            planck_scale,
        }
    }

    pub fn entanglement_entropy(&self) -> f64 {
        self.minimal_surface_area / (4.0 * self.planck_scale.g_n)
    }

    pub fn holographic_projection(&self) -> FspClassification {
        FspClassification::HolographicResolved {
            bulk_curvature: self.average_curvature,
            boundary_cft_entanglement: self.entanglement_entropy(),
        }
    }
}

pub fn lift_to_bulk(boundary: &BoundaryTheory, planck_scale: PlanckScale) -> BulkGeometry {
    BulkGeometry {
        average_curvature: -(boundary.entropy_bits + boundary.sign_oscillation),
        minimal_surface_area: boundary.l1_coherence * 4.0 * planck_scale.g_n,
        planck_scale,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_ryu_takayanagi_lift() {
        let boundary = BoundaryTheory {
            sign_oscillation: 0.9,
            entropy_bits: 1.0, // will map to -1.0 bulk curvature
            l1_coherence: 4.0, // will map to area 16.0 under G_N = 1
        };

        let bulk = lift_to_bulk(&boundary, PlanckScale::default());

        assert_eq!(bulk.average_curvature, -1.0);

        let entropy = bulk.entanglement_entropy();
        assert_eq!(entropy, 4.0);

        let projection = bulk.holographic_projection();
        match projection {
            FspClassification::HolographicResolved {
                bulk_curvature,
                boundary_cft_entanglement,
            } => {
                assert_eq!(bulk_curvature, -1.0);
                assert_eq!(boundary_cft_entanglement, 4.0);
            }
            _ => panic!("Expected HolographicResolved"),
        }
    }
}
