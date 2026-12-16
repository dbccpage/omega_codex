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
