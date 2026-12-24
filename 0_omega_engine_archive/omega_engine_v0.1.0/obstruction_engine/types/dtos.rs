#[derive(Debug, Clone)]
pub struct InflationRatioResult {
    pub n: usize,
    pub l1_phi: f64,
    pub l2_exact_l1: f64,
    pub l2_harmonic_l1: f64,
    pub total_inflation: f64,
    pub theory_ratio: f64,
}
