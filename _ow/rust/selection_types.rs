use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ComputeTier {
    Deterministic,
    MicroModel,
    Standard,
    Opus,
}

#[derive(Clone, Debug)]
pub struct QueryProfile {
    pub complexity: f64,
    pub token_count: usize,
    pub domain_specificity: f64,
    pub urgency: f64,
    pub cacheable: bool,
}

#[derive(Clone, Debug)]
pub struct TierDecision {
    pub tier: ComputeTier,
    pub e_value: f64,
    pub projected_utility: f64,
    pub compute_cost: f64,
    pub economic_fitness: f64,
    pub rationale: String,
}

#[derive(Clone, Debug)]
pub struct GateConfig {
    pub tier_thresholds: [f64; 3],
    pub cost_multipliers: [f64; 4],
    pub min_economic_fitness: f64,
    pub vfe_max_divergence: f64,
    pub utility_weights: [f64; 4],
}
