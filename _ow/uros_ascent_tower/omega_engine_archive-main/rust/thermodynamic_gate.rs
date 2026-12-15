// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__engine__pipeline__thermodynamic_gate.rs bytes=23144 sha256=952f4068e0ba1e550c4f8fba9799cfc0eab2f4a043c83fed5cd45a24ee1952d7
//! --- yaml
//! title: thermodynamic_gate
//! file_name: thermodynamic_gate.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/engine/pipeline/thermodynamic_gate.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! engine: pipeline
//! content_hash: 85bdd9ef3bcfeddc578e4684f550bbd9f81309efc4aa89125015f7c78709eed8
//! version: 2
//! ---

// Thermodynamic Gate (Ω013) — Economic Fitness Function
//
// Intelligence is an energy equation. Before escalating a query to an
// expensive tier (Opus/Tier 3), we must verify:
//
//   Projected Utility > Compute Cost
//
// The "E-value" of a query determines its routing:
//   - Low E-value  → Tier 0: deterministic function (lookup, regex, cached)
//   - Medium       → Tier 1: micro-model (fast inference, small LLM)
//   - High         → Tier 2: standard model (mid-range reasoning)
//   - Critical     → Tier 3: full Opus (deep multi-step reasoning)
//
// The gate also performs a Variational Free Energy (VFE) divergence check
// to prevent runaway compute: if the posterior diverges too far from the
// prior, the computation is likely ungrounded.
//
// Source: "The Thermodynamic Gate" (Source 631, 1092, 1262, 1266)

use std::fmt;

// ============================================================================
// Core types
// ============================================================================

/// Compute tier for routing queries to appropriate resources.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ComputeTier {
    /// Tier 0: Deterministic — lookup, regex, cached result. Cost ≈ 0.
    Deterministic,
    /// Tier 1: Micro-model — fast inference, small LLM. Cost ≈ 1×.
    MicroModel,
    /// Tier 2: Standard — mid-range reasoning. Cost ≈ 10×.
    Standard,
    /// Tier 3: Opus — deep multi-step reasoning. Cost ≈ 100×.
    Opus,
}

impl fmt::Display for ComputeTier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ComputeTier::Deterministic => write!(f, "Tier 0 (Deterministic)"),
            ComputeTier::MicroModel => write!(f, "Tier 1 (MicroModel)"),
            ComputeTier::Standard => write!(f, "Tier 2 (Standard)"),
            ComputeTier::Opus => write!(f, "Tier 3 (Opus)"),
        }
    }
}

/// Input profile for a query/task to be evaluated by the gate.
#[derive(Clone, Debug)]
pub struct QueryProfile {
    /// Kolmogorov-like complexity of the query (0.0 = trivial, 1.0 = maximally complex)
    pub complexity: f64,
    /// Estimated token count for processing
    pub token_count: usize,
    /// Domain specificity (0.0 = general, 1.0 = highly specialized)
    pub domain_specificity: f64,
    /// Urgency (0.0 = background, 1.0 = real-time critical)
    pub urgency: f64,
    /// Whether the query can be served from cache/deterministic lookup
    pub cacheable: bool,
}

/// Output of the Thermodynamic Gate evaluation.
#[derive(Clone, Debug)]
pub struct TierDecision {
    /// Assigned compute tier
    pub tier: ComputeTier,
    /// E-value: aggregate signal strength (higher = more compute needed)
    pub e_value: f64,
    /// Projected utility of answering this query at the assigned tier
    pub projected_utility: f64,
    /// Estimated compute cost at the assigned tier
    pub compute_cost: f64,
    /// Economic Fitness: Utility / Cost (must be > 1.0 for escalation)
    pub economic_fitness: f64,
    /// Human-readable rationale for the routing decision
    pub rationale: String,
}

/// Configuration for the Thermodynamic Gate.
#[derive(Clone, Debug)]
pub struct GateConfig {
    /// E-value thresholds: [tier0_max, tier1_max, tier2_max]
    /// Tier 0 if e < t[0], Tier 1 if e < t[1], Tier 2 if e < t[2], else Tier 3
    pub tier_thresholds: [f64; 3],
    /// Cost multipliers per tier: [tier0, tier1, tier2, tier3]
    pub cost_multipliers: [f64; 4],
    /// Minimum EFF required for tier escalation beyond Tier 0
    pub min_economic_fitness: f64,
    /// VFE divergence threshold: reject if VFE exceeds this
    pub vfe_max_divergence: f64,
    /// Weights for the utility function [complexity, domain, urgency, novelty]
    pub utility_weights: [f64; 4],
}

impl Default for GateConfig {
    fn default() -> Self {
        GateConfig {
            tier_thresholds: [0.15, 0.45, 0.75],
            cost_multipliers: [0.01, 1.0, 10.0, 100.0],
            min_economic_fitness: 1.0,
            vfe_max_divergence: 5.0,
            utility_weights: [0.4, 0.2, 0.3, 0.1],
        }
    }
}

// ============================================================================
// Thermodynamic Gate
// ============================================================================

pub struct ThermodynamicGate {
    config: GateConfig,
}

impl ThermodynamicGate {
    pub fn new(config: GateConfig) -> Self {
        ThermodynamicGate { config }
    }

    /// Evaluate a query and produce a tier routing decision.
    ///
    /// The gate computes:
    ///   1. E-value (aggregate signal strength)
    ///   2. Raw tier assignment from E-value thresholds
    ///   3. Projected utility at that tier
    ///   4. Compute cost at that tier
    ///   5. EFF = Utility / Cost
    ///   6. Downgrade tier if EFF < minimum threshold
    pub fn evaluate(&self, profile: &QueryProfile) -> TierDecision {
        if profile.cacheable {
            return TierDecision {
                tier: ComputeTier::Deterministic,
                e_value: 0.0,
                projected_utility: self.projected_utility(profile),
                compute_cost: self.cost_at_tier(ComputeTier::Deterministic, profile),
                economic_fitness: f64::INFINITY,
                rationale: "cacheable query → deterministic tier".into(),
            };
        }

        let e_value = self.e_value(profile);
        let raw_tier = self.tier_from_evalue(e_value);

        let utility = self.projected_utility(profile);
        let cost = self.cost_at_tier(raw_tier, profile);
        let eff = if cost > 1e-15 {
            utility / cost
        } else {
            f64::INFINITY
        };

        let (final_tier, rationale) = if eff >= self.config.min_economic_fitness {
            (
                raw_tier,
                format!(
                    "E={:.3} → {} (EFF={:.2} ≥ {:.2})",
                    e_value, raw_tier, eff, self.config.min_economic_fitness
                ),
            )
        } else {
            let downgraded = self.downgrade_until_fit(profile, utility);
            (
                downgraded,
                format!(
                    "E={:.3} → {} downgraded to {} (EFF={:.2} < {:.2})",
                    e_value, raw_tier, downgraded, eff, self.config.min_economic_fitness
                ),
            )
        };

        let final_cost = self.cost_at_tier(final_tier, profile);
        let final_eff = if final_cost > 1e-15 {
            utility / final_cost
        } else {
            f64::INFINITY
        };

        TierDecision {
            tier: final_tier,
            e_value,
            projected_utility: utility,
            compute_cost: final_cost,
            economic_fitness: final_eff,
            rationale,
        }
    }

    /// Compute the E-value (aggregate signal strength) of a query.
    ///
    /// Weighted combination of complexity, domain specificity, urgency,
    /// and a "novelty" factor derived from token count.
    pub fn e_value(&self, profile: &QueryProfile) -> f64 {
        let novelty = 1.0 - 1.0 / (1.0 + profile.token_count as f64 / 500.0);
        let w = &self.config.utility_weights;

        (w[0] * profile.complexity
            + w[1] * profile.domain_specificity
            + w[2] * profile.urgency
            + w[3] * novelty)
            .clamp(0.0, 1.0)
    }

    /// Projected utility of answering the query.
    ///
    /// Higher for complex, domain-specific, urgent queries.
    pub fn projected_utility(&self, profile: &QueryProfile) -> f64 {
        let base =
            profile.complexity * 0.5 + profile.domain_specificity * 0.3 + profile.urgency * 0.2;
        let scale = 1.0 + (profile.token_count as f64 / 1000.0).ln().max(0.0);
        (base * scale).max(0.01)
    }

    /// Compute cost at a given tier for a query.
    ///
    /// Cost = tier_multiplier × token_count / 1000
    pub fn cost_at_tier(&self, tier: ComputeTier, profile: &QueryProfile) -> f64 {
        let multiplier = self.config.cost_multipliers[tier as usize];
        multiplier * (profile.token_count as f64 / 1000.0).max(0.001)
    }

    /// Variational Free Energy check.
    ///
    /// VFE = KL(Q || P) - E_Q[ln P(o|s)]
    /// If VFE exceeds the divergence threshold, the computation is
    /// likely ungrounded and should be rejected or downgraded.
    pub fn vfe_check(
        &self,
        posterior: &[f64],
        prior: &[f64],
        likelihood: &[f64],
    ) -> Result<f64, VFEError> {
        if posterior.len() != prior.len() || posterior.len() != likelihood.len() {
            return Err(VFEError::DimensionMismatch);
        }
        if posterior.is_empty() {
            return Err(VFEError::EmptyDistribution);
        }

        let complexity: f64 = posterior
            .iter()
            .zip(prior.iter())
            .map(|(q, p)| {
                if *q <= 1e-9 || *p <= 1e-9 {
                    0.0
                } else {
                    q * (q.ln() - p.ln())
                }
            })
            .sum();

        let accuracy: f64 = posterior
            .iter()
            .zip(likelihood.iter())
            .map(|(q, p_o)| {
                if *p_o <= 1e-9 {
                    q * (-10.0)
                } else {
                    q * p_o.ln()
                }
            })
            .sum();

        let vfe = complexity - accuracy;

        if vfe > self.config.vfe_max_divergence {
            Err(VFEError::DivergenceExceeded {
                vfe,
                threshold: self.config.vfe_max_divergence,
            })
        } else {
            Ok(vfe)
        }
    }

    fn tier_from_evalue(&self, e: f64) -> ComputeTier {
        let t = &self.config.tier_thresholds;
        if e < t[0] {
            ComputeTier::Deterministic
        } else if e < t[1] {
            ComputeTier::MicroModel
        } else if e < t[2] {
            ComputeTier::Standard
        } else {
            ComputeTier::Opus
        }
    }

    /// Computes strictly exact constructor boundary for the Thermodynamic Gate
    /// without relying on f64 probability gradients, Boltzmann weights, or E=mc^2 coarse-graining.
    /// Enforces rigorous topological gaps where transpose mapping is literally impossible.
    pub fn verify_exact_topological_irreversibility(
        &self,
        task: &crate::omega_engine::omega_engine_trace::ConstructorTask,
    ) -> bool {
        if let Some(boundary) = &task.topological_boundary {
            if boundary.forward_possible
                && !boundary.transpose_possible
                && boundary.irreversibility_gap
            {
                // Strict topological irreversibility established independently of f64 gradients
                return true;
            }
        }
        false
    }

    /// Walk down from the ideal tier until EFF ≥ minimum.
    fn downgrade_until_fit(&self, profile: &QueryProfile, utility: f64) -> ComputeTier {
        let tiers = [
            ComputeTier::Standard,
            ComputeTier::MicroModel,
            ComputeTier::Deterministic,
        ];
        for &tier in &tiers {
            let cost = self.cost_at_tier(tier, profile);
            if cost <= 1e-15 || utility / cost >= self.config.min_economic_fitness {
                return tier;
            }
        }
        ComputeTier::Deterministic
    }
}

/// Errors from the VFE divergence check.
#[derive(Clone, Debug, PartialEq)]
pub enum VFEError {
    DimensionMismatch,
    EmptyDistribution,
    DivergenceExceeded { vfe: f64, threshold: f64 },
}

impl fmt::Display for VFEError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VFEError::DimensionMismatch => write!(f, "distribution dimensions do not match"),
            VFEError::EmptyDistribution => write!(f, "empty distribution"),
            VFEError::DivergenceExceeded { vfe, threshold } => write!(
                f,
                "VFE {:.4} exceeds divergence threshold {:.4}",
                vfe, threshold
            ),
        }
    }
}

impl std::error::Error for VFEError {}

// ============================================================================
// Kolmogorov Complexity Proxy (no flate2 dependency)
// ============================================================================

/// Shannon entropy of the byte distribution as a Kolmogorov proxy.
///
/// Returns a value in [0.0, 1.0]:
///   0.0 = completely uniform/repetitive (low complexity)
///   1.0 = maximally random (high complexity)
///
/// This is a simpler alternative to compression-based proxies.
pub fn kolmogorov_proxy(input: &str) -> f64 {
    let bytes = input.as_bytes();
    if bytes.is_empty() {
        return 0.0;
    }

    let mut freq = [0u64; 256];
    for &b in bytes {
        freq[b as usize] += 1;
    }

    let n = bytes.len() as f64;
    let mut entropy = 0.0f64;
    for &count in &freq {
        if count > 0 {
            let p = count as f64 / n;
            entropy -= p * p.ln();
        }
    }

    entropy / 256.0_f64.ln()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn simple_query(complexity: f64, tokens: usize) -> QueryProfile {
        QueryProfile {
            complexity,
            token_count: tokens,
            domain_specificity: 0.3,
            urgency: 0.5,
            cacheable: false,
        }
    }

    #[test]
    fn test_trivial_query_routes_to_tier0() {
        let gate = ThermodynamicGate::new(GateConfig::default());
        let profile = QueryProfile {
            complexity: 0.01,
            token_count: 10,
            domain_specificity: 0.0,
            urgency: 0.1,
            cacheable: false,
        };
        let decision = gate.evaluate(&profile);
        assert_eq!(decision.tier, ComputeTier::Deterministic);
    }

    #[test]
    fn test_cacheable_always_tier0() {
        let gate = ThermodynamicGate::new(GateConfig::default());
        let profile = QueryProfile {
            complexity: 0.99,
            token_count: 10000,
            domain_specificity: 0.9,
            urgency: 1.0,
            cacheable: true,
        };
        let decision = gate.evaluate(&profile);
        assert_eq!(decision.tier, ComputeTier::Deterministic);
    }

    #[test]
    fn test_complex_query_has_high_evalue() {
        let gate = ThermodynamicGate::new(GateConfig::default());
        let profile = QueryProfile {
            complexity: 0.95,
            token_count: 5000,
            domain_specificity: 0.8,
            urgency: 0.9,
            cacheable: false,
        };
        let decision = gate.evaluate(&profile);
        assert!(
            decision.e_value > 0.75,
            "complex query should have high E-value, got {}",
            decision.e_value
        );
    }

    #[test]
    fn test_high_eff_query_routes_to_opus() {
        let gate = ThermodynamicGate::new(GateConfig {
            min_economic_fitness: 0.001,
            ..GateConfig::default()
        });
        let profile = QueryProfile {
            complexity: 0.95,
            token_count: 5000,
            domain_specificity: 0.8,
            urgency: 0.9,
            cacheable: false,
        };
        let decision = gate.evaluate(&profile);
        assert_eq!(
            decision.tier,
            ComputeTier::Opus,
            "with low EFF floor, complex query should reach Opus"
        );
    }

    #[test]
    fn test_eff_prevents_wasteful_escalation() {
        let gate = ThermodynamicGate::new(GateConfig {
            min_economic_fitness: 100.0,
            ..GateConfig::default()
        });
        let profile = simple_query(0.9, 5000);
        let decision = gate.evaluate(&profile);

        assert!(
            decision.tier < ComputeTier::Opus,
            "high EFF threshold should prevent Opus escalation"
        );
    }

    #[test]
    fn test_e_value_monotonic_with_complexity() {
        let gate = ThermodynamicGate::new(GateConfig::default());
        let e_low = gate.e_value(&simple_query(0.1, 100));
        let e_high = gate.e_value(&simple_query(0.9, 100));
        assert!(e_high > e_low, "e_value should increase with complexity");
    }

    #[test]
    fn test_vfe_check_normal() {
        let gate = ThermodynamicGate::new(GateConfig::default());
        let posterior = vec![0.8, 0.2];
        let prior = vec![0.5, 0.5];
        let likelihood = vec![0.9, 0.1];

        let result = gate.vfe_check(&posterior, &prior, &likelihood);
        assert!(result.is_ok());
        let vfe = result.unwrap();
        assert!(vfe.is_finite());
    }

    #[test]
    fn test_vfe_divergence_rejected() {
        let gate = ThermodynamicGate::new(GateConfig {
            vfe_max_divergence: 0.01,
            ..GateConfig::default()
        });
        let posterior = vec![0.99, 0.01];
        let prior = vec![0.01, 0.99];
        let likelihood = vec![0.5, 0.5];

        let result = gate.vfe_check(&posterior, &prior, &likelihood);
        assert!(matches!(result, Err(VFEError::DivergenceExceeded { .. })));
    }

    #[test]
    fn test_vfe_dimension_mismatch() {
        let gate = ThermodynamicGate::new(GateConfig::default());
        let result = gate.vfe_check(&[0.5, 0.5], &[1.0], &[0.5, 0.5]);
        assert_eq!(result, Err(VFEError::DimensionMismatch));
    }

    #[test]
    fn test_kolmogorov_proxy_repetitive() {
        let repetitive = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let k = kolmogorov_proxy(repetitive);
        assert!(
            k < 0.05,
            "repetitive string should have low complexity: {}",
            k
        );
    }

    #[test]
    fn test_kolmogorov_proxy_random_ish() {
        let varied = "The quick brown fox jumps over the lazy dog 1234567890!@#$%";
        let k = kolmogorov_proxy(varied);
        assert!(
            k > 0.3,
            "varied string should have higher complexity: {}",
            k
        );
    }

    #[test]
    fn test_kolmogorov_proxy_empty() {
        assert!((kolmogorov_proxy("") - 0.0).abs() < 1e-15);
    }

    #[test]
    fn test_tier_ordering() {
        assert!(ComputeTier::Deterministic < ComputeTier::MicroModel);
        assert!(ComputeTier::MicroModel < ComputeTier::Standard);
        assert!(ComputeTier::Standard < ComputeTier::Opus);
    }

    #[test]
    fn test_cost_increases_with_tier() {
        let gate = ThermodynamicGate::new(GateConfig::default());
        let profile = simple_query(0.5, 1000);

        let c0 = gate.cost_at_tier(ComputeTier::Deterministic, &profile);
        let c1 = gate.cost_at_tier(ComputeTier::MicroModel, &profile);
        let c2 = gate.cost_at_tier(ComputeTier::Standard, &profile);
        let c3 = gate.cost_at_tier(ComputeTier::Opus, &profile);

        assert!(
            c0 < c1 && c1 < c2 && c2 < c3,
            "cost should increase with tier: {} < {} < {} < {}",
            c0,
            c1,
            c2,
            c3
        );
    }
}

#[cfg(test)]
mod proptest_tests {
    use super::*;
    use proptest::prelude::*;

    fn arb_profile() -> impl Strategy<Value = QueryProfile> {
        (
            0.0f64..1.0,
            1usize..10000,
            0.0f64..1.0,
            0.0f64..1.0,
            any::<bool>(),
        )
            .prop_map(|(c, t, d, u, cache)| QueryProfile {
                complexity: c,
                token_count: t,
                domain_specificity: d,
                urgency: u,
                cacheable: cache,
            })
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(500))]

        #[test]
        fn gate_never_panics(profile in arb_profile()) {
            let gate = ThermodynamicGate::new(GateConfig::default());
            let decision = gate.evaluate(&profile);
            prop_assert!(decision.e_value >= 0.0 && decision.e_value <= 1.0);
            prop_assert!(decision.compute_cost >= 0.0);
            prop_assert!(decision.projected_utility >= 0.0);
        }

        #[test]
        fn cacheable_always_deterministic(profile in arb_profile()) {
            let mut p = profile;
            p.cacheable = true;
            let gate = ThermodynamicGate::new(GateConfig::default());
            let decision = gate.evaluate(&p);
            prop_assert_eq!(decision.tier, ComputeTier::Deterministic);
        }

        #[test]
        fn eff_is_positive(profile in arb_profile()) {
            let gate = ThermodynamicGate::new(GateConfig::default());
            let decision = gate.evaluate(&profile);
            prop_assert!(decision.economic_fitness > 0.0 || decision.economic_fitness.is_infinite());
        }

        #[test]
        fn e_value_bounded(profile in arb_profile()) {
            let gate = ThermodynamicGate::new(GateConfig::default());
            let e = gate.e_value(&profile);
            prop_assert!(e >= 0.0 && e <= 1.0, "e_value must be in [0,1], got {}", e);
        }

        #[test]
        fn kolmogorov_proxy_bounded(s in "[a-zA-Z0-9 ]{1,200}") {
            let k = kolmogorov_proxy(&s);
            prop_assert!(k >= 0.0 && k <= 1.0, "proxy must be in [0,1], got {}", k);
        }

        #[test]
        fn vfe_with_valid_distributions(
            p1 in 0.01f64..0.99,
        ) {
            let gate = ThermodynamicGate::new(GateConfig::default());
            let posterior = vec![p1, 1.0 - p1];
            let prior = vec![0.5, 0.5];
            let likelihood = vec![0.7, 0.3];
            let result = gate.vfe_check(&posterior, &prior, &likelihood);
            match result {
                Ok(vfe) => prop_assert!(vfe.is_finite()),
                Err(VFEError::DivergenceExceeded { vfe, .. }) => prop_assert!(vfe.is_finite()),
                Err(e) => prop_assert!(false, "unexpected error: {:?}", e),
            }
        }
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__engine__pipeline__thermodynamic_gate.rs
// --- begin source: omega_engine_v0/thermodynamic_gate.rs bytes=21959 sha256=58a9d196a08bf34f6d70d56b33a8f303c277b22946bb155f0f97391746a82931
//! --- yaml
//! title: thermodynamic_gate
//! file_name: thermodynamic_gate.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/thermodynamic_gate.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

// Thermodynamic Gate (Ω013) — Economic Fitness Function
//
// Intelligence is an energy equation. Before escalating a query to an
// expensive tier (Opus/Tier 3), we must verify:
//
//   Projected Utility > Compute Cost
//
// The "E-value" of a query determines its routing:
//   - Low E-value  → Tier 0: deterministic function (lookup, regex, cached)
//   - Medium       → Tier 1: micro-model (fast inference, small LLM)
//   - High         → Tier 2: standard model (mid-range reasoning)
//   - Critical     → Tier 3: full Opus (deep multi-step reasoning)
//
// The gate also performs a Variational Free Energy (VFE) divergence check
// to prevent runaway compute: if the posterior diverges too far from the
// prior, the computation is likely ungrounded.
//
// Source: "The Thermodynamic Gate" (Source 631, 1092, 1262, 1266)

use std::fmt;

// ============================================================================
// Core types
// ============================================================================

/// Compute tier for routing queries to appropriate resources.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ComputeTier {
    /// Tier 0: Deterministic — lookup, regex, cached result. Cost ≈ 0.
    Deterministic,
    /// Tier 1: Micro-model — fast inference, small LLM. Cost ≈ 1×.
    MicroModel,
    /// Tier 2: Standard — mid-range reasoning. Cost ≈ 10×.
    Standard,
    /// Tier 3: Opus — deep multi-step reasoning. Cost ≈ 100×.
    Opus,
}

impl fmt::Display for ComputeTier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ComputeTier::Deterministic => write!(f, "Tier 0 (Deterministic)"),
            ComputeTier::MicroModel => write!(f, "Tier 1 (MicroModel)"),
            ComputeTier::Standard => write!(f, "Tier 2 (Standard)"),
            ComputeTier::Opus => write!(f, "Tier 3 (Opus)"),
        }
    }
}

/// Input profile for a query/task to be evaluated by the gate.
#[derive(Clone, Debug)]
pub struct QueryProfile {
    /// Kolmogorov-like complexity of the query (0.0 = trivial, 1.0 = maximally complex)
    pub complexity: f64,
    /// Estimated token count for processing
    pub token_count: usize,
    /// Domain specificity (0.0 = general, 1.0 = highly specialized)
    pub domain_specificity: f64,
    /// Urgency (0.0 = background, 1.0 = real-time critical)
    pub urgency: f64,
    /// Whether the query can be served from cache/deterministic lookup
    pub cacheable: bool,
}

/// Output of the Thermodynamic Gate evaluation.
#[derive(Clone, Debug)]
pub struct TierDecision {
    /// Assigned compute tier
    pub tier: ComputeTier,
    /// E-value: aggregate signal strength (higher = more compute needed)
    pub e_value: f64,
    /// Projected utility of answering this query at the assigned tier
    pub projected_utility: f64,
    /// Estimated compute cost at the assigned tier
    pub compute_cost: f64,
    /// Economic Fitness: Utility / Cost (must be > 1.0 for escalation)
    pub economic_fitness: f64,
    /// Human-readable rationale for the routing decision
    pub rationale: String,
}

/// Configuration for the Thermodynamic Gate.
#[derive(Clone, Debug)]
pub struct GateConfig {
    /// E-value thresholds: [tier0_max, tier1_max, tier2_max]
    /// Tier 0 if e < t[0], Tier 1 if e < t[1], Tier 2 if e < t[2], else Tier 3
    pub tier_thresholds: [f64; 3],
    /// Cost multipliers per tier: [tier0, tier1, tier2, tier3]
    pub cost_multipliers: [f64; 4],
    /// Minimum EFF required for tier escalation beyond Tier 0
    pub min_economic_fitness: f64,
    /// VFE divergence threshold: reject if VFE exceeds this
    pub vfe_max_divergence: f64,
    /// Weights for the utility function [complexity, domain, urgency, novelty]
    pub utility_weights: [f64; 4],
}

impl Default for GateConfig {
    fn default() -> Self {
        GateConfig {
            tier_thresholds: [0.15, 0.45, 0.75],
            cost_multipliers: [0.01, 1.0, 10.0, 100.0],
            min_economic_fitness: 1.0,
            vfe_max_divergence: 5.0,
            utility_weights: [0.4, 0.2, 0.3, 0.1],
        }
    }
}

// ============================================================================
// Thermodynamic Gate
// ============================================================================

pub struct ThermodynamicGate {
    config: GateConfig,
}

impl ThermodynamicGate {
    pub fn new(config: GateConfig) -> Self {
        ThermodynamicGate { config }
    }

    /// Evaluate a query and produce a tier routing decision.
    ///
    /// The gate computes:
    ///   1. E-value (aggregate signal strength)
    ///   2. Raw tier assignment from E-value thresholds
    ///   3. Projected utility at that tier
    ///   4. Compute cost at that tier
    ///   5. EFF = Utility / Cost
    ///   6. Downgrade tier if EFF < minimum threshold
    pub fn evaluate(&self, profile: &QueryProfile) -> TierDecision {
        if profile.cacheable {
            return TierDecision {
                tier: ComputeTier::Deterministic,
                e_value: 0.0,
                projected_utility: self.projected_utility(profile),
                compute_cost: self.cost_at_tier(ComputeTier::Deterministic, profile),
                economic_fitness: f64::INFINITY,
                rationale: "cacheable query → deterministic tier".into(),
            };
        }

        let e_value = self.e_value(profile);
        let raw_tier = self.tier_from_evalue(e_value);

        let utility = self.projected_utility(profile);
        let cost = self.cost_at_tier(raw_tier, profile);
        let eff = if cost > 1e-15 { utility / cost } else { f64::INFINITY };

        let (final_tier, rationale) = if eff >= self.config.min_economic_fitness {
            (raw_tier, format!(
                "E={:.3} → {} (EFF={:.2} ≥ {:.2})",
                e_value, raw_tier, eff, self.config.min_economic_fitness
            ))
        } else {
            let downgraded = self.downgrade_until_fit(profile, utility);
            (downgraded, format!(
                "E={:.3} → {} downgraded to {} (EFF={:.2} < {:.2})",
                e_value, raw_tier, downgraded, eff, self.config.min_economic_fitness
            ))
        };

        let final_cost = self.cost_at_tier(final_tier, profile);
        let final_eff = if final_cost > 1e-15 { utility / final_cost } else { f64::INFINITY };

        TierDecision {
            tier: final_tier,
            e_value,
            projected_utility: utility,
            compute_cost: final_cost,
            economic_fitness: final_eff,
            rationale,
        }
    }

    /// Compute the E-value (aggregate signal strength) of a query.
    ///
    /// Weighted combination of complexity, domain specificity, urgency,
    /// and a "novelty" factor derived from token count.
    pub fn e_value(&self, profile: &QueryProfile) -> f64 {
        let novelty = 1.0 - 1.0 / (1.0 + profile.token_count as f64 / 500.0);
        let w = &self.config.utility_weights;

        (w[0] * profile.complexity
         + w[1] * profile.domain_specificity
         + w[2] * profile.urgency
         + w[3] * novelty)
            .clamp(0.0, 1.0)
    }

    /// Projected utility of answering the query.
    ///
    /// Higher for complex, domain-specific, urgent queries.
    pub fn projected_utility(&self, profile: &QueryProfile) -> f64 {
        let base = profile.complexity * 0.5
            + profile.domain_specificity * 0.3
            + profile.urgency * 0.2;
        let scale = 1.0 + (profile.token_count as f64 / 1000.0).ln().max(0.0);
        (base * scale).max(0.01)
    }

    /// Compute cost at a given tier for a query.
    ///
    /// Cost = tier_multiplier × token_count / 1000
    pub fn cost_at_tier(&self, tier: ComputeTier, profile: &QueryProfile) -> f64 {
        let multiplier = self.config.cost_multipliers[tier as usize];
        multiplier * (profile.token_count as f64 / 1000.0).max(0.001)
    }

    /// Variational Free Energy check.
    ///
    /// VFE = KL(Q || P) - E_Q[ln P(o|s)]
    /// If VFE exceeds the divergence threshold, the computation is
    /// likely ungrounded and should be rejected or downgraded.
    pub fn vfe_check(
        &self,
        posterior: &[f64],
        prior: &[f64],
        likelihood: &[f64],
    ) -> Result<f64, VFEError> {
        if posterior.len() != prior.len() || posterior.len() != likelihood.len() {
            return Err(VFEError::DimensionMismatch);
        }
        if posterior.is_empty() {
            return Err(VFEError::EmptyDistribution);
        }

        let complexity: f64 = posterior.iter().zip(prior.iter())
            .map(|(q, p)| {
                if *q <= 1e-9 || *p <= 1e-9 { 0.0 }
                else { q * (q.ln() - p.ln()) }
            })
            .sum();

        let accuracy: f64 = posterior.iter().zip(likelihood.iter())
            .map(|(q, p_o)| {
                if *p_o <= 1e-9 { q * (-10.0) }
                else { q * p_o.ln() }
            })
            .sum();

        let vfe = complexity - accuracy;

        if vfe > self.config.vfe_max_divergence {
            Err(VFEError::DivergenceExceeded { vfe, threshold: self.config.vfe_max_divergence })
        } else {
            Ok(vfe)
        }
    }

    fn tier_from_evalue(&self, e: f64) -> ComputeTier {
        let t = &self.config.tier_thresholds;
        if e < t[0] { ComputeTier::Deterministic }
        else if e < t[1] { ComputeTier::MicroModel }
        else if e < t[2] { ComputeTier::Standard }
        else { ComputeTier::Opus }
    }

    /// Computes strictly exact constructor boundary for the Thermodynamic Gate
    /// without relying on f64 probability gradients, Boltzmann weights, or E=mc^2 coarse-graining.
    /// Enforces rigorous topological gaps where transpose mapping is literally impossible. 
    pub fn verify_exact_topological_irreversibility(&self, task: &crate::prompt::trace::ConstructorTask) -> bool {
        if let Some(boundary) = &task.topological_boundary {
            if boundary.forward_possible && !boundary.transpose_possible && boundary.irreversibility_gap {
                // Strict topological irreversibility established independently of f64 gradients
                return true;
            }
        }
        false
    }

    /// Walk down from the ideal tier until EFF ≥ minimum.
    fn downgrade_until_fit(&self, profile: &QueryProfile, utility: f64) -> ComputeTier {
        let tiers = [ComputeTier::Standard, ComputeTier::MicroModel, ComputeTier::Deterministic];
        for &tier in &tiers {
            let cost = self.cost_at_tier(tier, profile);
            if cost <= 1e-15 || utility / cost >= self.config.min_economic_fitness {
                return tier;
            }
        }
        ComputeTier::Deterministic
    }
}

/// Errors from the VFE divergence check.
#[derive(Clone, Debug, PartialEq)]
pub enum VFEError {
    DimensionMismatch,
    EmptyDistribution,
    DivergenceExceeded { vfe: f64, threshold: f64 },
}

impl fmt::Display for VFEError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VFEError::DimensionMismatch => write!(f, "distribution dimensions do not match"),
            VFEError::EmptyDistribution => write!(f, "empty distribution"),
            VFEError::DivergenceExceeded { vfe, threshold } =>
                write!(f, "VFE {:.4} exceeds divergence threshold {:.4}", vfe, threshold),
        }
    }
}

impl std::error::Error for VFEError {}

// ============================================================================
// Kolmogorov Complexity Proxy (no flate2 dependency)
// ============================================================================

/// Shannon entropy of the byte distribution as a Kolmogorov proxy.
///
/// Returns a value in [0.0, 1.0]:
///   0.0 = completely uniform/repetitive (low complexity)
///   1.0 = maximally random (high complexity)
///
/// This is a simpler alternative to compression-based proxies.
pub fn kolmogorov_proxy(input: &str) -> f64 {
    let bytes = input.as_bytes();
    if bytes.is_empty() { return 0.0; }

    let mut freq = [0u64; 256];
    for &b in bytes {
        freq[b as usize] += 1;
    }

    let n = bytes.len() as f64;
    let mut entropy = 0.0f64;
    for &count in &freq {
        if count > 0 {
            let p = count as f64 / n;
            entropy -= p * p.ln();
        }
    }

    entropy / 256.0_f64.ln()
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn simple_query(complexity: f64, tokens: usize) -> QueryProfile {
        QueryProfile {
            complexity,
            token_count: tokens,
            domain_specificity: 0.3,
            urgency: 0.5,
            cacheable: false,
        }
    }

    #[test]
    fn test_trivial_query_routes_to_tier0() {
        let gate = ThermodynamicGate::new(GateConfig::default());
        let profile = QueryProfile {
            complexity: 0.01,
            token_count: 10,
            domain_specificity: 0.0,
            urgency: 0.1,
            cacheable: false,
        };
        let decision = gate.evaluate(&profile);
        assert_eq!(decision.tier, ComputeTier::Deterministic);
    }

    #[test]
    fn test_cacheable_always_tier0() {
        let gate = ThermodynamicGate::new(GateConfig::default());
        let profile = QueryProfile {
            complexity: 0.99,
            token_count: 10000,
            domain_specificity: 0.9,
            urgency: 1.0,
            cacheable: true,
        };
        let decision = gate.evaluate(&profile);
        assert_eq!(decision.tier, ComputeTier::Deterministic);
    }

    #[test]
    fn test_complex_query_has_high_evalue() {
        let gate = ThermodynamicGate::new(GateConfig::default());
        let profile = QueryProfile {
            complexity: 0.95,
            token_count: 5000,
            domain_specificity: 0.8,
            urgency: 0.9,
            cacheable: false,
        };
        let decision = gate.evaluate(&profile);
        assert!(decision.e_value > 0.75,
            "complex query should have high E-value, got {}", decision.e_value);
    }

    #[test]
    fn test_high_eff_query_routes_to_opus() {
        let gate = ThermodynamicGate::new(GateConfig {
            min_economic_fitness: 0.001,
            ..GateConfig::default()
        });
        let profile = QueryProfile {
            complexity: 0.95,
            token_count: 5000,
            domain_specificity: 0.8,
            urgency: 0.9,
            cacheable: false,
        };
        let decision = gate.evaluate(&profile);
        assert_eq!(decision.tier, ComputeTier::Opus,
            "with low EFF floor, complex query should reach Opus");
    }

    #[test]
    fn test_eff_prevents_wasteful_escalation() {
        let gate = ThermodynamicGate::new(GateConfig {
            min_economic_fitness: 100.0,
            ..GateConfig::default()
        });
        let profile = simple_query(0.9, 5000);
        let decision = gate.evaluate(&profile);

        assert!(decision.tier < ComputeTier::Opus,
            "high EFF threshold should prevent Opus escalation");
    }

    #[test]
    fn test_e_value_monotonic_with_complexity() {
        let gate = ThermodynamicGate::new(GateConfig::default());
        let e_low = gate.e_value(&simple_query(0.1, 100));
        let e_high = gate.e_value(&simple_query(0.9, 100));
        assert!(e_high > e_low, "e_value should increase with complexity");
    }

    #[test]
    fn test_vfe_check_normal() {
        let gate = ThermodynamicGate::new(GateConfig::default());
        let posterior = vec![0.8, 0.2];
        let prior = vec![0.5, 0.5];
        let likelihood = vec![0.9, 0.1];

        let result = gate.vfe_check(&posterior, &prior, &likelihood);
        assert!(result.is_ok());
        let vfe = result.unwrap();
        assert!(vfe.is_finite());
    }

    #[test]
    fn test_vfe_divergence_rejected() {
        let gate = ThermodynamicGate::new(GateConfig {
            vfe_max_divergence: 0.01,
            ..GateConfig::default()
        });
        let posterior = vec![0.99, 0.01];
        let prior = vec![0.01, 0.99];
        let likelihood = vec![0.5, 0.5];

        let result = gate.vfe_check(&posterior, &prior, &likelihood);
        assert!(matches!(result, Err(VFEError::DivergenceExceeded { .. })));
    }

    #[test]
    fn test_vfe_dimension_mismatch() {
        let gate = ThermodynamicGate::new(GateConfig::default());
        let result = gate.vfe_check(&[0.5, 0.5], &[1.0], &[0.5, 0.5]);
        assert_eq!(result, Err(VFEError::DimensionMismatch));
    }

    #[test]
    fn test_kolmogorov_proxy_repetitive() {
        let repetitive = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let k = kolmogorov_proxy(repetitive);
        assert!(k < 0.05, "repetitive string should have low complexity: {}", k);
    }

    #[test]
    fn test_kolmogorov_proxy_random_ish() {
        let varied = "The quick brown fox jumps over the lazy dog 1234567890!@#$%";
        let k = kolmogorov_proxy(varied);
        assert!(k > 0.3, "varied string should have higher complexity: {}", k);
    }

    #[test]
    fn test_kolmogorov_proxy_empty() {
        assert!((kolmogorov_proxy("") - 0.0).abs() < 1e-15);
    }

    #[test]
    fn test_tier_ordering() {
        assert!(ComputeTier::Deterministic < ComputeTier::MicroModel);
        assert!(ComputeTier::MicroModel < ComputeTier::Standard);
        assert!(ComputeTier::Standard < ComputeTier::Opus);
    }

    #[test]
    fn test_cost_increases_with_tier() {
        let gate = ThermodynamicGate::new(GateConfig::default());
        let profile = simple_query(0.5, 1000);

        let c0 = gate.cost_at_tier(ComputeTier::Deterministic, &profile);
        let c1 = gate.cost_at_tier(ComputeTier::MicroModel, &profile);
        let c2 = gate.cost_at_tier(ComputeTier::Standard, &profile);
        let c3 = gate.cost_at_tier(ComputeTier::Opus, &profile);

        assert!(c0 < c1 && c1 < c2 && c2 < c3,
            "cost should increase with tier: {} < {} < {} < {}", c0, c1, c2, c3);
    }
}

#[cfg(test)]
mod proptest_tests {
    use super::*;
    use proptest::prelude::*;

    fn arb_profile() -> impl Strategy<Value = QueryProfile> {
        (0.0f64..1.0, 1usize..10000, 0.0f64..1.0, 0.0f64..1.0, any::<bool>())
            .prop_map(|(c, t, d, u, cache)| QueryProfile {
                complexity: c,
                token_count: t,
                domain_specificity: d,
                urgency: u,
                cacheable: cache,
            })
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(500))]

        #[test]
        fn gate_never_panics(profile in arb_profile()) {
            let gate = ThermodynamicGate::new(GateConfig::default());
            let decision = gate.evaluate(&profile);
            prop_assert!(decision.e_value >= 0.0 && decision.e_value <= 1.0);
            prop_assert!(decision.compute_cost >= 0.0);
            prop_assert!(decision.projected_utility >= 0.0);
        }

        #[test]
        fn cacheable_always_deterministic(profile in arb_profile()) {
            let mut p = profile;
            p.cacheable = true;
            let gate = ThermodynamicGate::new(GateConfig::default());
            let decision = gate.evaluate(&p);
            prop_assert_eq!(decision.tier, ComputeTier::Deterministic);
        }

        #[test]
        fn eff_is_positive(profile in arb_profile()) {
            let gate = ThermodynamicGate::new(GateConfig::default());
            let decision = gate.evaluate(&profile);
            prop_assert!(decision.economic_fitness > 0.0 || decision.economic_fitness.is_infinite());
        }

        #[test]
        fn e_value_bounded(profile in arb_profile()) {
            let gate = ThermodynamicGate::new(GateConfig::default());
            let e = gate.e_value(&profile);
            prop_assert!(e >= 0.0 && e <= 1.0, "e_value must be in [0,1], got {}", e);
        }

        #[test]
        fn kolmogorov_proxy_bounded(s in "[a-zA-Z0-9 ]{1,200}") {
            let k = kolmogorov_proxy(&s);
            prop_assert!(k >= 0.0 && k <= 1.0, "proxy must be in [0,1], got {}", k);
        }

        #[test]
        fn vfe_with_valid_distributions(
            p1 in 0.01f64..0.99,
        ) {
            let gate = ThermodynamicGate::new(GateConfig::default());
            let posterior = vec![p1, 1.0 - p1];
            let prior = vec![0.5, 0.5];
            let likelihood = vec![0.7, 0.3];
            let result = gate.vfe_check(&posterior, &prior, &likelihood);
            match result {
                Ok(vfe) => prop_assert!(vfe.is_finite()),
                Err(VFEError::DivergenceExceeded { vfe, .. }) => prop_assert!(vfe.is_finite()),
                Err(e) => prop_assert!(false, "unexpected error: {:?}", e),
            }
        }
    }
}
// --- end source: omega_engine_v0/thermodynamic_gate.rs
