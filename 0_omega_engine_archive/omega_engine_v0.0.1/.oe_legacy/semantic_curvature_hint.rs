
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ReasoningTopology {
    Linear,
    Branching,
    Cyclic,
    Flat,
    Unknown,
}

impl ReasoningTopology {
    pub fn as_str(&self) -> &'static str {
        match self {
            ReasoningTopology::Linear => "linear",
            ReasoningTopology::Branching => "branching",
            ReasoningTopology::Cyclic => "cyclic",
            ReasoningTopology::Flat => "flat",
            ReasoningTopology::Unknown => "unknown",
        }
    }
}

impl std::fmt::Display for ReasoningTopology {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.as_str())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum CurvatureTrend {
    Rising,
    Falling,
    Stable,
    Unknown,
}

impl CurvatureTrend {
    pub fn as_str(&self) -> &'static str {
        match self {
            CurvatureTrend::Rising => "rising",
            CurvatureTrend::Falling => "falling",
            CurvatureTrend::Stable => "stable",
            CurvatureTrend::Unknown => "unknown",
        }
    }
}

impl std::fmt::Display for CurvatureTrend {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.as_str())
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SemanticCurvatureHint {
    pub curvature: f64,

    pub entropy: f64,

    pub dominant_failure: String,

    pub forbidden_topology: ReasoningTopology,

    pub preferred_topology: ReasoningTopology,

    pub curvature_trend: CurvatureTrend,

    pub obstruction_density: f64,

    pub mc_verdict: String,
}

impl Default for SemanticCurvatureHint {
    fn default() -> Self {
        Self {
            curvature: 0.0,
            entropy: 0.0,
            dominant_failure: "none".to_string(),
            forbidden_topology: ReasoningTopology::Unknown,
            preferred_topology: ReasoningTopology::Linear,
            curvature_trend: CurvatureTrend::Unknown,
            obstruction_density: 0.0,
            mc_verdict: "Diamond".to_string(),
        }
    }
}

impl SemanticCurvatureHint {
    pub fn from_diagnostics(
        curvature: f64,
        entropy: f64,
        dominant_failure: &str,
        h1_dim: usize,
        previous_curvature: Option<f64>,
    ) -> Self {
        let curvature = curvature.clamp(0.0, 1.0);
        let entropy = entropy.clamp(0.0, 1.0);

        let (forbidden, preferred) = Self::classify_topology_static(curvature, entropy);
        let trend = Self::detect_trend(curvature, previous_curvature);

        let obstruction_density = if h1_dim == 0 {
            0.0
        } else {
            (h1_dim as f64).min(10.0) / 10.0
        };

        let mc_verdict = match () {
            _ if obstruction_density < 0.1 && curvature < 0.3 => "Diamond",
            _ if obstruction_density < 0.5 || curvature < 0.6 => "GaugeFixable",
            _ => "Obstructed",
        }
        .to_string();

        Self {
            curvature,
            entropy,
            dominant_failure: dominant_failure.to_string(),
            forbidden_topology: forbidden,
            preferred_topology: preferred,
            curvature_trend: trend,
            obstruction_density,
            mc_verdict,
        }
    }

    pub fn classify_topology(&self) -> (ReasoningTopology, ReasoningTopology) {
        Self::classify_topology_static(self.curvature, self.entropy)
    }

    fn classify_topology_static(
        curvature: f64,
        entropy: f64,
    ) -> (ReasoningTopology, ReasoningTopology) {
        let low_entropy = entropy < 0.3;

        match () {
            _ if curvature < 0.2 => (ReasoningTopology::Unknown, ReasoningTopology::Linear),
            _ if curvature < 0.5 => match low_entropy {
                true => (ReasoningTopology::Unknown, ReasoningTopology::Linear), // narrow
                false => (ReasoningTopology::Unknown, ReasoningTopology::Branching), // diverse
            },
            _ if curvature < 0.8 => match low_entropy {
                true => (ReasoningTopology::Linear, ReasoningTopology::Branching), // trapped
                false => (ReasoningTopology::Linear, ReasoningTopology::Cyclic),   // exploring
            },
            _ => match low_entropy {
                true => (ReasoningTopology::Linear, ReasoningTopology::Branching), // attractor trap
                false => (ReasoningTopology::Linear, ReasoningTopology::Cyclic),   // chaotic
            },
        }
    }

    fn detect_trend(current: f64, previous: Option<f64>) -> CurvatureTrend {
        const STABILITY_THRESHOLD: f64 = 0.05;

        match previous {
            None => CurvatureTrend::Unknown,
            Some(prev) => {
                let delta = current - prev;
                if delta.abs() < STABILITY_THRESHOLD {
                    CurvatureTrend::Stable
                } else if delta > 0.0 {
                    CurvatureTrend::Rising
                } else {
                    CurvatureTrend::Falling
                }
            }
        }
    }

    pub fn to_yaml_hint(&self) -> String {
        let mut lines = Vec::with_capacity(10);
        lines.push("search_diagnostics:".to_string());
        lines.push(format!("  curvature: {:.2}", self.curvature));
        lines.push(format!("  entropy: {:.2}", self.entropy));
        lines.push(format!("  dominant_failure: {}", self.dominant_failure));

        if self.forbidden_topology != ReasoningTopology::Unknown {
            lines.push(format!("  forbidden_topology: {}", self.forbidden_topology));
        }

        lines.push(format!("  preferred_topology: {}", self.preferred_topology));
        lines.push(format!("  curvature_trend: {}", self.curvature_trend));

        if self.obstruction_density > 0.001 {
            lines.push(format!(
                "  obstruction_density: {:.2}",
                self.obstruction_density
            ));
        }

        if self.mc_verdict != "Diamond" {
            lines.push(format!("  mc_verdict: {}", self.mc_verdict));
        }

        lines.join("\n")
    }

    pub fn interpret(&self) -> String {
        let regime = self.regime_label();
        let mut parts = Vec::new();

        parts.push(format!(
            "Reasoning state: {} (curvature={:.2}, entropy={:.2})",
            regime, self.curvature, self.entropy
        ));

        if self.forbidden_topology != ReasoningTopology::Unknown {
            parts.push(format!("Avoid {} paths.", self.forbidden_topology));
        }

        parts.push(format!("Try {} exploration.", self.preferred_topology));

        if self.dominant_failure != "none" {
            parts.push(format!("Watch for {}.", self.dominant_failure));
        }

        parts.join(" ")
    }

    fn regime_label(&self) -> &'static str {
        let low_entropy = self.entropy < 0.3;

        match () {
            _ if self.curvature < 0.2 => "flat/stable",
            _ if self.curvature < 0.5 => match low_entropy {
                true => "mild, narrow",
                false => "mild, diverse",
            },
            _ if self.curvature < 0.8 => match low_entropy {
                true => "unstable, trapped",
                false => "unstable, exploring",
            },
            _ => match low_entropy {
                true => "attractor trap",
                false => "chaotic",
            },
        }
    }

    pub fn token_count(&self) -> usize {
        let yaml = self.to_yaml_hint();
        yaml.len().div_ceil(4)
    }

    pub fn healthy() -> Self {
        Self {
            curvature: 0.1,
            entropy: 0.2,
            dominant_failure: "none".to_string(),
            forbidden_topology: ReasoningTopology::Unknown,
            preferred_topology: ReasoningTopology::Linear,
            curvature_trend: CurvatureTrend::Stable,
            obstruction_density: 0.0,
            mc_verdict: "Diamond".to_string(),
        }
    }

    pub fn critical(failure: &str) -> Self {
        Self {
            curvature: 0.9,
            entropy: 0.1,
            dominant_failure: failure.to_string(),
            forbidden_topology: ReasoningTopology::Linear,
            preferred_topology: ReasoningTopology::Branching,
            curvature_trend: CurvatureTrend::Rising,
            obstruction_density: 0.8,
            mc_verdict: "Obstructed".to_string(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_from_diagnostics_flat_stable() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.1, 0.5, "none", 0, None);

        assert!(hint.curvature < 0.2);
        assert_eq!(hint.forbidden_topology, ReasoningTopology::Unknown);
        assert_eq!(hint.preferred_topology, ReasoningTopology::Linear);
        assert_eq!(hint.regime_label(), "flat/stable");
    }

    #[test]
    fn test_from_diagnostics_mild_narrow() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.35, 0.2, "none", 0, None);

        assert!(hint.curvature >= 0.2 && hint.curvature < 0.5);
        assert!(hint.entropy < 0.3);
        assert_eq!(hint.forbidden_topology, ReasoningTopology::Unknown);
        assert_eq!(hint.preferred_topology, ReasoningTopology::Linear);
        assert_eq!(hint.regime_label(), "mild, narrow");
    }

    #[test]
    fn test_from_diagnostics_mild_diverse() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.35, 0.5, "none", 0, None);

        assert!(hint.curvature >= 0.2 && hint.curvature < 0.5);
        assert!(hint.entropy > 0.3);
        assert_eq!(hint.forbidden_topology, ReasoningTopology::Unknown);
        assert_eq!(hint.preferred_topology, ReasoningTopology::Branching);
        assert_eq!(hint.regime_label(), "mild, diverse");
    }

    #[test]
    fn test_from_diagnostics_unstable_trapped() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.65, 0.2, "attractor_loop", 2, None);

        assert!(hint.curvature >= 0.5 && hint.curvature < 0.8);
        assert!(hint.entropy < 0.3);
        assert_eq!(hint.forbidden_topology, ReasoningTopology::Linear);
        assert_eq!(hint.preferred_topology, ReasoningTopology::Branching);
        assert_eq!(hint.regime_label(), "unstable, trapped");
    }

    #[test]
    fn test_from_diagnostics_unstable_exploring() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.65, 0.5, "divergence", 1, None);

        assert!(hint.curvature >= 0.5 && hint.curvature < 0.8);
        assert!(hint.entropy > 0.3);
        assert_eq!(hint.forbidden_topology, ReasoningTopology::Linear);
        assert_eq!(hint.preferred_topology, ReasoningTopology::Cyclic);
        assert_eq!(hint.regime_label(), "unstable, exploring");
    }

    #[test]
    fn test_from_diagnostics_attractor_trap() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.85, 0.2, "conceptual_loop", 5, None);

        assert!(hint.curvature >= 0.8);
        assert!(hint.entropy < 0.3);
        assert_eq!(hint.forbidden_topology, ReasoningTopology::Linear);
        assert_eq!(hint.preferred_topology, ReasoningTopology::Branching);
        assert_eq!(hint.regime_label(), "attractor trap");
    }

    #[test]
    fn test_from_diagnostics_chaotic() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.85, 0.5, "entropy_spike", 3, None);

        assert!(hint.curvature >= 0.8);
        assert!(hint.entropy > 0.3);
        assert_eq!(hint.forbidden_topology, ReasoningTopology::Linear);
        assert_eq!(hint.preferred_topology, ReasoningTopology::Cyclic);
        assert_eq!(hint.regime_label(), "chaotic");
    }

    #[test]
    fn test_to_yaml_hint_structure() {
        let hint =
            SemanticCurvatureHint::from_diagnostics(0.65, 0.45, "H1_detachment", 2, Some(0.55));
        let yaml = hint.to_yaml_hint();

        assert!(yaml.starts_with("search_diagnostics:"));
        assert!(yaml.contains("curvature:"));
        assert!(yaml.contains("entropy:"));
        assert!(yaml.contains("dominant_failure:"));
        assert!(yaml.contains("preferred_topology:"));
        assert!(yaml.contains("curvature_trend:"));

        assert!(yaml.contains("curvature: 0.65"));
        assert!(yaml.contains("entropy: 0.45"));
        assert!(yaml.contains("dominant_failure: H1_detachment"));
    }

    #[test]
    fn test_to_yaml_hint_omits_unknown_forbidden() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.1, 0.2, "none", 0, None);
        let yaml = hint.to_yaml_hint();

        assert!(!yaml.contains("forbidden_topology:"));
    }

    #[test]
    fn test_to_yaml_hint_includes_forbidden_when_meaningful() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.85, 0.2, "trap", 3, None);
        let yaml = hint.to_yaml_hint();

        assert!(yaml.contains("forbidden_topology: linear"));
    }

    #[test]
    fn test_to_yaml_hint_omits_diamond_verdict() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.1, 0.2, "none", 0, None);
        let yaml = hint.to_yaml_hint();

        assert!(!yaml.contains("mc_verdict:"));
    }

    #[test]
    fn test_to_yaml_hint_includes_non_diamond_verdict() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.85, 0.2, "trap", 8, None);
        let yaml = hint.to_yaml_hint();

        assert!(yaml.contains("mc_verdict:"));
    }

    #[test]
    fn test_interpret_flat_stable() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.1, 0.2, "none", 0, None);
        let interp = hint.interpret();

        assert!(interp.contains("flat/stable"));
        assert!(interp.contains("Try linear exploration"));
        assert!(!interp.contains("Avoid")); // No forbidden topology
    }

    #[test]
    fn test_interpret_mild_narrow() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.35, 0.2, "none", 0, None);
        let interp = hint.interpret();

        assert!(interp.contains("mild, narrow"));
        assert!(interp.contains("linear"));
    }

    #[test]
    fn test_interpret_mild_diverse() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.35, 0.5, "none", 0, None);
        let interp = hint.interpret();

        assert!(interp.contains("mild, diverse"));
        assert!(interp.contains("branching"));
    }

    #[test]
    fn test_interpret_unstable_trapped() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.65, 0.2, "loop_detected", 2, None);
        let interp = hint.interpret();

        assert!(interp.contains("unstable, trapped"));
        assert!(interp.contains("Avoid linear"));
        assert!(interp.contains("branching"));
        assert!(interp.contains("loop_detected"));
    }

    #[test]
    fn test_interpret_unstable_exploring() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.65, 0.5, "none", 1, None);
        let interp = hint.interpret();

        assert!(interp.contains("unstable, exploring"));
        assert!(interp.contains("cyclic"));
    }

    #[test]
    fn test_interpret_attractor_trap() {
        let hint =
            SemanticCurvatureHint::from_diagnostics(0.85, 0.2, "conceptual_attractor", 5, None);
        let interp = hint.interpret();

        assert!(interp.contains("attractor trap"));
        assert!(interp.contains("Avoid linear"));
        assert!(interp.contains("conceptual_attractor"));
    }

    #[test]
    fn test_interpret_chaotic() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.85, 0.5, "entropy_overflow", 3, None);
        let interp = hint.interpret();

        assert!(interp.contains("chaotic"));
        assert!(interp.contains("cyclic"));
    }

    #[test]
    fn test_classify_topology_boundary_cases() {
        let (_f1, p1) = SemanticCurvatureHint::classify_topology_static(0.19, 0.5);
        let (_f2, p2) = SemanticCurvatureHint::classify_topology_static(0.21, 0.5);

        assert_eq!(p1, ReasoningTopology::Linear); // < 0.2
        assert_eq!(p2, ReasoningTopology::Branching); // >= 0.2, entropy > 0.3

        let (f3, _p3) = SemanticCurvatureHint::classify_topology_static(0.49, 0.2);
        let (f4, _p4) = SemanticCurvatureHint::classify_topology_static(0.51, 0.2);

        assert_eq!(f3, ReasoningTopology::Unknown); // < 0.5
        assert_eq!(f4, ReasoningTopology::Linear); // >= 0.5

        let (_f5, p5) = SemanticCurvatureHint::classify_topology_static(0.79, 0.5);
        let (_f6, p6) = SemanticCurvatureHint::classify_topology_static(0.81, 0.5);

        assert_eq!(p5, ReasoningTopology::Cyclic);
        assert_eq!(p6, ReasoningTopology::Cyclic); // Same for high curvature + high entropy
    }

    #[test]
    fn test_classify_topology_entropy_boundary() {
        let (_, p1) = SemanticCurvatureHint::classify_topology_static(0.6, 0.29);
        let (_, p2) = SemanticCurvatureHint::classify_topology_static(0.6, 0.31);

        assert_eq!(p1, ReasoningTopology::Branching); // entropy < 0.3
        assert_eq!(p2, ReasoningTopology::Cyclic); // entropy > 0.3
    }

    #[test]
    fn test_curvature_trend_rising() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.5, 0.3, "none", 0, Some(0.3));

        assert_eq!(hint.curvature_trend, CurvatureTrend::Rising);
    }

    #[test]
    fn test_curvature_trend_falling() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.3, 0.3, "none", 0, Some(0.5));

        assert_eq!(hint.curvature_trend, CurvatureTrend::Falling);
    }

    #[test]
    fn test_curvature_trend_stable() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.5, 0.3, "none", 0, Some(0.48));

        assert_eq!(hint.curvature_trend, CurvatureTrend::Stable);
    }

    #[test]
    fn test_curvature_trend_unknown() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.5, 0.3, "none", 0, None);

        assert_eq!(hint.curvature_trend, CurvatureTrend::Unknown);
    }

    #[test]
    fn test_curvature_trend_stability_threshold() {
        let stable = SemanticCurvatureHint::from_diagnostics(0.5, 0.3, "none", 0, Some(0.451));
        let rising = SemanticCurvatureHint::from_diagnostics(0.5, 0.3, "none", 0, Some(0.449));

        assert_eq!(stable.curvature_trend, CurvatureTrend::Stable); // 0.049 delta
        assert_eq!(rising.curvature_trend, CurvatureTrend::Rising); // 0.051 delta
    }

    #[test]
    fn test_token_count_under_50() {
        let test_cases = [
            (0.1, 0.2),  // flat/stable
            (0.35, 0.2), // mild, narrow
            (0.35, 0.5), // mild, diverse
            (0.65, 0.2), // unstable, trapped
            (0.65, 0.5), // unstable, exploring
            (0.85, 0.2), // attractor trap
            (0.85, 0.5), // chaotic
        ];

        for (curv, ent) in test_cases {
            let hint =
                SemanticCurvatureHint::from_diagnostics(curv, ent, "test_failure", 3, Some(0.4));
            let tokens = hint.token_count();

            assert!(
                tokens < 50,
                "Token count {} >= 50 for curvature={}, entropy={}",
                tokens,
                curv,
                ent
            );
        }
    }

    #[test]
    fn test_token_count_minimal_hint() {
        let hint = SemanticCurvatureHint::healthy();
        let tokens = hint.token_count();

        assert!(tokens < 30, "Minimal hint token count {} >= 30", tokens);
    }

    #[test]
    fn test_token_count_maximal_hint() {
        let hint = SemanticCurvatureHint {
            curvature: 0.87,
            entropy: 0.43,
            dominant_failure: "H1_semantic_detachment_with_long_name".to_string(),
            forbidden_topology: ReasoningTopology::Linear,
            preferred_topology: ReasoningTopology::Cyclic,
            curvature_trend: CurvatureTrend::Rising,
            obstruction_density: 0.75,
            mc_verdict: "GaugeFixable".to_string(),
        };

        let tokens = hint.token_count();
        assert!(tokens < 50, "Maximal hint token count {} >= 50", tokens);
    }

    #[test]
    fn test_serialization_roundtrip() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.65, 0.45, "test", 2, Some(0.5));
        let json = serde_json::to_string(&hint).unwrap();
        let deserialized: SemanticCurvatureHint = serde_json::from_str(&json).unwrap();

        assert_eq!(hint, deserialized);
    }

    #[test]
    fn test_clamping() {
        let hint = SemanticCurvatureHint::from_diagnostics(1.5, -0.5, "test", 0, None);

        assert_eq!(hint.curvature, 1.0);
        assert_eq!(hint.entropy, 0.0);
    }

    #[test]
    fn test_h1_dim_to_obstruction_density() {
        let hint0 = SemanticCurvatureHint::from_diagnostics(0.5, 0.5, "test", 0, None);
        let hint5 = SemanticCurvatureHint::from_diagnostics(0.5, 0.5, "test", 5, None);
        let hint10 = SemanticCurvatureHint::from_diagnostics(0.5, 0.5, "test", 10, None);
        let hint15 = SemanticCurvatureHint::from_diagnostics(0.5, 0.5, "test", 15, None);

        assert_eq!(hint0.obstruction_density, 0.0);
        assert_eq!(hint5.obstruction_density, 0.5);
        assert_eq!(hint10.obstruction_density, 1.0);
        assert_eq!(hint15.obstruction_density, 1.0); // Capped at 10
    }

    #[test]
    fn test_mc_verdict_diamond() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.2, 0.2, "none", 0, None);
        assert_eq!(hint.mc_verdict, "Diamond");
    }

    #[test]
    fn test_mc_verdict_gauge_fixable() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.5, 0.5, "test", 3, None);
        assert_eq!(hint.mc_verdict, "GaugeFixable");
    }

    #[test]
    fn test_mc_verdict_obstructed() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.9, 0.5, "severe", 8, None);
        assert_eq!(hint.mc_verdict, "Obstructed");
    }

    #[test]
    fn test_healthy_factory() {
        let hint = SemanticCurvatureHint::healthy();

        assert!(hint.curvature < 0.2);
        assert_eq!(hint.dominant_failure, "none");
        assert_eq!(hint.mc_verdict, "Diamond");
        assert_eq!(hint.curvature_trend, CurvatureTrend::Stable);
    }

    #[test]
    fn test_critical_factory() {
        let hint = SemanticCurvatureHint::critical("catastrophic_failure");

        assert!(hint.curvature > 0.8);
        assert_eq!(hint.dominant_failure, "catastrophic_failure");
        assert_eq!(hint.mc_verdict, "Obstructed");
        assert_eq!(hint.curvature_trend, CurvatureTrend::Rising);
        assert_eq!(hint.forbidden_topology, ReasoningTopology::Linear);
    }

    #[test]
    fn test_default() {
        let hint = SemanticCurvatureHint::default();

        assert_eq!(hint.curvature, 0.0);
        assert_eq!(hint.entropy, 0.0);
        assert_eq!(hint.dominant_failure, "none");
        assert_eq!(hint.mc_verdict, "Diamond");
    }

    #[test]
    fn test_display_traits() {
        assert_eq!(format!("{}", ReasoningTopology::Linear), "linear");
        assert_eq!(format!("{}", ReasoningTopology::Branching), "branching");
        assert_eq!(format!("{}", ReasoningTopology::Cyclic), "cyclic");
        assert_eq!(format!("{}", ReasoningTopology::Flat), "flat");
        assert_eq!(format!("{}", ReasoningTopology::Unknown), "unknown");

        assert_eq!(format!("{}", CurvatureTrend::Rising), "rising");
        assert_eq!(format!("{}", CurvatureTrend::Falling), "falling");
        assert_eq!(format!("{}", CurvatureTrend::Stable), "stable");
        assert_eq!(format!("{}", CurvatureTrend::Unknown), "unknown");
    }

    #[test]
    fn test_classify_topology_method() {
        let hint = SemanticCurvatureHint::from_diagnostics(0.65, 0.45, "test", 2, None);
        let (forbidden, preferred) = hint.classify_topology();

        assert_eq!(forbidden, ReasoningTopology::Linear);
        assert_eq!(preferred, ReasoningTopology::Cyclic);
    }
}
