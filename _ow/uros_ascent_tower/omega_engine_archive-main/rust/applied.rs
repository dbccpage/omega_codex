// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t3_logic_computation__applied.rs bytes=10800 sha256=13b37008811b206dc1ca2178cb868a858f27663147ede720ccc433e750548f52
//! Applied CS/AI Limits (Bounties 239-247)
//!
//! B-239: Hash breakability
//! B-240: Fluid dynamics uncomputability
//! B-241: QEC threshold
//! B-242: AGI definition
//! B-243: Backpropagation hallucination
//! B-244: Zero-day topology
//! B-245: BFT consensus
//! B-246: Data structures as manifolds
//! B-247: Context window limits

/// B-239: Hash breakability.
#[derive(Debug, Clone)]
pub struct HashFunction {
    pub name: String,
    pub digest_bits: usize,
    pub known_collision_bits: usize,
}

#[derive(Debug, Clone, PartialEq)]
pub enum HashVerdict {
    Secure {
        security_margin_bits: usize,
    },
    Torn {
        effective_bits: usize,
        h1_class: String,
    },
}

pub fn hash_breakability(h: &HashFunction) -> HashVerdict {
    let effective = h.digest_bits / 2; // birthday bound
    match h.known_collision_bits < effective {
        true => HashVerdict::Secure {
            security_margin_bits: effective - h.known_collision_bits,
        },
        false => HashVerdict::Torn {
            effective_bits: h.known_collision_bits,
            h1_class: format!(
                "Collision at {}-bit: H1 tear in {}",
                h.known_collision_bits, h.name
            ),
        },
    }
}

/// B-240: Fluid dynamics uncomputability.
#[derive(Debug, Clone)]
pub struct FluidSystem {
    pub reynolds_number: f64,
    pub spatial_resolution: f64,
    pub kolmogorov_scale: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum FluidVerdict {
    Computable { grid_ratio: f64 },
    Uncomputable { required_cells: f64, reason: String },
}

pub fn fluid_computability(sys: &FluidSystem) -> FluidVerdict {
    let grid_ratio = sys.spatial_resolution / sys.kolmogorov_scale.max(1e-30);
    let required_cells = sys.reynolds_number.powf(9.0 / 4.0);
    match grid_ratio <= 1.0 {
        true => FluidVerdict::Computable { grid_ratio },
        false => FluidVerdict::Uncomputable {
            required_cells,
            reason: format!(
                "Re={:.0}: DNS requires ~{:.0} cells",
                sys.reynolds_number, required_cells
            ),
        },
    }
}

/// B-241: QEC threshold.
#[derive(Debug, Clone)]
pub struct QecSystem {
    pub physical_error_rate: f64,
    pub correction_bandwidth: f64,
    pub code_distance: usize,
}

#[derive(Debug, Clone, PartialEq)]
pub enum QecVerdict {
    BelowThreshold { margin: f64 },
    AboveThreshold { excess: f64 },
}

pub fn qec_threshold(sys: &QecSystem) -> QecVerdict {
    let threshold = sys.correction_bandwidth / sys.code_distance as f64;
    match sys.physical_error_rate < threshold {
        true => QecVerdict::BelowThreshold {
            margin: threshold - sys.physical_error_rate,
        },
        false => QecVerdict::AboveThreshold {
            excess: sys.physical_error_rate - threshold,
        },
    }
}

/// B-242: AGI definition.
#[derive(Debug, Clone)]
pub struct IntelligenceSystem {
    pub latent_dimensions: usize,
    pub can_self_modify: bool,
    pub max_cohomology_degree: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AgiVerdict {
    BoundedIntelligence { max_degree: usize },
    GeneralIntelligence,
}

pub fn agi_classification(sys: &IntelligenceSystem) -> AgiVerdict {
    match sys.can_self_modify && sys.max_cohomology_degree == usize::MAX {
        true => AgiVerdict::GeneralIntelligence,
        false => AgiVerdict::BoundedIntelligence {
            max_degree: sys.max_cohomology_degree,
        },
    }
}

/// B-243: Backpropagation hallucination.
#[derive(Debug, Clone)]
pub struct NeuralNetwork {
    pub parameter_count: usize,
    pub training_manifold_dim: usize,
    pub input_manifold_dim: usize,
    pub has_autopoietic_loop: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HallucinationVerdict {
    Faithful,
    WillHallucinate { dimension_gap: usize },
}

pub fn hallucination_check(nn: &NeuralNetwork) -> HallucinationVerdict {
    match nn.input_manifold_dim > nn.training_manifold_dim && !nn.has_autopoietic_loop {
        true => HallucinationVerdict::WillHallucinate {
            dimension_gap: nn.input_manifold_dim - nn.training_manifold_dim,
        },
        false => HallucinationVerdict::Faithful,
    }
}

/// B-244: Zero-day topology.
#[derive(Debug, Clone)]
pub struct CodeSurface {
    pub lines_of_code: usize,
    pub cyclomatic_complexity: usize,
    pub attack_surface_area: f64,
    pub formal_verification_coverage: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ZeroDayVerdict {
    Hardened { residual_risk: f64 },
    Vulnerable { tear_probability: f64 },
}

pub fn zero_day_analysis(surface: &CodeSurface) -> ZeroDayVerdict {
    let residual = surface.attack_surface_area * (1.0 - surface.formal_verification_coverage);
    match residual < 0.001 {
        true => ZeroDayVerdict::Hardened {
            residual_risk: residual,
        },
        false => ZeroDayVerdict::Vulnerable {
            tear_probability: residual,
        },
    }
}

/// B-245: BFT consensus.
#[derive(Debug, Clone)]
pub struct ConsensusNetwork {
    pub total_nodes: usize,
    pub byzantine_nodes: usize,
    pub overlap_fraction: f64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BftVerdict {
    ConsensusAchievable,
    ConsensusImpossible { reason: String },
}

pub fn bft_consensus(net: &ConsensusNetwork) -> BftVerdict {
    match net.total_nodes > 3 * net.byzantine_nodes {
        true => BftVerdict::ConsensusAchievable,
        false => BftVerdict::ConsensusImpossible {
            reason: format!(
                "n={} <= 3f={}: H1 tear",
                net.total_nodes,
                3 * net.byzantine_nodes
            ),
        },
    }
}

/// B-246: Data structures as manifolds.
#[derive(Debug, Clone)]
pub struct DataManifold {
    pub name: String,
    pub topological_dimension: usize,
    pub euler_characteristic: i64,
    pub genus: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ManifoldVerdict {
    Flat { dimension: usize },
    Curved { genus: usize },
}

pub fn classify_data_manifold(m: &DataManifold) -> ManifoldVerdict {
    match m.genus == 0 {
        true => ManifoldVerdict::Flat {
            dimension: m.topological_dimension,
        },
        false => ManifoldVerdict::Curved { genus: m.genus },
    }
}

/// B-247: Context window limits.
#[derive(Debug, Clone)]
pub struct ContextWindow {
    pub window_size_tokens: usize,
    pub input_tokens: usize,
    pub attention_memory_bytes: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContextVerdict {
    WithinBounds,
    Overflow { excess_tokens: usize },
}

pub fn context_window_check(ctx: &ContextWindow) -> ContextVerdict {
    match ctx.input_tokens <= ctx.window_size_tokens {
        true => ContextVerdict::WithinBounds,
        false => ContextVerdict::Overflow {
            excess_tokens: ctx.input_tokens - ctx.window_size_tokens,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_hash_secure() {
        let sha = HashFunction {
            name: "SHA-256".into(),
            digest_bits: 256,
            known_collision_bits: 0,
        };
        assert!(matches!(
            hash_breakability(&sha),
            HashVerdict::Secure { .. }
        ));
    }

    #[test]
    fn test_hash_torn() {
        let md5 = HashFunction {
            name: "MD5".into(),
            digest_bits: 128,
            known_collision_bits: 64,
        };
        assert!(matches!(hash_breakability(&md5), HashVerdict::Torn { .. }));
    }

    #[test]
    fn test_bft_achievable() {
        let net = ConsensusNetwork {
            total_nodes: 10,
            byzantine_nodes: 3,
            overlap_fraction: 0.5,
        };
        assert_eq!(bft_consensus(&net), BftVerdict::ConsensusAchievable);
    }

    #[test]
    fn test_bft_impossible() {
        let net = ConsensusNetwork {
            total_nodes: 9,
            byzantine_nodes: 3,
            overlap_fraction: 0.3,
        };
        assert!(matches!(
            bft_consensus(&net),
            BftVerdict::ConsensusImpossible { .. }
        ));
    }

    #[test]
    fn test_hallucination_geometry() {
        let nn = NeuralNetwork {
            parameter_count: 175_000_000_000,
            training_manifold_dim: 100,
            input_manifold_dim: 500,
            has_autopoietic_loop: false,
        };
        match hallucination_check(&nn) {
            HallucinationVerdict::WillHallucinate { dimension_gap } => {
                assert_eq!(dimension_gap, 400);
            }
            other => panic!("Expected hallucination, got {:?}", other),
        }
    }

    #[test]
    fn test_agi_bounded() {
        let llm = IntelligenceSystem {
            latent_dimensions: 12288,
            can_self_modify: false,
            max_cohomology_degree: 0,
        };
        assert!(matches!(
            agi_classification(&llm),
            AgiVerdict::BoundedIntelligence { .. }
        ));
    }

    #[test]
    fn test_qec_below_threshold() {
        let sys = QecSystem {
            physical_error_rate: 0.001,
            correction_bandwidth: 0.1,
            code_distance: 7,
        };
        assert!(matches!(
            qec_threshold(&sys),
            QecVerdict::BelowThreshold { .. }
        ));
    }

    #[test]
    fn test_context_overflow() {
        let ctx = ContextWindow {
            window_size_tokens: 128_000,
            input_tokens: 200_000,
            attention_memory_bytes: 0,
        };
        match context_window_check(&ctx) {
            ContextVerdict::Overflow { excess_tokens } => assert_eq!(excess_tokens, 72_000),
            other => panic!("Expected Overflow, got {:?}", other),
        }
    }

    #[test]
    fn test_zero_day_hardened() {
        let code = CodeSurface {
            lines_of_code: 10_000,
            cyclomatic_complexity: 50,
            attack_surface_area: 0.01,
            formal_verification_coverage: 0.95,
        };
        assert!(matches!(
            zero_day_analysis(&code),
            ZeroDayVerdict::Hardened { .. }
        ));
    }

    #[test]
    fn test_fluid_uncomputable() {
        let turb = FluidSystem {
            reynolds_number: 1e6,
            spatial_resolution: 100.0,
            kolmogorov_scale: 0.001,
        };
        assert!(matches!(
            fluid_computability(&turb),
            FluidVerdict::Uncomputable { .. }
        ));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l040__vol_iv_t3_logic_computation__applied.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__applied.rs bytes=10143 sha256=565c358eaf19c54bbb038061c1375986bb89d193c8cbd23414368f5af4495f56

#[derive(Debug, Clone)]
pub struct HashFunction {
    pub name: String,
    pub digest_bits: usize,
    pub known_collision_bits: usize,
}

#[derive(Debug, Clone, PartialEq)]
pub enum HashVerdict {
    Secure {
        security_margin_bits: usize,
    },
    Torn {
        effective_bits: usize,
        h1_class: String,
    },
}

pub fn hash_breakability(h: &HashFunction) -> HashVerdict {
    let effective = h.digest_bits / 2; // birthday bound
    match h.known_collision_bits < effective {
        true => HashVerdict::Secure {
            security_margin_bits: effective - h.known_collision_bits,
        },
        false => HashVerdict::Torn {
            effective_bits: h.known_collision_bits,
            h1_class: format!(
                "Collision at {}-bit: H1 tear in {}",
                h.known_collision_bits, h.name
            ),
        },
    }
}

#[derive(Debug, Clone)]
pub struct FluidSystem {
    pub reynolds_number: f64,
    pub spatial_resolution: f64,
    pub kolmogorov_scale: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum FluidVerdict {
    Computable { grid_ratio: f64 },
    Uncomputable { required_cells: f64, reason: String },
}

pub fn fluid_computability(sys: &FluidSystem) -> FluidVerdict {
    let grid_ratio = sys.spatial_resolution / sys.kolmogorov_scale.max(1e-30);
    let required_cells = sys.reynolds_number.powf(9.0 / 4.0);
    match grid_ratio <= 1.0 {
        true => FluidVerdict::Computable { grid_ratio },
        false => FluidVerdict::Uncomputable {
            required_cells,
            reason: format!(
                "Re={:.0}: DNS requires ~{:.0} cells",
                sys.reynolds_number, required_cells
            ),
        },
    }
}

#[derive(Debug, Clone)]
pub struct QecSystem {
    pub physical_error_rate: f64,
    pub correction_bandwidth: f64,
    pub code_distance: usize,
}

#[derive(Debug, Clone, PartialEq)]
pub enum QecVerdict {
    BelowThreshold { margin: f64 },
    AboveThreshold { excess: f64 },
}

pub fn qec_threshold(sys: &QecSystem) -> QecVerdict {
    let threshold = sys.correction_bandwidth / sys.code_distance as f64;
    match sys.physical_error_rate < threshold {
        true => QecVerdict::BelowThreshold {
            margin: threshold - sys.physical_error_rate,
        },
        false => QecVerdict::AboveThreshold {
            excess: sys.physical_error_rate - threshold,
        },
    }
}

#[derive(Debug, Clone)]
pub struct IntelligenceSystem {
    pub latent_dimensions: usize,
    pub can_self_modify: bool,
    pub max_cohomology_degree: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AgiVerdict {
    BoundedIntelligence { max_degree: usize },
    GeneralIntelligence,
}

pub fn agi_classification(sys: &IntelligenceSystem) -> AgiVerdict {
    match sys.can_self_modify && sys.max_cohomology_degree == usize::MAX {
        true => AgiVerdict::GeneralIntelligence,
        false => AgiVerdict::BoundedIntelligence {
            max_degree: sys.max_cohomology_degree,
        },
    }
}

#[derive(Debug, Clone)]
pub struct NeuralNetwork {
    pub parameter_count: usize,
    pub training_manifold_dim: usize,
    pub input_manifold_dim: usize,
    pub has_autopoietic_loop: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum HallucinationVerdict {
    Faithful,
    WillHallucinate { dimension_gap: usize },
}

pub fn hallucination_check(nn: &NeuralNetwork) -> HallucinationVerdict {
    match nn.input_manifold_dim > nn.training_manifold_dim && !nn.has_autopoietic_loop {
        true => HallucinationVerdict::WillHallucinate {
            dimension_gap: nn.input_manifold_dim - nn.training_manifold_dim,
        },
        false => HallucinationVerdict::Faithful,
    }
}

#[derive(Debug, Clone)]
pub struct CodeSurface {
    pub lines_of_code: usize,
    pub cyclomatic_complexity: usize,
    pub attack_surface_area: f64,
    pub formal_verification_coverage: f64,
}

#[derive(Debug, Clone, PartialEq)]
pub enum ZeroDayVerdict {
    Hardened { residual_risk: f64 },
    Vulnerable { tear_probability: f64 },
}

pub fn zero_day_analysis(surface: &CodeSurface) -> ZeroDayVerdict {
    let residual = surface.attack_surface_area * (1.0 - surface.formal_verification_coverage);
    match residual < 0.001 {
        true => ZeroDayVerdict::Hardened {
            residual_risk: residual,
        },
        false => ZeroDayVerdict::Vulnerable {
            tear_probability: residual,
        },
    }
}

#[derive(Debug, Clone)]
pub struct ConsensusNetwork {
    pub total_nodes: usize,
    pub byzantine_nodes: usize,
    pub overlap_fraction: f64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BftVerdict {
    ConsensusAchievable,
    ConsensusImpossible { reason: String },
}

pub fn bft_consensus(net: &ConsensusNetwork) -> BftVerdict {
    match net.total_nodes > 3 * net.byzantine_nodes {
        true => BftVerdict::ConsensusAchievable,
        false => BftVerdict::ConsensusImpossible {
            reason: format!(
                "n={} <= 3f={}: H1 tear",
                net.total_nodes,
                3 * net.byzantine_nodes
            ),
        },
    }
}

#[derive(Debug, Clone)]
pub struct DataManifold {
    pub name: String,
    pub topological_dimension: usize,
    pub euler_characteristic: i64,
    pub genus: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ManifoldVerdict {
    Flat { dimension: usize },
    Curved { genus: usize },
}

pub fn classify_data_manifold(m: &DataManifold) -> ManifoldVerdict {
    match m.genus == 0 {
        true => ManifoldVerdict::Flat {
            dimension: m.topological_dimension,
        },
        false => ManifoldVerdict::Curved { genus: m.genus },
    }
}

#[derive(Debug, Clone)]
pub struct ContextWindow {
    pub window_size_tokens: usize,
    pub input_tokens: usize,
    pub attention_memory_bytes: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ContextVerdict {
    WithinBounds,
    Overflow { excess_tokens: usize },
}

pub fn context_window_check(ctx: &ContextWindow) -> ContextVerdict {
    match ctx.input_tokens <= ctx.window_size_tokens {
        true => ContextVerdict::WithinBounds,
        false => ContextVerdict::Overflow {
            excess_tokens: ctx.input_tokens - ctx.window_size_tokens,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_hash_secure() {
        let sha = HashFunction {
            name: "SHA-256".into(),
            digest_bits: 256,
            known_collision_bits: 0,
        };
        assert!(matches!(
            hash_breakability(&sha),
            HashVerdict::Secure { .. }
        ));
    }

    #[test]
    fn test_hash_torn() {
        let md5 = HashFunction {
            name: "MD5".into(),
            digest_bits: 128,
            known_collision_bits: 64,
        };
        assert!(matches!(hash_breakability(&md5), HashVerdict::Torn { .. }));
    }

    #[test]
    fn test_bft_achievable() {
        let net = ConsensusNetwork {
            total_nodes: 10,
            byzantine_nodes: 3,
            overlap_fraction: 0.5,
        };
        assert_eq!(bft_consensus(&net), BftVerdict::ConsensusAchievable);
    }

    #[test]
    fn test_bft_impossible() {
        let net = ConsensusNetwork {
            total_nodes: 9,
            byzantine_nodes: 3,
            overlap_fraction: 0.3,
        };
        assert!(matches!(
            bft_consensus(&net),
            BftVerdict::ConsensusImpossible { .. }
        ));
    }

    #[test]
    fn test_hallucination_geometry() {
        let nn = NeuralNetwork {
            parameter_count: 175_000_000_000,
            training_manifold_dim: 100,
            input_manifold_dim: 500,
            has_autopoietic_loop: false,
        };
        match hallucination_check(&nn) {
            HallucinationVerdict::WillHallucinate { dimension_gap } => {
                assert_eq!(dimension_gap, 400);
            }
            other => panic!("Expected hallucination, got {:?}", other),
        }
    }

    #[test]
    fn test_agi_bounded() {
        let llm = IntelligenceSystem {
            latent_dimensions: 12288,
            can_self_modify: false,
            max_cohomology_degree: 0,
        };
        assert!(matches!(
            agi_classification(&llm),
            AgiVerdict::BoundedIntelligence { .. }
        ));
    }

    #[test]
    fn test_qec_below_threshold() {
        let sys = QecSystem {
            physical_error_rate: 0.001,
            correction_bandwidth: 0.1,
            code_distance: 7,
        };
        assert!(matches!(
            qec_threshold(&sys),
            QecVerdict::BelowThreshold { .. }
        ));
    }

    #[test]
    fn test_context_overflow() {
        let ctx = ContextWindow {
            window_size_tokens: 128_000,
            input_tokens: 200_000,
            attention_memory_bytes: 0,
        };
        match context_window_check(&ctx) {
            ContextVerdict::Overflow { excess_tokens } => assert_eq!(excess_tokens, 72_000),
            other => panic!("Expected Overflow, got {:?}", other),
        }
    }

    #[test]
    fn test_zero_day_hardened() {
        let code = CodeSurface {
            lines_of_code: 10_000,
            cyclomatic_complexity: 50,
            attack_surface_area: 0.01,
            formal_verification_coverage: 0.95,
        };
        assert!(matches!(
            zero_day_analysis(&code),
            ZeroDayVerdict::Hardened { .. }
        ));
    }

    #[test]
    fn test_fluid_uncomputable() {
        let turb = FluidSystem {
            reynolds_number: 1e6,
            spatial_resolution: 100.0,
            kolmogorov_scale: 0.001,
        };
        assert!(matches!(
            fluid_computability(&turb),
            FluidVerdict::Uncomputable { .. }
        ));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__applied.rs
