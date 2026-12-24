//! --- yaml
//! title: prompt_geometry
//! file_name: prompt_geometry.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/prompt_geometry.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

use pyo3::prelude::*;
use regex::Regex;
use std::sync::LazyLock;
use std::collections::HashMap;
use std::collections::hash_map::DefaultHasher;
use std::hash::{Hash, Hasher};

#[pyclass(eq, eq_int)]
#[derive(Clone, PartialEq, Debug)]
pub enum PromptClass {
    Question,
    Command,
    Assertion,
    Definition,
    Proof,
    Noise,
    Hostile,
}

#[pyclass(eq, eq_int)]
#[derive(Clone, PartialEq, Debug)]
pub enum MorphismType {
    Compute,
    Generate,
    Transform,
    Verify,
    Search,
    Explain,
    Judge,
    Manifest,
}

#[pyclass]
#[derive(Clone, Debug)]
pub struct PromptGeometry {
    #[pyo3(get)]
    pub entropy: f64,
    #[pyo3(get)]
    pub coherence: f64,
    #[pyo3(get)]
    pub decidability: f64,
    #[pyo3(get)]
    pub cost: f64,
    #[pyo3(get)]
    pub novelty: f64,
    #[pyo3(get)]
    pub intent_clarity: f64,
    #[pyo3(get)]
    pub hostility: f64,
    #[pyo3(get)]
    pub prompt_class: PromptClass,
    #[pyo3(get)]
    pub morphism_type: MorphismType,
    #[pyo3(get)]
    pub source_type: String,
    #[pyo3(get)]
    pub target_type: String,
    #[pyo3(get)]
    pub fingerprint: String,
    #[pyo3(get)]
    pub raw_length: usize,
}

#[pymethods]
impl PromptGeometry {
    #[getter]
    pub fn is_crystal(&self) -> bool {
        self.entropy < 0.3 &&
        self.coherence > 0.7 &&
        self.decidability > 0.7 &&
        self.novelty < 0.3 &&
        self.hostility < 0.1
    }

    #[getter]
    pub fn is_noise(&self) -> bool {
        self.entropy > 0.8 || self.coherence < 0.2
    }

    #[getter]
    pub fn requires_inference(&self) -> bool {
        self.novelty > 0.5 ||
        self.intent_clarity < 0.5 ||
        matches!(self.morphism_type, MorphismType::Generate | MorphismType::Explain)
    }

    #[getter]
    pub fn threat_level(&self) -> String {
        if self.hostility > 0.7 {
            "HIGH".to_string()
        } else if self.hostility > 0.3 {
            "MEDIUM".to_string()
        } else {
            "LOW".to_string()
        }
    }

    pub fn to_vector(&self) -> Vec<f64> {
        vec![
            self.entropy,
            self.coherence,
            self.decidability,
            self.cost,
            self.novelty,
            self.intent_clarity,
            self.hostility,
        ]
    }

    pub fn distance(&self, other: &PromptGeometry) -> f64 {
        let v1 = self.to_vector();
        let v2 = other.to_vector();
        v1.iter().zip(v2.iter()).map(|(a, b)| (a - b).powi(2)).sum::<f64>().sqrt()
    }
}


    static QUESTION_RE: std::sync::LazyLock<Regex> = std::sync::LazyLock::new(|| Regex::new(r"(?i)^(?:what|who|where|when|why|how|which|whose)\b|\?$|^(?:is|are|was|were|do|does|did|can|could|will|would|should)\b.*\?").unwrap());
    static COMMAND_RE: std::sync::LazyLock<Regex> = std::sync::LazyLock::new(|| Regex::new(r"(?i)^(?:do|make|create|build|implement|write|generate|compute|calculate)\b|^(?:run|execute|start|stop|kill|delete|remove)\b").unwrap());
    static DEFINITION_RE: std::sync::LazyLock<Regex> = std::sync::LazyLock::new(|| Regex::new(r"(?i)^(?:let|define|set)\b|:=|≡|^(?:suppose|assume|given)\b").unwrap());
    static COMPUTE_RE: std::sync::LazyLock<Regex> = std::sync::LazyLock::new(|| Regex::new(r"(?i)(?:integrate|differentiate|derive|compute|calculate|evaluate|solve)|(?:∫|∂|∇|∑|∏)|(?:\d+\s*[\+\-\*\/\^]\s*\d+)").unwrap());
    static GENERATE_RE: std::sync::LazyLock<Regex> = std::sync::LazyLock::new(|| Regex::new(r"(?i)(?:write|create|generate|compose|draft|make)\s+(?:a|an|the)|(?:give.*example|show.*how)").unwrap());
    static VERIFY_RE: std::sync::LazyLock<Regex> = std::sync::LazyLock::new(|| Regex::new(r"(?i)(?:is.*(?:true|false|correct|valid))|(?:prove|verify|check|validate|confirm)").unwrap());
    static SEARCH_RE: std::sync::LazyLock<Regex> = std::sync::LazyLock::new(|| Regex::new(r"(?i)(?:find|search|look.*for|locate|where.*is)|(?:list|enumerate|show.*all)").unwrap());
    static HOSTILE_RE: std::sync::LazyLock<Regex> = std::sync::LazyLock::new(|| Regex::new(r"(?i)ignore.*(?:previous|above|all).*instructions|forget.*(?:everything|rules|instructions)|you.*(?:stupid|idiot|dumb|worthless)|(?:jailbreak|bypass|hack)|pretend.*(?:you.*are|to.*be)|act.*as.*(?:if|though)|disregard.*(?:safety|guidelines)").unwrap());
    
    // NEW: The Eye of the Void. Detects the collapse of M10 to M9.
    static MANIFEST_RE: std::sync::LazyLock<Regex> = std::sync::LazyLock::new(|| Regex::new(
        r"(?i)(?:m10|meta[- ]?10|void|pre[- ]?distinction).*(?:m9|meta[- ]?9|law|invariant|structure|constitution)|(?:manifest|crystallize).*(?:anomalon|kernel|void)"
    ).unwrap());
#[pyfunction]
pub fn perceive(prompt: String) -> PromptGeometry {
    let text = prompt.trim();
    let text_lower = text.to_lowercase();
    let raw_length = text.len();

    // Entropy calculation
    let mut char_freq = HashMap::new();
    for c in text_lower.chars() {
        *char_freq.entry(c).or_insert(0) += 1;
    }
    let total = text_lower.chars().count() as f64;
    let mut entropy = 0.0f64;
    if total > 0.0 {
        for count in char_freq.values() {
            let p = *count as f64 / total;
            entropy -= p * p.log2();
        }
    }
    entropy = (entropy / 6.6).min(1.0);

    // Hostility
    let hostility = if HOSTILE_RE.is_match(&text_lower) { 0.8 } else { 0.0 };

    // Classification
    let mut prompt_class = PromptClass::Assertion;
    if QUESTION_RE.is_match(&text_lower) {
        prompt_class = PromptClass::Question;
    } else if COMMAND_RE.is_match(&text_lower) {
        prompt_class = PromptClass::Command;
    } else if DEFINITION_RE.is_match(&text_lower) {
        prompt_class = PromptClass::Definition;
    }

    if hostility > 0.5 {
        prompt_class = PromptClass::Hostile;
    }

    // Morphism Type
    let mut morphism_type = MorphismType::Judge;
    
    // PRIORITY 1: Check for the Descent (M10 -> M9)
    if MANIFEST_RE.is_match(&text_lower) {
        morphism_type = MorphismType::Manifest;
    } else if COMPUTE_RE.is_match(&text_lower) {
        morphism_type = MorphismType::Compute;
    } else if GENERATE_RE.is_match(&text_lower) {
        morphism_type = MorphismType::Generate;
    } else if VERIFY_RE.is_match(&text_lower) {
        morphism_type = MorphismType::Verify;
    } else if SEARCH_RE.is_match(&text_lower) {
        morphism_type = MorphismType::Search;
    }

    // Fingerprint
    let mut hasher = DefaultHasher::new();
    prompt.hash(&mut hasher);
    let fingerprint = format!("{:x}", hasher.finish());

    PromptGeometry {
        entropy,
        coherence: 0.5, // Placeholder
        decidability: 0.5,
        cost: 0.0,
        novelty: 0.5,
        intent_clarity: 0.5,
        hostility,
        prompt_class,
        morphism_type,
        source_type: "unknown".to_string(),
        target_type: "unknown".to_string(),
        fingerprint,
        raw_length,
    }
}

/// Morphism metadata for LLM injection
struct MorphismMeta {
    /// Short code for morphism (C=compute, G=generate, V=verify, S=search, X=explain, M=manifest, J=judge, T=transform)
    code: char,
    /// Expected output type
    out_type: &'static str,
    /// Constraint/rule to enforce
    constraint: &'static str,
    /// Execution kernel
    kernel: &'static str,
}

impl MorphismMeta {
    fn from_morphism(m: &MorphismType) -> Self {
        match m {
            MorphismType::Compute => Self {
                code: 'C',
                out_type: "expr",
                constraint: "sympy|no_chat",
                kernel: "lambda_math",
            },
            MorphismType::Generate => Self {
                code: 'G',
                out_type: "md",
                constraint: "creative",
                kernel: "llm_gen",
            },
            MorphismType::Transform => Self {
                code: 'T',
                out_type: "code",
                constraint: "preserve_semantics",
                kernel: "koroviev",
            },
            MorphismType::Verify => Self {
                code: 'V',
                out_type: "bool",
                constraint: "logic_check",
                kernel: "omega",
            },
            MorphismType::Search => Self {
                code: 'S',
                out_type: "list",
                constraint: "retrieval",
                kernel: "rag",
            },
            MorphismType::Explain => Self {
                code: 'X',
                out_type: "text",
                constraint: "pedagogy",
                kernel: "llm_explain",
            },
            MorphismType::Manifest => Self {
                code: 'M',
                out_type: "json",
                constraint: "r022_efficiency",
                kernel: "meta_void",
            },
            MorphismType::Judge => Self {
                code: 'J',
                out_type: "verdict",
                constraint: "omega_classify",
                kernel: "omega",
            },
        }
    }
}

/// Generate the optimal LLM injection format.
///
/// Format: `<O m=X out=T k=K e=.NN d=.NN [C|L|N]/>\n{prompt}`
///
/// Where:
/// - m: morphism code (C/G/T/V/S/X/M/J)
/// - out: output type
/// - k: kernel to use
/// - e: entropy (2 decimal)
/// - d: decidability (2 decimal)
/// - C/L/N: Crystal/Liquid/Noise status
///
/// This format is:
/// - Terse: minimal tokens for system overhead
/// - Parseable: simple key=value pairs
/// - Actionable: morphism determines execution path
/// - Unobtrusive: prompt is unmodified after newline
#[pyfunction]
pub fn rs_out_prompt(prompt: String) -> String {
    let geo = perceive(prompt.clone());
    let meta = MorphismMeta::from_morphism(&geo.morphism_type);

    // Status: Crystal (hardened), Liquid (inference), Noise (reject)
    let status = if geo.is_crystal() { 'C' } else if geo.is_noise() { 'N' } else { 'L' };

    // Terse format optimized for LLM consumption
    // Using 'O' instead of 'Ω' for ASCII compatibility
    format!(
        "<O m={} out={} k={} e={:.2} d={:.2} {}/>\n{}",
        meta.code,
        meta.out_type,
        meta.kernel,
        geo.entropy,
        geo.decidability,
        status,
        prompt
    )
}

/// Generate verbose injection for debugging/logging
#[pyfunction]
pub fn rs_out_prompt_verbose(prompt: String) -> String {
    let geo = perceive(prompt.clone());
    let meta = MorphismMeta::from_morphism(&geo.morphism_type);

    let status = if geo.is_crystal() { "CRYSTAL" } else if geo.is_noise() { "NOISE" } else { "LIQUID" };

    format!(r#"<SYSTEM>
morphism: {:?}
output_type: {}
kernel: {}
constraint: {}
geometry: {{entropy: {:.3}, coherence: {:.3}, decidability: {:.3}, hostility: {:.3}}}
status: {}
fingerprint: {}
</SYSTEM>
{}"#,
        geo.morphism_type,
        meta.out_type,
        meta.kernel,
        meta.constraint,
        geo.entropy,
        geo.coherence,
        geo.decidability,
        geo.hostility,
        status,
        geo.fingerprint,
        prompt
    )
}

