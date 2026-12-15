//! --- yaml
//! title: domain_rules
//! file_name: domain_rules.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l084/domain_rules.rs
//! status: Coal
//! invariance_level: Tier 9
//! logic_system: Governance + Kernel Lambdas
//! substrate: Rust
//! lambda: L084
//! tower_address: ascent/lambdas/l084/domain_rules.rs
//! content_hash: 59528366b576920700c6da40f745599aeee8f0da8f3892c7df9a57b1cebcb4b0
//! version: 2
//! ---
//! # Domain Rules - Full Rust Port
//!
//! Replaces ALL remaining `domain/rules/` Python files:
//! - `canonical_lambdas.py`         -> CanonicalEntry, CANONICAL_TABLE
//! - `kernels.py`                   -> thin wrappers (already call Rust)
//! - `k7_representation.py`         -> RepresentationFunctor
//! - `k15_fusion.py`                -> ColimitEngine (perspective fusion)
//! - `crystal_engine_lifecycle.py`  -> engine lifecycle triad
//! - `governance_checker.py`        -> adjacency/tier audit
//! - `rules_context.py`             -> RulesContext loader

use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

// ============================================================================
// SECTION 1: Canonical Lambdas (replaces canonical_lambdas.py)
// ============================================================================

/// One canonical lambda entry.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct CanonicalEntry {
    #[pyo3(get)]
    pub id: String,
    #[pyo3(get)]
    pub tier: u32,
    #[pyo3(get)]
    pub symbol: String,
    #[pyo3(get)]
    pub role: String,
}

#[pymethods]
impl CanonicalEntry {
    #[new]
    fn py_new(id: String, tier: u32, symbol: String, role: String) -> Self {
        Self {
            id,
            tier,
            symbol,
            role,
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "CanonicalEntry(id='{}', tier={}, symbol='{}')",
            self.id, self.tier, self.symbol
        )
    }
}

/// Static canonical table.
pub fn canonical_table() -> Vec<CanonicalEntry> {
    vec![
        CanonicalEntry {
            id: "lambda-001".into(),
            tier: 1,
            symbol: "Lambda_power".into(),
            role: "Radius of convergence, power series".into(),
        },
        CanonicalEntry {
            id: "lambda-002".into(),
            tier: 1,
            symbol: "Lambda_integral".into(),
            role: "Integral test".into(),
        },
        CanonicalEntry {
            id: "lambda-003".into(),
            tier: 1,
            symbol: "Lambda_diff".into(),
            role: "Term-by-term differentiation".into(),
        },
        CanonicalEntry {
            id: "lambda-004".into(),
            tier: 1,
            symbol: "Lambda_integral_expr".into(),
            role: "Structural integration".into(),
        },
        CanonicalEntry {
            id: "lambda-051".into(),
            tier: 7,
            symbol: "Lambda_scaffold".into(),
            role: "ZPD scaffolding".into(),
        },
        CanonicalEntry {
            id: "lambda-054".into(),
            tier: 7,
            symbol: "Lambda_spiral".into(),
            role: "Spiral curriculum".into(),
        },
        CanonicalEntry {
            id: "lambda-116".into(),
            tier: 10,
            symbol: "Lambda_RUSCI_style".into(),
            role: "Explanatory mode".into(),
        },
        CanonicalEntry {
            id: "lambda-137".into(),
            tier: 11,
            symbol: "Lambda_RUPED_curriculum".into(),
            role: "Russian curriculum".into(),
        },
    ]
}

fn canonical_ids() -> &'static HashSet<String> {
    static IDS: OnceLock<HashSet<String>> = OnceLock::new();
    IDS.get_or_init(|| canonical_table().iter().map(|e| e.id.clone()).collect())
}

#[pyfunction]
#[pyo3(name = "get_canonical_set")]
pub fn py_get_canonical_set() -> Vec<CanonicalEntry> {
    canonical_table()
}

#[pyfunction]
#[pyo3(name = "is_canonical")]
pub fn py_is_canonical(lambda_id: &str) -> bool {
    canonical_ids().contains(lambda_id.trim())
}

#[pyfunction]
#[pyo3(name = "filter_canonical")]
pub fn py_filter_canonical(lambda_ids: Vec<String>) -> Vec<String> {
    lambda_ids
        .into_iter()
        .filter(|id| canonical_ids().contains(id.trim()))
        .collect()
}

// ============================================================================
// SECTION 2: K7 Representation Functor (replaces k7_representation.py)
// ============================================================================

/// Representation mode for concept mapping.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[pyclass(eq)]
pub enum RepresentationMode {
    Algebraic,
    Geometric,
    Computational,
    Physical,
}

/// A concept expressed in a specific mode.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Representation {
    #[pyo3(get)]
    pub concept: String,
    #[pyo3(get)]
    pub mode: RepresentationMode,
    #[pyo3(get)]
    pub expression: String,
    #[pyo3(get)]
    pub explanation: String,
}

/// K7 Representation Functor - maps concepts between domains.
pub struct RepresentationFunctor {
    lexicon: HashMap<String, HashMap<RepresentationMode, String>>,
}

impl Default for RepresentationFunctor {
    fn default() -> Self {
        Self::new()
    }
}

impl RepresentationFunctor {
    pub fn new() -> Self {
        let mut lexicon = HashMap::new();

        let mut error_map = HashMap::new();
        error_map.insert(
            RepresentationMode::Algebraic,
            "Element of H^1 (Cohomology Group)".into(),
        );
        error_map.insert(
            RepresentationMode::Geometric,
            "Topological Obstruction / Hole in Manifold".into(),
        );
        error_map.insert(
            RepresentationMode::Computational,
            "Exception / Result::Err".into(),
        );
        error_map.insert(
            RepresentationMode::Physical,
            "Entropy Spike / Information Loss".into(),
        );
        lexicon.insert("error".into(), error_map);

        let mut opt_map = HashMap::new();
        opt_map.insert(
            RepresentationMode::Algebraic,
            "Finding critical points of Lagrangian".into(),
        );
        opt_map.insert(
            RepresentationMode::Geometric,
            "Following Geodesic on Manifold".into(),
        );
        opt_map.insert(
            RepresentationMode::Computational,
            "Gradient Descent / Search".into(),
        );
        opt_map.insert(
            RepresentationMode::Physical,
            "Principle of Least Action".into(),
        );
        lexicon.insert("optimization".into(), opt_map);

        let mut agent_map = HashMap::new();
        agent_map.insert(
            RepresentationMode::Algebraic,
            "Natural Transformation".into(),
        );
        agent_map.insert(RepresentationMode::Geometric, "Fiber Bundle Section".into());
        agent_map.insert(
            RepresentationMode::Computational,
            "Stateful Functor / Service".into(),
        );
        agent_map.insert(RepresentationMode::Physical, "Maxwell's Demon".into());
        lexicon.insert("agent".into(), agent_map);

        let mut inv_map = HashMap::new();
        inv_map.insert(
            RepresentationMode::Algebraic,
            "Fixed Point / Eigenvector".into(),
        );
        inv_map.insert(
            RepresentationMode::Geometric,
            "Symmetry Group / Isometry".into(),
        );
        inv_map.insert(
            RepresentationMode::Computational,
            "Constant / Post-condition".into(),
        );
        inv_map.insert(
            RepresentationMode::Physical,
            "Conserved Quantity (Noether)".into(),
        );
        lexicon.insert("invariant".into(), inv_map);

        Self { lexicon }
    }

    pub fn map(&self, concept: &str, target_mode: RepresentationMode) -> Representation {
        let concept_lower = concept.to_lowercase();
        if let Some(entry) = self.lexicon.get(&concept_lower) {
            let expression = entry
                .get(&target_mode)
                .cloned()
                .unwrap_or_else(|| "Undefined".to_string());
            Representation {
                concept: concept.to_string(),
                mode: target_mode,
                expression,
                explanation: format!("{} represented as {:?}", concept, target_mode),
            }
        } else {
            Representation {
                concept: concept.to_string(),
                mode: target_mode,
                expression: format!("Morphism({}) -> {:?}", concept, target_mode),
                explanation: "Generic Morphism".into(),
            }
        }
    }
}

#[pyfunction]
#[pyo3(name = "k7_map")]
pub fn py_k7_map(concept: &str, mode: RepresentationMode) -> Representation {
    let functor = RepresentationFunctor::new();
    functor.map(concept, mode)
}

// ============================================================================
// SECTION 3: K15 Fusion Colimit (replaces k15_fusion.py)
// ============================================================================

/// A viewpoint from a specific agent.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass]
pub struct Perspective {
    #[pyo3(get)]
    pub agent_name: String,
    #[pyo3(get)]
    pub content: String,
    #[pyo3(get)]
    pub confidence: f64,
}

#[pymethods]
impl Perspective {
    #[new]
    fn py_new(agent_name: String, content: String, confidence: f64) -> Self {
        Self {
            agent_name,
            content,
            confidence,
        }
    }
}

/// The Colimit object - fused result from multiple perspectives.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct FusedResult {
    #[pyo3(get)]
    pub synthesis: String,
    #[pyo3(get)]
    pub conflicts_resolved: Vec<String>,
    #[pyo3(get)]
    pub coherence_score: f64,
}

/// Fuse multiple agent perspectives into a single result.
pub fn fuse(perspectives: &[Perspective]) -> FusedResult {
    if perspectives.is_empty() {
        return FusedResult {
            synthesis: String::new(),
            conflicts_resolved: vec![],
            coherence_score: 0.0,
        };
    }

    let sentinel = perspectives.iter().find(|p| p.agent_name == "Sentinel");
    let jester = perspectives.iter().find(|p| p.agent_name == "Jester");
    let monkey = perspectives.iter().find(|p| p.agent_name == "Monkey");

    if let Some(s) = sentinel {
        FusedResult {
            synthesis: s.content.clone(),
            conflicts_resolved: vec!["Sentinel Authority Used".into()],
            coherence_score: s.confidence,
        }
    } else if let (Some(m), Some(j)) = (monkey, jester) {
        FusedResult {
            synthesis: format!("Refined({}) owing to Critique({})", m.content, j.content),
            conflicts_resolved: vec!["Monkey interpretation constrained by Jester".into()],
            coherence_score: (m.confidence + j.confidence) / 2.0,
        }
    } else if let Some(m) = monkey {
        FusedResult {
            synthesis: m.content.clone(),
            conflicts_resolved: vec!["Raw Monkey Output".into()],
            coherence_score: m.confidence,
        }
    } else {
        let contents: Vec<&str> = perspectives.iter().map(|p| p.content.as_str()).collect();
        let score: f64 =
            perspectives.iter().map(|p| p.confidence).sum::<f64>() / perspectives.len() as f64;
        FusedResult {
            synthesis: contents.join(" + "),
            conflicts_resolved: vec![],
            coherence_score: score,
        }
    }
}

#[pyfunction]
#[pyo3(name = "fuse")]
pub fn py_fuse(perspectives: Vec<Perspective>) -> FusedResult {
    fuse(&perspectives)
}

// ============================================================================
// SECTION 4: Governance Checker (replaces governance_checker.py)
// ============================================================================

/// An issue found during governance audit.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Issue {
    #[pyo3(get)]
    pub code: String,
    #[pyo3(get)]
    pub message: String,
    #[pyo3(get)]
    pub subject: String,
    #[pyo3(get)]
    pub severity: String,
}

#[pymethods]
impl Issue {
    #[new]
    fn py_new(code: String, message: String, subject: String, severity: String) -> Self {
        Self {
            code,
            message,
            subject,
            severity,
        }
    }

    fn __repr__(&self) -> String {
        format!("[{}] {}: {}", self.severity, self.code, self.message)
    }
}

/// Governance audit report.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct AuditReport {
    #[pyo3(get)]
    pub error_count: usize,
    #[pyo3(get)]
    pub warn_count: usize,
    #[pyo3(get)]
    pub info_count: usize,
    #[pyo3(get)]
    pub total_count: usize,
    #[pyo3(get)]
    pub issues: Vec<Issue>,
    #[pyo3(get)]
    pub n_nodes: usize,
    #[pyo3(get)]
    pub n_edges: usize,
}

/// Check adjacency graph for integrity issues.
pub fn check_adjacency(nodes: &HashMap<String, Vec<String>>) -> Vec<Issue> {
    let mut issues = Vec::new();

    if nodes.is_empty() {
        issues.push(Issue {
            code: "ADJ_EMPTY".into(),
            message: "No edges extracted from adjacency graph".into(),
            subject: "adjacency_graph".into(),
            severity: "WARN".into(),
        });
        return issues;
    }

    let all_nodes: HashSet<&str> = nodes.keys().map(|s| s.as_str()).collect();
    let mut all_targets: HashSet<&str> = HashSet::new();
    {
        let mut __iter = (nodes.values()).into_iter();
        loop {
            match __iter.next() {
                Some(targets) => {
                    let mut __iter = (targets).into_iter();
                    loop {
                        match __iter.next() {
                            Some(t) => {
                                all_targets.insert(t);
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }

    // Dangling targets
    {
        let mut __iter = (&all_targets).into_iter();
        loop {
            match __iter.next() {
                Some(&t) => {
                    if !all_nodes.contains(t) {
                        issues.push(Issue {
                            code: "ADJ_DANGLING_TARGET".into(),
                            message: format!(
                                "Edge target '{}' is not a defined node in the graph",
                                t
                            ),
                            subject: t.to_string(),
                            severity: "WARN".into(),
                        });
                    }
                }
                None => break,
            }
        }
    }

    // Self-loops
    {
        let mut __iter = (nodes).into_iter();
        loop {
            match __iter.next() {
                Some((node, targets)) => {
                    if targets.iter().any(|t| t == node) {
                        issues.push(Issue {
                            code: "ADJ_SELF_LOOP".into(),
                            message: format!("Self-loop at {}", node),
                            subject: node.clone(),
                            severity: "WARN".into(),
                        });
                    }
                }
                None => break,
            }
        }
    }

    issues
}

/// Check tier monotonicity in adjacency graph.
pub fn check_tier_monotonicity(nodes: &HashMap<String, Vec<String>>) -> Vec<Issue> {
    let mut issues = Vec::new();

    fn tier_from_name(name: &str) -> Option<u32> {
        {
            let mut __iter = (name.split('_')).into_iter();
            loop {
                match __iter.next() {
                    Some(part) => {
                        if let Some(rest) = part.strip_prefix("Tier") {
                            if let Ok(n) = rest.parse::<u32>() {
                                return Some(n);
                            }
                        }
                    }
                    None => break,
                }
            }
        }
        None
    }

    {
        let mut __iter = (nodes).into_iter();
        loop {
            match __iter.next() {
                Some((node, targets)) => {
                    if let Some(node_tier) = tier_from_name(node) {
                        {
                            let mut __iter = (targets).into_iter();
                            loop {
                                match __iter.next() {
                                    Some(target) => {
                                        if let Some(target_tier) = tier_from_name(target) {
                                            if node_tier > target_tier {
                                                issues.push(Issue {
                                                    code: "ADJ_TIER_REGRESSION".into(),
                                                    message: format!(
                                "Edge {}(tier {}) -> {}(tier {}) regresses tier",
                                node, node_tier, target, target_tier
                            ),
                                                    subject: node.clone(),
                                                    severity: "WARN".into(),
                                                });
                                            }
                                        }
                                    }
                                    None => break,
                                }
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    issues
}

/// Run a governance audit on an adjacency graph (JSON-serialized).
#[pyfunction]
#[pyo3(name = "run_governance_audit")]
pub fn py_run_governance_audit(adjacency_json: &str) -> PyResult<AuditReport> {
    let graph: HashMap<String, serde_json::Value> = serde_json::from_str(adjacency_json)
        .map_err(|e| PyValueError::new_err(format!("Invalid JSON: {}", e)))?;

    // Extract edges from cluster format
    let mut nodes: HashMap<String, Vec<String>> = HashMap::new();
    {
        let mut __iter = (&["LambdaUniverse", "MetaSystems", "FieldSystems"]).into_iter();
        loop {
            match __iter.next() {
                Some(section_key) => {
                    if let Some(section) = graph.get(*section_key) {
                        if let Some(section_obj) = section.as_object() {
                            {
                                let mut __iter = (section_obj).into_iter();
                                loop {
                                    match __iter.next() {
                                        Some((node_name, node_data)) => {
                                            if let Some(edges_to) =
                                                node_data.get("edges_to").and_then(|v| v.as_array())
                                            {
                                                let targets: Vec<String> = edges_to
                                                    .iter()
                                                    .filter_map(|v| v.as_str().map(String::from))
                                                    .collect();
                                                nodes.insert(node_name.clone(), targets);
                                            }
                                        }
                                        None => break,
                                    }
                                }
                            }
                        }
                    }
                }
                None => break,
            }
        }
    }

    let mut all_issues = check_adjacency(&nodes);
    all_issues.extend(check_tier_monotonicity(&nodes));

    let n_edges: usize = nodes.values().map(|v| v.len()).sum();

    Ok(AuditReport {
        error_count: all_issues.iter().filter(|i| i.severity == "ERROR").count(),
        warn_count: all_issues.iter().filter(|i| i.severity == "WARN").count(),
        info_count: all_issues.iter().filter(|i| i.severity == "INFO").count(),
        total_count: all_issues.len(),
        issues: all_issues,
        n_nodes: nodes.len(),
        n_edges,
    })
}

// ============================================================================
// SECTION 5: Rules Context (replaces rules_context.py)
// ============================================================================

/// A single rule from the registry.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct Rule {
    #[pyo3(get)]
    pub rule_id: String,
    #[pyo3(get)]
    pub title: String,
    #[pyo3(get)]
    pub scope: String,
    #[pyo3(get)]
    pub enforcement: String,
    #[pyo3(get)]
    pub diamond_hardness: u32,
    #[pyo3(get)]
    pub tier: String,
    #[pyo3(get)]
    pub family: Option<String>,
}

/// A group of related rules.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct RuleFamily {
    #[pyo3(get)]
    pub name: String,
    #[pyo3(get)]
    pub members: Vec<String>,
    #[pyo3(get)]
    pub loading: String,
    #[pyo3(get)]
    pub triggers: Vec<String>,
}

/// Loaded rules context.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[pyclass(frozen)]
pub struct RulesContext {
    #[pyo3(get)]
    pub rules: Vec<Rule>,
    #[pyo3(get)]
    pub families: Vec<RuleFamily>,
    #[pyo3(get)]
    pub digest: String,
    #[pyo3(get)]
    pub n_rules: usize,
    #[pyo3(get)]
    pub n_families: usize,
}

#[pymethods]
impl RulesContext {
    fn get_rule(&self, rule_id: &str) -> Option<Rule> {
        self.rules.iter().find(|r| r.rule_id == rule_id).cloned()
    }

    fn is_family_loaded(&self, family_name: &str) -> bool {
        self.families.iter().any(|f| f.name == family_name)
    }

    fn __repr__(&self) -> String {
        format!(
            "RulesContext(rules={}, families={})",
            self.n_rules, self.n_families
        )
    }
}

/// Parse rules from a rules_registry.md file.
pub fn load_rules_context(content: &str) -> RulesContext {
    let mut rules = Vec::new();
    let digest = format!("{:x}", md5_hash(content.as_bytes()));

    // Parse rule entries: "- rule_id: XXX"
    let re_rule = regex::Regex::new(
        r#"-\s*rule_id:\s*["']?([^"'\n]+)["']?\s*\n(?:\s+title:\s*["']?([^"'\n]*)["']?\s*\n)?(?:\s+scope:\s*["']?([^"'\n]*)["']?\s*\n)?(?:\s+enforcement:\s*["']?([^"'\n]*)["']?\s*\n)?(?:\s+diamond_hardness:\s*(\d+)\s*\n)?(?:\s+tier:\s*["']?([^"'\n]*)["']?\s*\n)?(?:\s+family:\s*["']?([^"'\n]*)["']?\s*\n)?"#
    ).unwrap();

    {
        let mut __iter = (re_rule.captures_iter(content)).into_iter();
        loop {
            match __iter.next() {
                Some(cap) => {
                    rules.push(Rule {
                        rule_id: cap
                            .get(1)
                            .map(|m| m.as_str().trim().to_string())
                            .unwrap_or_default(),
                        title: cap
                            .get(2)
                            .map(|m| m.as_str().trim().to_string())
                            .unwrap_or_default(),
                        scope: cap
                            .get(3)
                            .map(|m| m.as_str().trim().to_string())
                            .unwrap_or_default(),
                        enforcement: cap
                            .get(4)
                            .map(|m| m.as_str().trim().to_string())
                            .unwrap_or_default(),
                        diamond_hardness: cap
                            .get(5)
                            .and_then(|m| m.as_str().parse().ok())
                            .unwrap_or(100),
                        tier: cap
                            .get(6)
                            .map(|m| m.as_str().trim().to_string())
                            .unwrap_or_else(|| "T0".into()),
                        family: cap
                            .get(7)
                            .map(|m| m.as_str().trim().to_string())
                            .filter(|s| !s.is_empty()),
                    });
                }
                None => break,
            }
        }
    }

    let n_rules = rules.len();
    RulesContext {
        rules,
        families: vec![],
        digest,
        n_rules,
        n_families: 0,
    }
}

/// Simple hash for content digest.
fn md5_hash(data: &[u8]) -> u64 {
    let mut hash: u64 = 0xcbf29ce484222325;
    {
        let mut __iter = (data).into_iter();
        loop {
            match __iter.next() {
                Some(&byte) => {
                    hash ^= byte as u64;
                    hash = hash.wrapping_mul(0x100000001b3);
                }
                None => break,
            }
        }
    }
    hash
}

#[pyfunction]
#[pyo3(name = "load_rules_context")]
pub fn py_load_rules_context(registry_path: &str) -> PyResult<RulesContext> {
    let content = std::fs::read_to_string(registry_path)
        .map_err(|e| PyValueError::new_err(format!("Cannot read {}: {}", registry_path, e)))?;
    Ok(load_rules_context(&content))
}

// ============================================================================
// Registration
// ============================================================================

pub fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    // Canonical lambdas
    m.add_class::<CanonicalEntry>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_get_canonical_set, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_is_canonical, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(py_filter_canonical, m)?)?;

    // K7 representation
    m.add_class::<RepresentationMode>()?;
    m.add_class::<Representation>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_k7_map, m)?)?;

    // K15 fusion
    m.add_class::<Perspective>()?;
    m.add_class::<FusedResult>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_fuse, m)?)?;

    // Governance
    m.add_class::<Issue>()?;
    m.add_class::<AuditReport>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_run_governance_audit, m)?)?;

    // Rules context
    m.add_class::<Rule>()?;
    m.add_class::<RuleFamily>()?;
    m.add_class::<RulesContext>()?;
    m.add_function(pyo3::wrap_pyfunction!(py_load_rules_context, m)?)?;

    Ok(())
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_canonical_table() {
        let table = canonical_table();
        assert_eq!(table.len(), 8);
        assert_eq!(table[0].id, "lambda-001");
    }

    #[test]
    fn test_is_canonical() {
        assert!(canonical_ids().contains("lambda-001"));
        assert!(!canonical_ids().contains("lambda-999"));
    }

    #[test]
    fn test_k7_known_concept() {
        let functor = RepresentationFunctor::new();
        let r = functor.map("error", RepresentationMode::Algebraic);
        assert!(r.expression.contains("H^1"));
    }

    #[test]
    fn test_k7_unknown_concept() {
        let functor = RepresentationFunctor::new();
        let r = functor.map("quantum_gravity", RepresentationMode::Physical);
        assert!(r.expression.contains("Morphism"));
    }

    #[test]
    fn test_fuse_sentinel_dominates() {
        let perspectives = vec![
            Perspective {
                agent_name: "Monkey".into(),
                content: "draft".into(),
                confidence: 0.5,
            },
            Perspective {
                agent_name: "Sentinel".into(),
                content: "guard".into(),
                confidence: 0.9,
            },
        ];
        let result = fuse(&perspectives);
        assert_eq!(result.synthesis, "guard");
        assert!(result.coherence_score > 0.8);
    }

    #[test]
    fn test_fuse_dialectic() {
        let perspectives = vec![
            Perspective {
                agent_name: "Monkey".into(),
                content: "draft".into(),
                confidence: 0.6,
            },
            Perspective {
                agent_name: "Jester".into(),
                content: "critique".into(),
                confidence: 0.8,
            },
        ];
        let result = fuse(&perspectives);
        assert!(result.synthesis.contains("Refined"));
        assert!(result.synthesis.contains("Critique"));
    }

    #[test]
    fn test_fuse_empty() {
        let result = fuse(&[]);
        assert!(result.synthesis.is_empty());
        assert_eq!(result.coherence_score, 0.0);
    }

    #[test]
    fn test_adjacency_dangling() {
        let mut nodes = HashMap::new();
        nodes.insert("A".to_string(), vec!["B".to_string(), "C".to_string()]);
        nodes.insert("B".to_string(), vec![]);
        // C is dangling - referenced but not a node
        let issues = check_adjacency(&nodes);
        assert!(issues.iter().any(|i| i.code == "ADJ_DANGLING_TARGET"));
    }

    #[test]
    fn test_adjacency_self_loop() {
        let mut nodes = HashMap::new();
        nodes.insert("A".to_string(), vec!["A".to_string()]);
        let issues = check_adjacency(&nodes);
        assert!(issues.iter().any(|i| i.code == "ADJ_SELF_LOOP"));
    }

    #[test]
    fn test_tier_monotonicity() {
        let mut nodes = HashMap::new();
        nodes.insert(
            "Tier3_Advanced".to_string(),
            vec!["Tier1_Basic".to_string()],
        );
        nodes.insert("Tier1_Basic".to_string(), vec![]);
        let issues = check_tier_monotonicity(&nodes);
        assert!(issues.iter().any(|i| i.code == "ADJ_TIER_REGRESSION"));
    }

    #[test]
    fn test_rules_context_parse() {
        let content = r#"--- yaml
title: test
rules:
- rule_id: "001"
  title: "Test Rule"
  scope: "global"
  enforcement: "MANDATORY"
  diamond_hardness: 100
  tier: "T0"
  family: "core"
"#;
        let ctx = load_rules_context(content);
        assert_eq!(ctx.n_rules, 1);
        assert_eq!(ctx.rules[0].rule_id, "001");
    }
}
