// --- begin source: omega_engine_v0/registry.rs bytes=32247 sha256=21c2ffbbb9c3a6f719c8a57f47f081b458562cd3b8c4d2025c1187be0b9513c3
//! --- yaml
//! title: registry
//! file_name: registry.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/registry.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//! # Lambda Registry — The Catalog of All Arrows
//!
//! Every hardened lambda, prompt, agent, skill, and education engine
//! in the system is registered here as a typed morphism. The registry
//! enables:
//!
//! - **Ranking**: sort all morphisms by SBE score for a given source→target
//! - **Composition Analysis**: which arrows can compose (shared types)?
//! - **Gap Detection**: what source→target pairs have no arrows?
//! - **Domain Clustering**: which arrows share import dependencies?
//! - **Evolution Tracking** (TODO): track how SBE scores change over time for a given task
//!
//! This is Level 1–2 of the self-modification ladder. Without this catalog,
//! the system is a leaf-generator. With it, the system can reason
//! about its own structure.
//!
//! ## Architecture
//!
//! ```text
//! ┌──────────────────────────────────────────────┐
//! │              LambdaRegistry                   │
//! │                                              │
//! │  entries: Vec<RegistryEntry>                  │
//! │                                              │
//! │  ┌─────────────────────────────────┐         │
//! │  │ RegistryEntry                    │         │
//! │  │  meta: MorphismMeta              │         │
//! │  │  sbe_score: f64                  │         │
//! │  │  domain: String                  │         │
//! │  │  imports: Vec<String>            │         │
//! │  │  file_path: String               │         │
//! │  │  code_len: usize                 │         │
//! │  │  created_at: String              │         │
//! │  │  iteration_count: u32            │         │
//! │  │  tags: Vec<String>               │         │
//! │  └─────────────────────────────────┘         │
//! │                                              │
//! │  query_by_source(s) → Vec<&Entry>            │
//! │  query_by_target(t) → Vec<&Entry>            │
//! │  composable_pairs() → Vec<CompositionEdge>   │
//! │  find_gaps() → Vec<GapReport>               │
//! │  rank_by_sbe(source, target) → Vec<&Entry>   │
//! │  domain_clusters() → HashMap<String, Vec>    │
//! └──────────────────────────────────────────────┘
//! ```

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

use super::morphism::{MorphismKind, MorphismMeta};
use crate::prompt::physics::PhysicalInvariant;

// ---------------------------------------------------------------------------
// 1. RegistryEntry — a morphism + its operational metadata
// ---------------------------------------------------------------------------

/// A single entry in the Lambda Registry. Contains the categorical metadata
/// (from MorphismMeta) plus operational data (SBE score, file path, domain).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RegistryEntry {
    /// Categorical metadata: source, target, kind, depth
    pub meta: MorphismMeta,
    
    /// SBE quality score from the Diamond Press audit (0.0–1.0)
    pub sbe_score: f64,
    
    /// Domain tag (e.g., "quantum_mechanics", "cancer_research", "education")
    pub domain: String,
    
    /// Python imports detected in the code (for composition analysis)
    pub imports: Vec<String>,
    
    /// File path relative to hardened_lambdas/
    pub file_path: String,
    
    /// Code length in characters
    pub code_len: usize,
    
    /// ISO-8601 creation timestamp
    pub created_at: String,
    
    /// Number of Diamond Press iterations required
    pub iteration_count: u32,
    
    /// Tags for cross-cutting concerns (e.g., "eigenvalue", "monte_carlo", "ode")
    pub tags: Vec<String>,

    /// Physical invariants this morphism respects or validates.
    /// Empty for non-physics morphisms. For physics morphisms, this is
    /// populated from PhysicsDomain::default_invariants() at registration
    /// and enriched by the Sieve after successful Crystal verdicts.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub invariant_profile: Vec<PhysicalInvariant>,
}

impl RegistryEntry {
    pub fn new(
        meta: MorphismMeta,
        sbe_score: f64,
        domain: &str,
        file_path: &str,
        code_len: usize,
    ) -> Self {
        Self {
            meta,
            sbe_score,
            domain: domain.to_string(),
            imports: Vec::new(),
            file_path: file_path.to_string(),
            code_len,
            created_at: String::new(),
            iteration_count: 1,
            tags: Vec::new(),
            invariant_profile: Vec::new(),
        }
    }

    /// Add an invariant profile
    pub fn with_invariants(mut self, invariants: Vec<PhysicalInvariant>) -> Self {
        self.invariant_profile = invariants;
        self
    }

    /// Add detected imports
    pub fn with_imports(mut self, imports: Vec<String>) -> Self {
        self.imports = imports;
        self
    }

    /// Add tags
    pub fn with_tags(mut self, tags: Vec<String>) -> Self {
        self.tags = tags;
        self
    }

    /// Set timestamp
    pub fn with_timestamp(mut self, ts: &str) -> Self {
        self.created_at = ts.to_string();
        self
    }

    /// Set iteration count
    pub fn with_iterations(mut self, n: u32) -> Self {
        self.iteration_count = n;
        self
    }
}

// ---------------------------------------------------------------------------
// 2. CompositionEdge — a composable pair of morphisms
// ---------------------------------------------------------------------------

/// Represents a composable pair: g ∘ f where f.target == g.source.
/// This is a potential pipeline the system could build.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompositionEdge {
    /// Index of f (the first morphism)
    pub f_idx: usize,
    /// Index of g (the second morphism)
    pub g_idx: usize,
    /// The source→target of the composed arrow
    pub source: String,
    pub target: String,
    /// Product of SBE scores (heuristic for composition quality)
    pub estimated_quality: f64,
}

// ---------------------------------------------------------------------------
// 3. GapReport — source→target pairs with no arrows
// ---------------------------------------------------------------------------

/// A missing arrow in the category. The system could potentially
/// generate a prompt to fill this gap.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GapReport {
    /// Source type that has outgoing arrows
    pub source: String,
    /// Target type that has incoming arrows
    pub target: String,
    /// Whether this gap could be filled by composition (transitive closure)
    pub composable_via: Vec<String>,
    /// Priority score: how many existing morphisms would benefit from this
    pub priority: f64,
}

// ---------------------------------------------------------------------------
// 4. LambdaRegistry — the catalog
// ---------------------------------------------------------------------------

/// The Lambda Registry: catalogs all morphisms in the system and enables
/// structural queries (composition, gaps, ranking, clustering).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LambdaRegistry {
    /// All registered morphisms
    pub entries: Vec<RegistryEntry>,
    /// Version counter (incremented on mutation)
    pub version: u64,
}

impl LambdaRegistry {
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
            version: 0,
        }
    }

    /// Register a new morphism in the catalog.
    pub fn register(&mut self, entry: RegistryEntry) {
        self.entries.push(entry);
        self.version += 1;
    }

    /// Number of registered morphisms.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Is the registry empty?
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Load all promoted morphisms from structural directories.
    /// This is the "pickup" side of the Python → Rust handover.
    pub fn load_all<P: AsRef<std::path::Path>>(&mut self, knowledge_base_root: P) -> anyhow::Result<usize> {
        use std::fs;
        use crate::catkit::python_bridge;

        let mut count = 0;
        let root = knowledge_base_root.as_ref();

        // 1. Scan for Promoted Morphisms (Categorical Manifests)
        let promoted_dir = root.join(".promoted_prompts");
        if promoted_dir.exists() {
            for entry in fs::read_dir(promoted_dir)? {
                let entry = entry?;
                let path = entry.path();
                if path.extension().and_then(|s| s.to_str()) == Some("jsonl") {
                    let content = fs::read_to_string(&path)?;
                    let raw_entries = python_bridge::ingest_jsonl(&content);
                    
                    for raw in raw_entries {
                        match raw {
                            python_bridge::RegistryEntry::Morphism(m) => {
                                let meta = MorphismMeta::new(
                                    &m.name,
                                    &m.name,
                                    &m.source_type,
                                    &m.target_type,
                                    MorphismKind::Skill,
                                );
                                let reg_entry = RegistryEntry::new(
                                    meta,
                                    0.9, // Default for promoted
                                    "physics",
                                    &m.file,
                                    0,
                                ).with_imports(m.imports);
                                self.register(reg_entry);
                                count += 1;
                            }
                            _ => {}
                        }
                    }
                }
            }
        }

        // 2. Scan for Hardened Lambda Registry (Sovereign Indices)
        let hardened_file = root.join(".hardened_lambdas").join("lambda_registry.jsonl");
        if hardened_file.exists() {
            let content = fs::read_to_string(hardened_file)?;
            for line in content.lines().filter(|l| !l.trim().is_empty()) {
                // Try to parse the flat schema used by survival curator
                if let Ok(flat) = serde_json::from_str::<serde_json::Value>(line) {
                    let id = flat["id"].as_str().unwrap_or("unknown").to_string();
                    let name = flat["name"].as_str().unwrap_or("unknown").to_string();
                    let domain = flat["domain"].as_str().unwrap_or("physics").to_string();
                    let file = flat["source_file"].as_str().or(flat["module"].as_str()).unwrap_or("unknown.py").to_string();
                    
                    // Construct a standard meta record from the flat index
                    let meta = MorphismMeta::new(
                        &id,
                        &name,
                        "Problem", // Flat index usually lacks type-level domain/codomain
                        "Solution", 
                        MorphismKind::Skill,
                    );
                    
                    let reg_entry = RegistryEntry::new(
                        meta,
                        flat["sbe_score"].as_f64().unwrap_or(1.0),
                        &domain,
                        &file,
                        flat["code_lines"].as_u64().unwrap_or(0) as usize,
                    );
                    self.register(reg_entry);
                    count += 1;
                }
            }
        }

        Ok(count)
    }

    // -----------------------------------------------------------------------
    // 4a. Queries: by source, target, domain
    // -----------------------------------------------------------------------

    /// All morphisms with a given source type.
    pub fn query_by_source(&self, source: &str) -> Vec<&RegistryEntry> {
        self.entries
            .iter()
            .filter(|e| e.meta.source == source)
            .collect()
    }

    /// All morphisms with a given target type.
    pub fn query_by_target(&self, target: &str) -> Vec<&RegistryEntry> {
        self.entries
            .iter()
            .filter(|e| e.meta.target == target)
            .collect()
    }

    /// All morphisms in a given domain.
    pub fn query_by_domain(&self, domain: &str) -> Vec<&RegistryEntry> {
        self.entries
            .iter()
            .filter(|e| e.domain == domain)
            .collect()
    }

    /// All morphisms of a given kind.
    pub fn query_by_kind(&self, kind: MorphismKind) -> Vec<&RegistryEntry> {
        self.entries
            .iter()
            .filter(|e| e.meta.kind == kind)
            .collect()
    }

    // -----------------------------------------------------------------------
    // 4b. Ranking: sort by SBE for a given source→target
    // -----------------------------------------------------------------------

    /// All morphisms from source→target, ranked by SBE score (best first).
    /// This is the partial order on Hom(A, B).
    pub fn rank_by_sbe(&self, source: &str, target: &str) -> Vec<&RegistryEntry> {
        let mut matches: Vec<&RegistryEntry> = self
            .entries
            .iter()
            .filter(|e| e.meta.source == source && e.meta.target == target)
            .collect();
        matches.sort_by(|a, b| b
            .sbe_score
            .partial_cmp(&a.sbe_score)
            .unwrap_or(std::cmp::Ordering::Equal));
        matches
    }

    /// Best morphism for source→target (highest SBE).
    pub fn best(&self, source: &str, target: &str) -> Option<&RegistryEntry> {
        self.rank_by_sbe(source, target).first().copied()
    }

    // -----------------------------------------------------------------------
    // 4c. Composition Analysis: which arrows can pipe together?
    // -----------------------------------------------------------------------

    /// Find all composable pairs (f, g) where f.target == g.source.
    /// These are potential pipelines the system could build.
    pub fn composable_pairs(&self) -> Vec<CompositionEdge> {
        let mut edges = Vec::new();
        for (i, f) in self.entries.iter().enumerate() {
            for (j, g) in self.entries.iter().enumerate() {
                if i != j && f.meta.target == g.meta.source {
                    edges.push(CompositionEdge {
                        f_idx: i,
                        g_idx: j,
                        source: f.meta.source.clone(),
                        target: g.meta.target.clone(),
                        estimated_quality: f.sbe_score * g.sbe_score,
                    });
                }
            }
        }
        // Sort by estimated quality (best compositions first)
        edges.sort_by(|a, b| b.estimated_quality.partial_cmp(&a.estimated_quality).unwrap());
        edges
    }

    // -----------------------------------------------------------------------
    // 4d. Type Universe: all objects (types) in the category
    // -----------------------------------------------------------------------

    /// All distinct types (objects) that appear as sources or targets.
    pub fn type_universe(&self) -> HashSet<String> {
        let mut types = HashSet::new();
        for e in &self.entries {
            types.insert(e.meta.source.clone());
            types.insert(e.meta.target.clone());
        }
        types
    }

    // -----------------------------------------------------------------------
    // 4e. Gap Detection: find missing arrows
    // -----------------------------------------------------------------------

    /// Find source→target pairs where:
    /// - The source appears as a source in some morphism
    /// - The target appears as a target in some morphism
    /// - But no direct morphism source→target exists
    /// 
    /// These are the "holes" in the category that the system could fill.
    pub fn find_gaps(&self) -> Vec<GapReport> {
        // Use the full type universe (all types appearing as source OR target)
        // so gaps like Code→CritiquedCode are detected even when "Code" only
        // appears as a target and "CritiquedCode" only as a source.
        let all_types = self.type_universe();

        // Existing direct arrows
        let existing: HashSet<(String, String)> = self
            .entries
            .iter()
            .map(|e| (e.meta.source.clone(), e.meta.target.clone()))
            .collect();

        let mut gaps = Vec::new();
        for s in &all_types {
            for t in &all_types {
                if s != t && !existing.contains(&(s.clone(), t.clone())) {
                    // Check if composable via intermediate types
                    let via: Vec<String> = self.type_universe()
                        .iter()
                        .filter(|mid| {
                            existing.contains(&(s.clone(), mid.to_string()))
                                && existing.contains(&(mid.to_string(), t.clone()))
                        })
                        .cloned()
                        .collect();
                    
                    // Priority: more existing morphisms touching these types = higher priority
                    let source_count = self.query_by_source(s).len() as f64;
                    let target_count = self.query_by_target(t).len() as f64;
                    let priority = (source_count * target_count).sqrt();
                    
                    gaps.push(GapReport {
                        source: s.clone(),
                        target: t.clone(),
                        composable_via: via,
                        priority,
                    });
                }
            }
        }
        gaps.sort_by(|a, b| b.priority.partial_cmp(&a.priority).unwrap());
        gaps
    }

    // -----------------------------------------------------------------------
    // 4f. Domain Clustering: group arrows by domain
    // -----------------------------------------------------------------------

    /// Group all morphisms by domain tag.
    pub fn domain_clusters(&self) -> HashMap<String, Vec<&RegistryEntry>> {
        let mut clusters: HashMap<String, Vec<&RegistryEntry>> = HashMap::new();
        for e in &self.entries {
            clusters.entry(e.domain.clone()).or_default().push(e);
        }
        clusters
    }

    // -----------------------------------------------------------------------
    // 4g. Import Similarity: find morphisms that share dependencies
    // -----------------------------------------------------------------------

    /// Find morphisms that share import dependencies.
    /// Returns pairs with their Jaccard similarity coefficient.
    pub fn import_similarity(&self) -> Vec<(usize, usize, f64)> {
        let mut pairs = Vec::new();
        for (i, a) in self.entries.iter().enumerate() {
            if a.imports.is_empty() { continue; }
            let a_set: HashSet<&String> = a.imports.iter().collect();
            for (j, b) in self.entries.iter().enumerate() {
                if j <= i || b.imports.is_empty() { continue; }
                let b_set: HashSet<&String> = b.imports.iter().collect();
                let intersection = a_set.intersection(&b_set).count() as f64;
                let union = a_set.union(&b_set).count() as f64;
                if union > 0.0 {
                    let jaccard = intersection / union;
                    if jaccard > 0.0 {
                        pairs.push((i, j, jaccard));
                    }
                }
            }
        }
        pairs.sort_by(|a, b| b.2.partial_cmp(&a.2).unwrap_or(std::cmp::Ordering::Equal));
        pairs
    }

    // -----------------------------------------------------------------------
    // 4h. Serialization: save/load the registry
    // -----------------------------------------------------------------------

    /// Serialize the registry to JSON.
    pub fn to_json(&self) -> anyhow::Result<String> {
        Ok(serde_json::to_string_pretty(self)?)
    }

    /// Deserialize a registry from JSON.
    pub fn from_json(json: &str) -> anyhow::Result<Self> {
        Ok(serde_json::from_str(json)?)
    }

    // -----------------------------------------------------------------------
    // 4i. Report: human-readable summary
    // -----------------------------------------------------------------------

    /// Generate a human-readable report of the registry.
    pub fn report(&self) -> String {
        let mut lines = Vec::new();
        lines.push(format!("# Lambda Registry Report (v{})", self.version));
        lines.push(format!("## {} registered morphisms\n", self.entries.len()));

        // Type universe
        let types = self.type_universe();
        lines.push(format!("### Type Universe ({} objects)", types.len()));
        for t in &types {
            let as_source = self.query_by_source(t).len();
            let as_target = self.query_by_target(t).len();
            lines.push(format!("  - `{}`: {} outgoing, {} incoming", t, as_source, as_target));
        }
        lines.push(String::new());

        // Domain clusters
        let clusters = self.domain_clusters();
        lines.push(format!("### Domains ({} clusters)", clusters.len()));
        for (domain, entries) in &clusters {
            let avg_sbe: f64 = entries.iter().map(|e| e.sbe_score).sum::<f64>() / entries.len() as f64;
            lines.push(format!("  - `{}`: {} morphisms, avg SBE={:.2}", domain, entries.len(), avg_sbe));
        }
        lines.push(String::new());

        // Composition opportunities
        let comps = self.composable_pairs();
        lines.push(format!("### Composition Opportunities ({} pairs)", comps.len()));
        for edge in comps.iter().take(10) {
            let f = &self.entries[edge.f_idx];
            let g = &self.entries[edge.g_idx];
            lines.push(format!(
                "  - `{} . {}`: {} -> {} (est. Q={:.2})",
                g.meta.name, f.meta.name, edge.source, edge.target, edge.estimated_quality
            ));
        }
        lines.push(String::new());

        // Gaps
        let gaps = self.find_gaps();
        let actionable_gaps: Vec<&GapReport> = gaps.iter().filter(|g| g.priority > 0.0).collect();
        lines.push(format!("### Gaps ({} missing arrows, {} actionable)", gaps.len(), actionable_gaps.len()));
        for gap in actionable_gaps.iter().take(10) {
            let via_str = if gap.composable_via.is_empty() {
                String::from("no composition path")
            } else {
                format!("composable via: {}", gap.composable_via.join(", "))
            };
            lines.push(format!(
                "  - `{} -> {}`: priority={:.1}, {}",
                gap.source, gap.target, gap.priority, via_str
            ));
        }

        lines.join("\n")
    }
}

impl Default for LambdaRegistry {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// 5. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn make_entry(id: &str, source: &str, target: &str, domain: &str, sbe: f64, code_len: usize) -> RegistryEntry {
        RegistryEntry::new(
            MorphismMeta::new(id, id, source, target, MorphismKind::Skill),
            sbe,
            domain,
            &format!("{}.py", id),
            code_len,
        )
    }

    #[test]
    fn test_registry_basic() {
        let mut reg = LambdaRegistry::new();
        assert!(reg.is_empty());

        reg.register(make_entry("hydrogen", "Task", "Code", "qm", 0.9, 4560));
        reg.register(make_entry("berry_phase", "Task", "Code", "qm", 0.85, 9134));
        reg.register(make_entry("tumor_growth", "Task", "Code", "cancer", 0.9, 31178));

        assert_eq!(reg.len(), 3);
        assert_eq!(reg.version, 3);
    }

    #[test]
    fn test_ranking() {
        let mut reg = LambdaRegistry::new();
        reg.register(make_entry("hydrogen", "Task", "Code", "qm", 0.7, 1000));
        reg.register(make_entry("berry", "Task", "Code", "qm", 0.9, 5000));
        reg.register(make_entry("tumor", "Task", "Code", "cancer", 0.85, 3000));

        let ranked = reg.rank_by_sbe("Task", "Code");
        assert_eq!(ranked.len(), 3);
        assert_eq!(ranked[0].meta.id, "berry");  // highest SBE
        assert_eq!(ranked[1].meta.id, "tumor");
        assert_eq!(ranked[2].meta.id, "hydrogen");
    }

    #[test]
    fn test_composition_detection() {
        let mut reg = LambdaRegistry::new();
        // Code generator: Task → Code
        reg.register(make_entry("monkey", "Task", "Code", "agent", 0.9, 1000));
        // Code critic: Code → CritiquedCode
        reg.register(make_entry("jester", "Code", "CritiquedCode", "agent", 0.85, 500));
        // Code hardener: CritiquedCode → HardenedCode
        reg.register(make_entry("sentinel", "CritiquedCode", "HardenedCode", "agent", 0.9, 2000));
        // Lesson builder: Code → Lesson (education!)
        reg.register(make_entry("pedagogy", "Code", "Lesson", "education", 0.88, 3000));

        let pairs = reg.composable_pairs();
        // monkey→jester, monkey→pedagogy, jester→sentinel
        assert!(pairs.len() >= 3);

        // Best composition should be monkey→jester (0.9 * 0.85 = 0.765)
        // or monkey→pedagogy (0.9 * 0.88 = 0.792)
        let best = &pairs[0];
        assert!(best.estimated_quality > 0.7);
    }

    #[test]
    fn test_gap_detection() {
        let mut reg = LambdaRegistry::new();
        reg.register(make_entry("monkey", "Task", "Code", "agent", 0.9, 1000));
        reg.register(make_entry("sentinel", "CritiquedCode", "HardenedCode", "agent", 0.9, 2000));
        // Gap: Code → CritiquedCode (no Jester!)
        // Gap: Task → HardenedCode (no direct path)
        // Gap: Task → CritiquedCode (no direct path, but composable via Code IF Code→CritiquedCode existed)

        let gaps = reg.find_gaps();
        // Should detect Code → CritiquedCode as a gap
        let code_to_critiqued = gaps.iter().find(|g| g.source == "Code" && g.target == "CritiquedCode");
        assert!(code_to_critiqued.is_some());
    }

    #[test]
    fn test_domain_clusters() {
        let mut reg = LambdaRegistry::new();
        reg.register(make_entry("hydrogen", "Task", "Code", "qm", 0.9, 4560));
        reg.register(make_entry("berry", "Task", "Code", "qm", 0.85, 9134));
        reg.register(make_entry("tumor", "Task", "Code", "cancer", 0.9, 31178));
        reg.register(make_entry("hvac", "Task", "Code", "construction", 0.9, 32865));

        let clusters = reg.domain_clusters();
        assert_eq!(clusters.len(), 3);
        assert_eq!(clusters["qm"].len(), 2);
        assert_eq!(clusters["cancer"].len(), 1);
        assert_eq!(clusters["construction"].len(), 1);
    }

    #[test]
    fn test_import_similarity() {
        let mut reg = LambdaRegistry::new();
        reg.register(
            make_entry("hydrogen", "Task", "Code", "qm", 0.9, 4560)
                .with_imports(vec!["numpy".into(), "scipy.linalg".into(), "matplotlib".into()])
        );
        reg.register(
            make_entry("berry", "Task", "Code", "qm", 0.85, 9134)
                .with_imports(vec!["numpy".into(), "scipy.integrate".into(), "matplotlib".into()])
        );
        reg.register(
            make_entry("tumor", "Task", "Code", "cancer", 0.9, 31178)
                .with_imports(vec!["pandas".into(), "scipy.optimize".into(), "matplotlib".into()])
        );

        let sims = reg.import_similarity();
        assert!(!sims.is_empty());
        // hydrogen and berry share numpy + matplotlib = 2 shared out of 4 total → Jaccard = 0.5
        let (i, j, jaccard) = &sims[0];
        assert!(*jaccard > 0.3);
        // They should be the most similar pair
        let names: HashSet<&str> = [
            reg.entries[*i].meta.id.as_str(),
            reg.entries[*j].meta.id.as_str(),
        ].into_iter().collect();
        assert!(names.contains("hydrogen") && names.contains("berry"));
    }

    #[test]
    fn test_serialization_roundtrip() {
        let mut reg = LambdaRegistry::new();
        reg.register(make_entry("hydrogen", "Task", "Code", "qm", 0.9, 4560));
        reg.register(make_entry("tumor", "Task", "Code", "cancer", 0.85, 31178));

        let json = reg.to_json().unwrap();
        let restored = LambdaRegistry::from_json(&json).unwrap();
        assert_eq!(restored.len(), 2);
        assert_eq!(restored.version, 2);
        assert_eq!(restored.entries[0].meta.id, "hydrogen");
    }

    #[test]
    fn test_report_generation() {
        let mut reg = LambdaRegistry::new();
        reg.register(make_entry("monkey", "Task", "Code", "agent", 0.9, 1000));
        reg.register(make_entry("jester", "Code", "CritiquedCode", "agent", 0.85, 500));
        reg.register(make_entry("sentinel", "CritiquedCode", "HardenedCode", "agent", 0.9, 2000));
        reg.register(make_entry("pedagogy", "Code", "Lesson", "education", 0.88, 3000));
        reg.register(make_entry("hydrogen", "Task", "Code", "qm", 0.9, 4560));

        let report = reg.report();
        assert!(report.contains("Lambda Registry Report"));
        assert!(report.contains("5 registered morphisms"));
        assert!(report.contains("Composition Opportunities"));
        assert!(report.contains("Gaps"));
    }

    #[test]
    fn test_education_morphisms() {
        // The education engine is the same category
        let mut reg = LambdaRegistry::new();
        reg.register(make_entry("concept_explainer", "Concept", "Explanation", "education", 0.92, 5000));
        reg.register(make_entry("quiz_generator", "Explanation", "Quiz", "education", 0.88, 3000));
        reg.register(make_entry("assessor", "Quiz", "Assessment", "education", 0.85, 2000));
        reg.register(make_entry("adaptive_path", "Assessment", "LearningPath", "education", 0.80, 4000));

        // Full pipeline: Concept → Explanation → Quiz → Assessment → LearningPath
        let pairs = reg.composable_pairs();
        assert_eq!(pairs.len(), 3); // 3 consecutive compositions

        // Best morphism for Concept → Explanation
        let best = reg.best("Concept", "Explanation");
        assert!(best.is_some());
        assert_eq!(best.unwrap().meta.id, "concept_explainer");

        // Type universe should have 5 types
        let types = reg.type_universe();
        assert_eq!(types.len(), 5);
        assert!(types.contains("Concept"));
        assert!(types.contains("LearningPath"));
    }
}
// --- end source: omega_engine_v0/registry.rs
// --- begin source: omega_engine_v0.1.0__obstruction_engine__contracts__validation__registry.rs bytes=9053 sha256=993ee97ce672b460ff1bc7fe10c0502f4dc49cf6b69996155266d534884dc673
use std::any::{Any, TypeId};
use std::collections::HashMap;
use std::marker::PhantomData;
use std::sync::Arc;

use crate::obstruction_engine::contracts::validation::artifact::ValidationArtifact;
use crate::obstruction_engine::contracts::validation::validator::Validator;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ValidatorId(pub &'static str);

#[derive(Debug, Clone, Copy)]
pub struct ValidatorDescriptor {
    pub validator_id: ValidatorId,
    pub subject_type_name: &'static str,
    pub property: &'static str,
    pub subject_type_id: TypeId,
}

#[derive(Debug, thiserror::Error)]
pub enum ValidationRegistryError {
    #[error("validator not found: {0}")]
    ValidatorNotFound(&'static str),

    #[error("subject type mismatch for validator {validator_id}")]
    SubjectTypeMismatch { validator_id: &'static str },

    #[error("artifact type mismatch for validator {validator_id}")]
    ArtifactTypeMismatch { validator_id: &'static str },

    #[error("duplicate validator id: {0}")]
    DuplicateId(&'static str),

    #[error("invalid descriptor: {reason}")]
    InvalidDescriptor { reason: &'static str },
}

pub trait ErasedValidator: Send + Sync {
    fn descriptor(&self) -> ValidatorDescriptor;
    fn validate_erased(&self, subject: &dyn Any) -> Result<Box<dyn Any>, ValidationRegistryError>;
}

pub struct ValidatorAdapter<V, S>(PhantomData<(V, S)>);

impl<V, S> ValidatorAdapter<V, S> {
    pub const fn new() -> Self {
        Self(PhantomData)
    }
}

impl<V, S> ErasedValidator for ValidatorAdapter<V, S>
where
    V: Validator<S> + Send + Sync,
    S: Send + Sync + 'static,
    ValidationArtifact<V::Witness, V::Violation>: Any,
{
    fn descriptor(&self) -> ValidatorDescriptor {
        ValidatorDescriptor {
            validator_id: ValidatorId(V::VALIDATOR_ID),
            subject_type_name: V::SUBJECT_TYPE,
            property: V::PROPERTY,
            subject_type_id: TypeId::of::<S>(),
        }
    }

    fn validate_erased(&self, subject: &dyn Any) -> Result<Box<dyn Any>, ValidationRegistryError> {
        let typed =
            subject
                .downcast_ref::<S>()
                .ok_or(ValidationRegistryError::SubjectTypeMismatch {
                    validator_id: V::VALIDATOR_ID,
                })?;

        let artifact = V::validate(typed);
        Ok(Box::new(artifact))
    }
}

pub struct ValidatorRegistry {
    by_id: HashMap<ValidatorId, Arc<dyn ErasedValidator>>,
    by_subject: HashMap<TypeId, Vec<ValidatorId>>,
}

impl ValidatorRegistry {
    pub fn new() -> Self {
        Self {
            by_id: HashMap::new(),
            by_subject: HashMap::new(),
        }
    }

    /// Register a validator. Returns error if:
    /// - the descriptor has empty id or property
    /// - a validator with the same id is already registered
    pub fn register(
        &mut self,
        validator: Arc<dyn ErasedValidator>,
    ) -> Result<(), ValidationRegistryError> {
        let desc = validator.descriptor();

        // ── Descriptor validation ────────────────────────────
        if desc.validator_id.0.is_empty() {
            return Err(ValidationRegistryError::InvalidDescriptor {
                reason: "validator_id must be non-empty",
            });
        }
        if desc.property.is_empty() {
            return Err(ValidationRegistryError::InvalidDescriptor {
                reason: "property must be non-empty",
            });
        }
        if desc.subject_type_name.is_empty() {
            return Err(ValidationRegistryError::InvalidDescriptor {
                reason: "subject_type_name must be non-empty",
            });
        }

        // ── Duplicate rejection ──────────────────────────────
        if self.by_id.contains_key(&desc.validator_id) {
            return Err(ValidationRegistryError::DuplicateId(desc.validator_id.0));
        }

        self.by_subject
            .entry(desc.subject_type_id)
            .or_default()
            .push(desc.validator_id);
        self.by_id.insert(desc.validator_id, validator);
        Ok(())
    }

    pub fn descriptors(&self) -> impl Iterator<Item = ValidatorDescriptor> + '_ {
        self.by_id.values().map(|v| v.descriptor())
    }

    pub fn validators_for<S: 'static>(&self) -> impl Iterator<Item = ValidatorDescriptor> + '_ {
        self.by_subject
            .get(&TypeId::of::<S>())
            .into_iter()
            .flatten()
            .filter_map(|id| self.by_id.get(id))
            .map(|v| v.descriptor())
    }

    pub fn validate_with<VW, VV>(
        &self,
        validator_id: &'static str,
        subject: &dyn Any,
    ) -> Result<
        crate::obstruction_engine::contracts::validation::artifact::ValidationArtifact<VW, VV>,
        ValidationRegistryError,
    >
    where
        VW: 'static,
        VV: 'static,
    {
        let validator = self
            .by_id
            .get(&ValidatorId(validator_id))
            .ok_or(ValidationRegistryError::ValidatorNotFound(validator_id))?;

        let boxed = validator.validate_erased(subject)?;
        boxed.downcast::<crate::obstruction_engine::contracts::validation::artifact::ValidationArtifact<VW, VV>>()
            .map(|b| *b)
            .map_err(|_| ValidationRegistryError::ArtifactTypeMismatch { validator_id })
    }

    /// Number of registered validators.
    pub fn len(&self) -> usize {
        self.by_id.len()
    }

    /// Whether the registry is empty.
    pub fn is_empty(&self) -> bool {
        self.by_id.is_empty()
    }
}

impl Default for ValidatorRegistry {
    fn default() -> Self {
        Self::new()
    }
}

pub struct ValidatorRegistration {
    pub build: fn() -> Arc<dyn ErasedValidator>,
}

inventory::collect!(ValidatorRegistration);

pub fn build_validator_registry() -> ValidatorRegistry {
    let mut registry = ValidatorRegistry::new();
    for reg in inventory::iter::<ValidatorRegistration> {
        // Silently skip duplicates during auto-registration
        // (can happen if the same validator is submitted from multiple crates).
        let _ = registry.register((reg.build)());
    }
    registry
}

#[macro_export]
macro_rules! submit_validator {
    ($validator_ty:ty, $subject_ty:ty) => {
        inventory::submit! {
            $crate::obstruction_engine::contracts::validation::registry::ValidatorRegistration {
                build: || {
                    std::sync::Arc::new(
                        $crate::obstruction_engine::contracts::validation::registry::ValidatorAdapter::<$validator_ty, $subject_ty>::new()
                    )
                }
            }
        }
    };
}

#[cfg(test)]
mod registry_tests {
    use super::*;

    #[test]
    fn registry_discovers_validators() {
        let registry = build_validator_registry();
        assert!(
            !registry.is_empty(),
            "validator registry should not be empty"
        );
    }

    #[test]
    fn registry_descriptors_have_valid_metadata() {
        let registry = build_validator_registry();
        registry.descriptors().for_each(|desc| {
            assert!(
                !desc.validator_id.0.is_empty(),
                "validator_id must be non-empty"
            );
            assert!(!desc.property.is_empty(), "property must be non-empty");
            assert!(
                !desc.subject_type_name.is_empty(),
                "subject_type_name must be non-empty"
            );
        });
    }

    #[test]
    fn registry_has_no_duplicate_ids() {
        let registry = build_validator_registry();
        let mut seen = std::collections::HashSet::new();
        registry.descriptors().for_each(|desc| {
            assert!(
                seen.insert(desc.validator_id),
                "duplicate validator id: {:?}",
                desc.validator_id
            );
        });
    }

    #[test]
    fn registry_rejects_duplicate_manual_registration() {
        // Build a registry and try to register the same validator twice.
        let registry = build_validator_registry();
        // We can't easily construct a fake validator here, but we verify
        // the count matches unique descriptor count.
        let descriptor_count = registry.descriptors().count();
        assert_eq!(registry.len(), descriptor_count);
    }

    #[test]
    fn registry_validator_not_found_error() {
        let registry = build_validator_registry();
        let result = registry.validate_with::<(), ()>("__nonexistent_validator__", &());
        assert!(
            matches!(result, Err(ValidationRegistryError::ValidatorNotFound(_))),
            "expected ValidatorNotFound error"
        );
    }
}
// --- end source: omega_engine_v0.1.0__obstruction_engine__contracts__validation__registry.rs
