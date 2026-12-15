// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__lambda_registry.rs bytes=35567 sha256=2651766df9e31b2494962abf5eb2ce4eed1eb712cab73a60f42a4d6f0f73a06b
//! --- yaml
//! title: registry
//! file_name: lambda_registry.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/registry.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! lambda: L161
//! tower_address: ascent/lambdas/l161/lambda_registry.rs
//! content_hash: a79bfd44c51e88d30be70a658a4c1e3db9c175b5e4973281ea7459ed87282920
//! version: 2
//! ---
//! # Lambda Registry — The Catalog of All Arrows
//!
//! Every hardened lambda, prompt, agent, skill, and education engine
//! in the system is registered here as a typed morphism. The registry
//! enables:
//!
//! - **Ranking**: sort all morphisms by SBE score for a given source->target
//! - **Composition Analysis**: which arrows can compose (shared types)?
//! - **Gap Detection**: what source->target pairs have no arrows?
//! - **Domain Clustering**: which arrows share import dependencies?
//! - **Evolution Tracking** (TODO): track how SBE scores change over time for a given task
//!
//! This is Level 1-2 of the self-modification ladder. Without this catalog,
//! the system is a leaf-generator. With it, the system can reason
//! about its own structure.
//!
//! ## Architecture
//!
//! ```text
//! +----------------------------------------------+
//! |              LambdaRegistry                   |
//! |                                              |
//! |  entries: Vec<RegistryEntry>                  |
//! |                                              |
//! |  +-------------------------------------+     |
//! |  | RegistryEntry                       |     |
//! |  |  meta: MorphismMeta                 |     |
//! |  |  sbe_score: f64                     |     |
//! |  |  domain: String                     |     |
//! |  |  imports: Vec<String>               |     |
//! |  |  file_path: String                  |     |
//! |  |  code_len: usize                    |     |
//! |  |  created_at: String                 |     |
//! |  |  iteration_count: u32               |     |
//! |  |  tags: Vec<String>                  |     |
//! |  +-------------------------------------+     |
//! |                                              |
//! |  query_by_source(s) -> Vec<&Entry>            |
//! |  query_by_target(t) -> Vec<&Entry>            |
//! |  composable_pairs() -> Vec<CompositionEdge>   |
//! |  find_gaps() -> Vec<GapReport>               |
//! |  rank_by_sbe(source, target) -> Vec<&Entry>   |
//! |  domain_clusters() -> HashMap<String, Vec>    |
//! +----------------------------------------------+
//! ```

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

use crate::ascent::lambdas::l161::structcat::{Genome, MorphismClass, MorphismKind, MorphismMeta};
use crate::omega_engine::omega_engine_physics::PhysicalInvariant;

// ---------------------------------------------------------------------------
// 1. RegistryEntry — a morphism + its operational metadata
// ---------------------------------------------------------------------------

/// A single entry in the Lambda Registry. Contains the categorical metadata
/// (from MorphismMeta) plus operational data (SBE score, file path, domain).
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RegistryEntry {
    /// Categorical metadata: source, target, kind, depth
    pub meta: MorphismMeta,

    /// SBE quality score from the Diamond Press audit (0.0-1.0)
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

    /// The top-level topological class (Fold, Unfold, Rewrite, Verification)
    #[serde(default)]
    pub morphism_class: MorphismClass,

    /// Optional genome sequence if this Lambda is a recombination of primitives
    #[serde(default)]
    pub genome: Option<Genome>,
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
            morphism_class: MorphismClass::Unknown,
            genome: None,
        }
    }

    /// Add an invariant profile
    pub fn with_invariants(mut self, invariants: Vec<PhysicalInvariant>) -> Self {
        self.invariant_profile = invariants;
        self
    }

    /// Add a MorphismClass classification
    pub fn with_morphism_class(mut self, class: MorphismClass) -> Self {
        self.morphism_class = class;
        self
    }

    /// Set the Genome sequence for complex lambdas
    pub fn with_genome(mut self, genome: Genome) -> Self {
        self.genome = Some(genome);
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

/// Represents a composable pair: g . f where f.target == g.source.
/// This is a potential pipeline the system could build.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompositionEdge {
    /// Index of f (the first morphism)
    pub f_idx: usize,
    /// Index of g (the second morphism)
    pub g_idx: usize,
    /// The source->target of the composed arrow
    pub source: String,
    pub target: String,
    /// Product of SBE scores (heuristic for composition quality)
    pub estimated_quality: f64,
}

// ---------------------------------------------------------------------------
// 3. GapReport — source->target pairs with no arrows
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
    /// This is the "pickup" side of the Python -> Rust handover.
    pub fn load_all<P: AsRef<std::path::Path>>(
        &mut self,
        knowledge_base_root: P,
    ) -> anyhow::Result<usize> {
        use crate::omega_engine::omega_engine_python_bridge as python_bridge;
        use std::fs;

        let mut count = 0;
        let root = knowledge_base_root.as_ref();

        // 1. Scan for Promoted Morphisms (Categorical Manifests)
        let promoted_dir = root.join(".promoted_prompts");
        if promoted_dir.exists() {
            fs::read_dir(promoted_dir)?
                .filter_map(|entry| entry.ok())
                .filter(|entry| entry.path().extension().and_then(|s| s.to_str()) == Some("jsonl"))
                .try_for_each(|entry| -> anyhow::Result<()> {
                    let content = fs::read_to_string(entry.path())?;
                    let raw_entries = python_bridge::ingest_jsonl(&content);

                    raw_entries
                        .into_iter()
                        .filter_map(|raw| match raw {
                            python_bridge::RegistryEntry::Morphism(m) => Some(m),
                            _ => None,
                        })
                        .for_each(|m| {
                            let meta = MorphismMeta::new(
                                &m.name,
                                &m.name,
                                &m.source_type,
                                &m.target_type,
                                MorphismKind::Compute,
                                vec![],
                            );
                            let reg_entry = RegistryEntry::new(
                                meta, 0.9, // Default for promoted
                                "physics", &m.file, 0,
                            )
                            .with_imports(m.imports);
                            self.register(reg_entry);
                            count += 1;
                        });
                    Ok(())
                })?;
        }

        // 2. Scan for Hardened Lambda Registry (Sovereign Indices)
        let hardened_file = root.join(".hardened_lambdas").join("lambda_registry.jsonl");
        if hardened_file.exists() {
            let content = fs::read_to_string(hardened_file)?;
            content
                .lines()
                .filter(|l| !l.trim().is_empty())
                .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
                .for_each(|flat| {
                    let id = flat["id"].as_str().unwrap_or("unknown").to_string();
                    let name = flat["name"].as_str().unwrap_or("unknown").to_string();
                    let domain = flat["domain"].as_str().unwrap_or("physics").to_string();
                    let file = flat["source_file"]
                        .as_str()
                        .or(flat["module"].as_str())
                        .unwrap_or("unknown.py")
                        .to_string();

                    // Map string to topological class
                    let class_str = flat["lambda_type"].as_str().unwrap_or("unknown");
                    let morphism_class = match class_str.to_lowercase().as_str() {
                        "fold" | "f-algebra" => MorphismClass::Fold,
                        "unfold" | "f-coalgebra" => MorphismClass::Unfold,
                        "rewrite" | "endofunctor" => MorphismClass::Rewrite,
                        "verification" | "natural_transformation" => MorphismClass::Verification,
                        _ => MorphismClass::Unknown,
                    };

                    // Construct a standard meta record from the flat index
                    let meta = MorphismMeta::new(
                        &id,
                        &name,
                        "Problem", // Flat index usually lacks type-level domain/codomain
                        "Solution",
                        MorphismKind::Compute,
                        vec![],
                    );

                    let reg_entry = RegistryEntry::new(
                        meta,
                        flat["sbe_score"].as_f64().unwrap_or(1.0),
                        &domain,
                        &file,
                        flat["code_lines"].as_u64().unwrap_or(0) as usize,
                    )
                    .with_morphism_class(morphism_class);
                    self.register(reg_entry);
                    count += 1;
                });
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
        self.entries.iter().filter(|e| e.domain == domain).collect()
    }

    /// All morphisms of a given kind.
    pub fn query_by_kind(&self, kind: MorphismKind) -> Vec<&RegistryEntry> {
        self.entries
            .iter()
            .filter(|e| e.meta.kind == kind)
            .collect()
    }

    // -----------------------------------------------------------------------
    // 4b. Ranking: sort by SBE for a given source->target
    // -----------------------------------------------------------------------

    /// All morphisms from source->target, ranked by SBE score (best first).
    /// This is the partial order on Hom(A, B).
    pub fn rank_by_sbe(&self, source: &str, target: &str) -> Vec<&RegistryEntry> {
        let mut matches: Vec<&RegistryEntry> = self
            .entries
            .iter()
            .filter(|e| e.meta.source == source && e.meta.target == target)
            .collect();
        matches.sort_by(|a, b| {
            b.sbe_score
                .partial_cmp(&a.sbe_score)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        matches
    }

    /// Best morphism for source->target (highest SBE).
    pub fn best(&self, source: &str, target: &str) -> Option<&RegistryEntry> {
        self.rank_by_sbe(source, target).first().copied()
    }

    // -----------------------------------------------------------------------
    // 4c. Composition Analysis: which arrows can pipe together?
    // -----------------------------------------------------------------------

    /// Find all composable pairs (f, g) where f.target == g.source.
    /// These are potential pipelines the system could build.
    pub fn composable_pairs(&self) -> Vec<CompositionEdge> {
        let mut edges: Vec<CompositionEdge> = self
            .entries
            .iter()
            .enumerate()
            .flat_map(|(i, f)| {
                self.entries
                    .iter()
                    .enumerate()
                    .filter(move |(j, g)| i != *j && f.meta.target == g.meta.source)
                    .map(move |(j, g)| CompositionEdge {
                        f_idx: i,
                        g_idx: j,
                        source: f.meta.source.clone(),
                        target: g.meta.target.clone(),
                        estimated_quality: f.sbe_score * g.sbe_score,
                    })
            })
            .collect();
        // Sort by estimated quality (best compositions first)
        edges.sort_by(|a, b| {
            b.estimated_quality
                .partial_cmp(&a.estimated_quality)
                .unwrap()
        });
        edges
    }

    // -----------------------------------------------------------------------
    // 4d. Type Universe: all objects (types) in the category
    // -----------------------------------------------------------------------

    /// All distinct types (objects) that appear as sources or targets.
    pub fn type_universe(&self) -> HashSet<String> {
        self.entries
            .iter()
            .flat_map(|e| [e.meta.source.clone(), e.meta.target.clone()])
            .collect()
    }

    // -----------------------------------------------------------------------
    // 4e. Gap Detection: find missing arrows
    // -----------------------------------------------------------------------

    /// Find source->target pairs where:
    /// - The source appears as a source in some morphism
    /// - The target appears as a target in some morphism
    /// - But no direct morphism source->target exists
    ///
    /// These are the "holes" in the category that the system could fill.
    pub fn find_gaps(&self) -> Vec<GapReport> {
        // Use the full type universe (all types appearing as source OR target)
        // so gaps like Code->CritiquedCode are detected even when "Code" only
        // appears as a target and "CritiquedCode" only as a source.
        let all_types = self.type_universe();

        // Existing direct arrows
        let existing: HashSet<(String, String)> = self
            .entries
            .iter()
            .map(|e| (e.meta.source.clone(), e.meta.target.clone()))
            .collect();

        let mut gaps: Vec<GapReport> = all_types
            .iter()
            .flat_map(|s| all_types.iter().map(move |t| (s, t)))
            .filter(|(s, t)| s != t && !existing.contains(&((*s).clone(), (*t).clone())))
            .map(|(s, t)| {
                // Check if composable via intermediate types
                let via: Vec<String> = self
                    .type_universe()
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

                GapReport {
                    source: s.clone(),
                    target: t.clone(),
                    composable_via: via,
                    priority,
                }
            })
            .collect();
        gaps.sort_by(|a, b| b.priority.partial_cmp(&a.priority).unwrap());
        gaps
    }

    // -----------------------------------------------------------------------
    // 4f. Domain Clustering: group arrows by domain
    // -----------------------------------------------------------------------

    /// Group all morphisms by domain tag.
    pub fn domain_clusters(&self) -> HashMap<String, Vec<&RegistryEntry>> {
        self.entries.iter().fold(HashMap::new(), |mut clusters, e| {
            clusters.entry(e.domain.clone()).or_default().push(e);
            clusters
        })
    }

    // -----------------------------------------------------------------------
    // 4g. Import Similarity: find morphisms that share dependencies
    // -----------------------------------------------------------------------

    /// Find morphisms that share import dependencies.
    /// Returns pairs with their Jaccard similarity coefficient.
    pub fn import_similarity(&self) -> Vec<(usize, usize, f64)> {
        let mut pairs: Vec<(usize, usize, f64)> = self
            .entries
            .iter()
            .enumerate()
            .filter(|(_, a)| !a.imports.is_empty())
            .flat_map(|(i, a)| {
                let a_set: HashSet<&String> = a.imports.iter().collect();
                self.entries
                    .iter()
                    .enumerate()
                    .filter(move |(j, b)| *j > i && !b.imports.is_empty())
                    .filter_map(move |(j, b)| {
                        let b_set: HashSet<&String> = b.imports.iter().collect();
                        let intersection = a_set.intersection(&b_set).count() as f64;
                        let union = a_set.union(&b_set).count() as f64;
                        if union > 0.0 {
                            let jaccard = intersection / union;
                            if jaccard > 0.0 {
                                return Some((i, j, jaccard));
                            }
                        }
                        None
                    })
            })
            .collect();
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
        types.iter().for_each(|t| {
            let as_source = self.query_by_source(t).len();
            let as_target = self.query_by_target(t).len();
            lines.push(format!(
                "  - `{}`: {} outgoing, {} incoming",
                t, as_source, as_target
            ));
        });
        lines.push(String::new());

        // Domain clusters
        let clusters = self.domain_clusters();
        lines.push(format!("### Domains ({} clusters)", clusters.len()));
        clusters.iter().for_each(|(domain, entries)| {
            let avg_sbe: f64 =
                entries.iter().map(|e| e.sbe_score).sum::<f64>() / entries.len() as f64;
            lines.push(format!(
                "  - `{}`: {} morphisms, avg SBE={:.2}",
                domain,
                entries.len(),
                avg_sbe
            ));
        });
        lines.push(String::new());

        // Composition opportunities
        let comps = self.composable_pairs();
        lines.push(format!(
            "### Composition Opportunities ({} pairs)",
            comps.len()
        ));
        comps.iter().take(10).for_each(|edge| {
            let f = &self.entries[edge.f_idx];
            let g = &self.entries[edge.g_idx];
            lines.push(format!(
                "  - `{} . {}`: {} -> {} (est. Q={:.2})",
                g.meta.name, f.meta.name, edge.source, edge.target, edge.estimated_quality
            ));
        });
        lines.push(String::new());

        // Gaps
        let gaps = self.find_gaps();
        let actionable_gaps: Vec<&GapReport> = gaps.iter().filter(|g| g.priority > 0.0).collect();
        lines.push(format!(
            "### Gaps ({} missing arrows, {} actionable)",
            gaps.len(),
            actionable_gaps.len()
        ));
        actionable_gaps.iter().take(10).for_each(|gap| {
            let via_str = if gap.composable_via.is_empty() {
                String::from("no composition path")
            } else {
                format!("composable via: {}", gap.composable_via.join(", "))
            };
            lines.push(format!(
                "  - `{} -> {}`: priority={:.1}, {}",
                gap.source, gap.target, gap.priority, via_str
            ));
        });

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

    fn make_entry(
        id: &str,
        source: &str,
        target: &str,
        domain: &str,
        sbe: f64,
        code_len: usize,
    ) -> RegistryEntry {
        RegistryEntry::new(
            MorphismMeta::new(id, id, source, target, MorphismKind::Compute, vec![]),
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
        reg.register(make_entry(
            "tumor_growth",
            "Task",
            "Code",
            "cancer",
            0.9,
            31178,
        ));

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
        assert_eq!(ranked[0].meta.id, "berry"); // highest SBE
        assert_eq!(ranked[1].meta.id, "tumor");
        assert_eq!(ranked[2].meta.id, "hydrogen");
    }

    #[test]
    fn test_composition_detection() {
        let mut reg = LambdaRegistry::new();
        // Code generator: Task -> Code
        reg.register(make_entry("monkey", "Task", "Code", "agent", 0.9, 1000));
        // Code critic: Code -> CritiquedCode
        reg.register(make_entry(
            "jester",
            "Code",
            "CritiquedCode",
            "agent",
            0.85,
            500,
        ));
        // Code hardener: CritiquedCode -> HardenedCode
        reg.register(make_entry(
            "sentinel",
            "CritiquedCode",
            "HardenedCode",
            "agent",
            0.9,
            2000,
        ));
        // Lesson builder: Code -> Lesson (education!)
        reg.register(make_entry(
            "pedagogy",
            "Code",
            "Lesson",
            "education",
            0.88,
            3000,
        ));

        let pairs = reg.composable_pairs();
        // begemot->koroviev, begemot->pedagogy, koroviev->woland
        assert!(pairs.len() >= 3);

        // Best composition should be begemot->koroviev (0.9 * 0.85 = 0.765)
        // or begemot->pedagogy (0.9 * 0.88 = 0.792)
        let best = &pairs[0];
        assert!(best.estimated_quality > 0.7);
    }

    #[test]
    fn test_gap_detection() {
        let mut reg = LambdaRegistry::new();
        reg.register(make_entry("monkey", "Task", "Code", "agent", 0.9, 1000));
        reg.register(make_entry(
            "sentinel",
            "CritiquedCode",
            "HardenedCode",
            "agent",
            0.9,
            2000,
        ));
        // Gap: Code -> CritiquedCode (no Koroviev!)
        // Gap: Task -> HardenedCode (no direct path)
        // Gap: Task -> CritiquedCode (no direct path, but composable via Code IF Code->CritiquedCode existed)

        let gaps = reg.find_gaps();
        // Should detect Code -> CritiquedCode as a gap
        let code_to_critiqued = gaps
            .iter()
            .find(|g| g.source == "Code" && g.target == "CritiquedCode");
        assert!(code_to_critiqued.is_some());
    }

    #[test]
    fn test_domain_clusters() {
        let mut reg = LambdaRegistry::new();
        reg.register(make_entry("hydrogen", "Task", "Code", "qm", 0.9, 4560));
        reg.register(make_entry("berry", "Task", "Code", "qm", 0.85, 9134));
        reg.register(make_entry("tumor", "Task", "Code", "cancer", 0.9, 31178));
        reg.register(make_entry(
            "hvac",
            "Task",
            "Code",
            "construction",
            0.9,
            32865,
        ));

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
            make_entry("hydrogen", "Task", "Code", "qm", 0.9, 4560).with_imports(vec![
                "numpy".into(),
                "scipy.linalg".into(),
                "matplotlib".into(),
            ]),
        );
        reg.register(
            make_entry("berry", "Task", "Code", "qm", 0.85, 9134).with_imports(vec![
                "numpy".into(),
                "scipy.integrate".into(),
                "matplotlib".into(),
            ]),
        );
        reg.register(
            make_entry("tumor", "Task", "Code", "cancer", 0.9, 31178).with_imports(vec![
                "pandas".into(),
                "scipy.optimize".into(),
                "matplotlib".into(),
            ]),
        );

        let sims = reg.import_similarity();
        assert!(!sims.is_empty());
        // hydrogen and berry share numpy + matplotlib = 2 shared out of 4 total -> Jaccard = 0.5
        let (i, j, jaccard) = &sims[0];
        assert!(*jaccard > 0.3);
        // They should be the most similar pair
        let names: HashSet<&str> = [
            reg.entries[*i].meta.id.as_str(),
            reg.entries[*j].meta.id.as_str(),
        ]
        .into_iter()
        .collect();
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
        reg.register(make_entry(
            "jester",
            "Code",
            "CritiquedCode",
            "agent",
            0.85,
            500,
        ));
        reg.register(make_entry(
            "sentinel",
            "CritiquedCode",
            "HardenedCode",
            "agent",
            0.9,
            2000,
        ));
        reg.register(make_entry(
            "pedagogy",
            "Code",
            "Lesson",
            "education",
            0.88,
            3000,
        ));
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
        reg.register(make_entry(
            "concept_explainer",
            "Concept",
            "Explanation",
            "education",
            0.92,
            5000,
        ));
        reg.register(make_entry(
            "quiz_generator",
            "Explanation",
            "Quiz",
            "education",
            0.88,
            3000,
        ));
        reg.register(make_entry(
            "assessor",
            "Quiz",
            "Assessment",
            "education",
            0.85,
            2000,
        ));
        reg.register(make_entry(
            "adaptive_path",
            "Assessment",
            "LearningPath",
            "education",
            0.80,
            4000,
        ));

        // Full pipeline: Concept -> Explanation -> Quiz -> Assessment -> LearningPath
        let pairs = reg.composable_pairs();
        assert_eq!(pairs.len(), 3); // 3 consecutive compositions

        // Best morphism for Concept -> Explanation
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
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__lambda_registry.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__lambda_registry.rs bytes=24279 sha256=1fc143786af96a3b026ea06454dd81551ee65f733b977e66301e2d60e98f45ec

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

use crate::ascent::lambdas::l161::structcat::{Genome, MorphismClass, MorphismKind, MorphismMeta};
use crate::omega_engine::omega_engine_physics::PhysicalInvariant;

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct RegistryEntry {
    pub meta: MorphismMeta,

    pub sbe_score: f64,

    pub domain: String,

    pub imports: Vec<String>,

    pub file_path: String,

    pub code_len: usize,

    pub created_at: String,

    pub iteration_count: u32,

    pub tags: Vec<String>,

    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub invariant_profile: Vec<PhysicalInvariant>,

    #[serde(default)]
    pub morphism_class: MorphismClass,

    #[serde(default)]
    pub genome: Option<Genome>,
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
            morphism_class: MorphismClass::Unknown,
            genome: None,
        }
    }

    pub fn with_invariants(mut self, invariants: Vec<PhysicalInvariant>) -> Self {
        self.invariant_profile = invariants;
        self
    }

    pub fn with_morphism_class(mut self, class: MorphismClass) -> Self {
        self.morphism_class = class;
        self
    }

    pub fn with_genome(mut self, genome: Genome) -> Self {
        self.genome = Some(genome);
        self
    }

    pub fn with_imports(mut self, imports: Vec<String>) -> Self {
        self.imports = imports;
        self
    }

    pub fn with_tags(mut self, tags: Vec<String>) -> Self {
        self.tags = tags;
        self
    }

    pub fn with_timestamp(mut self, ts: &str) -> Self {
        self.created_at = ts.to_string();
        self
    }

    pub fn with_iterations(mut self, n: u32) -> Self {
        self.iteration_count = n;
        self
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CompositionEdge {
    pub f_idx: usize,
    pub g_idx: usize,
    pub source: String,
    pub target: String,
    pub estimated_quality: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GapReport {
    pub source: String,
    pub target: String,
    pub composable_via: Vec<String>,
    pub priority: f64,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LambdaRegistry {
    pub entries: Vec<RegistryEntry>,
    pub version: u64,
}

impl LambdaRegistry {
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
            version: 0,
        }
    }

    pub fn register(&mut self, entry: RegistryEntry) {
        self.entries.push(entry);
        self.version += 1;
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn load_all<P: AsRef<std::path::Path>>(
        &mut self,
        knowledge_base_root: P,
    ) -> anyhow::Result<usize> {
        use crate::omega_engine::omega_engine_python_bridge as python_bridge;
        use std::fs;

        let mut count = 0;
        let root = knowledge_base_root.as_ref();

        let promoted_dir = root.join(".promoted_prompts");
        if promoted_dir.exists() {
            fs::read_dir(promoted_dir)?
                .filter_map(|entry| entry.ok())
                .filter(|entry| entry.path().extension().and_then(|s| s.to_str()) == Some("jsonl"))
                .try_for_each(|entry| -> anyhow::Result<()> {
                    let content = fs::read_to_string(entry.path())?;
                    let raw_entries = python_bridge::ingest_jsonl(&content);

                    raw_entries
                        .into_iter()
                        .filter_map(|raw| match raw {
                            python_bridge::RegistryEntry::Morphism(m) => Some(m),
                            _ => None,
                        })
                        .for_each(|m| {
                            let meta = MorphismMeta::new(
                                &m.name,
                                &m.name,
                                &m.source_type,
                                &m.target_type,
                                MorphismKind::Compute,
                                vec![],
                            );
                            let reg_entry = RegistryEntry::new(
                                meta, 0.9, // Default for promoted
                                "physics", &m.file, 0,
                            )
                            .with_imports(m.imports);
                            self.register(reg_entry);
                            count += 1;
                        });
                    Ok(())
                })?;
        }

        let hardened_file = root.join(".hardened_lambdas").join("lambda_registry.jsonl");
        if hardened_file.exists() {
            let content = fs::read_to_string(hardened_file)?;
            content
                .lines()
                .filter(|l| !l.trim().is_empty())
                .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
                .for_each(|flat| {
                    let id = flat["id"].as_str().unwrap_or("unknown").to_string();
                    let name = flat["name"].as_str().unwrap_or("unknown").to_string();
                    let domain = flat["domain"].as_str().unwrap_or("physics").to_string();
                    let file = flat["source_file"]
                        .as_str()
                        .or(flat["module"].as_str())
                        .unwrap_or("unknown.py")
                        .to_string();

                    let class_str = flat["lambda_type"].as_str().unwrap_or("unknown");
                    let morphism_class = match class_str.to_lowercase().as_str() {
                        "fold" | "f-algebra" => MorphismClass::Fold,
                        "unfold" | "f-coalgebra" => MorphismClass::Unfold,
                        "rewrite" | "endofunctor" => MorphismClass::Rewrite,
                        "verification" | "natural_transformation" => MorphismClass::Verification,
                        _ => MorphismClass::Unknown,
                    };

                    let meta = MorphismMeta::new(
                        &id,
                        &name,
                        "Problem", // Flat index usually lacks type-level domain/codomain
                        "Solution",
                        MorphismKind::Compute,
                        vec![],
                    );

                    let reg_entry = RegistryEntry::new(
                        meta,
                        flat["sbe_score"].as_f64().unwrap_or(1.0),
                        &domain,
                        &file,
                        flat["code_lines"].as_u64().unwrap_or(0) as usize,
                    )
                    .with_morphism_class(morphism_class);
                    self.register(reg_entry);
                    count += 1;
                });
        }

        Ok(count)
    }

    pub fn query_by_source(&self, source: &str) -> Vec<&RegistryEntry> {
        self.entries
            .iter()
            .filter(|e| e.meta.source == source)
            .collect()
    }

    pub fn query_by_target(&self, target: &str) -> Vec<&RegistryEntry> {
        self.entries
            .iter()
            .filter(|e| e.meta.target == target)
            .collect()
    }

    pub fn query_by_domain(&self, domain: &str) -> Vec<&RegistryEntry> {
        self.entries.iter().filter(|e| e.domain == domain).collect()
    }

    pub fn query_by_kind(&self, kind: MorphismKind) -> Vec<&RegistryEntry> {
        self.entries
            .iter()
            .filter(|e| e.meta.kind == kind)
            .collect()
    }

    pub fn rank_by_sbe(&self, source: &str, target: &str) -> Vec<&RegistryEntry> {
        let mut matches: Vec<&RegistryEntry> = self
            .entries
            .iter()
            .filter(|e| e.meta.source == source && e.meta.target == target)
            .collect();
        matches.sort_by(|a, b| {
            b.sbe_score
                .partial_cmp(&a.sbe_score)
                .unwrap_or(std::cmp::Ordering::Equal)
        });
        matches
    }

    pub fn best(&self, source: &str, target: &str) -> Option<&RegistryEntry> {
        self.rank_by_sbe(source, target).first().copied()
    }

    pub fn composable_pairs(&self) -> Vec<CompositionEdge> {
        let mut edges: Vec<CompositionEdge> = self
            .entries
            .iter()
            .enumerate()
            .flat_map(|(i, f)| {
                self.entries
                    .iter()
                    .enumerate()
                    .filter(move |(j, g)| i != *j && f.meta.target == g.meta.source)
                    .map(move |(j, g)| CompositionEdge {
                        f_idx: i,
                        g_idx: j,
                        source: f.meta.source.clone(),
                        target: g.meta.target.clone(),
                        estimated_quality: f.sbe_score * g.sbe_score,
                    })
            })
            .collect();
        edges.sort_by(|a, b| {
            b.estimated_quality
                .partial_cmp(&a.estimated_quality)
                .unwrap()
        });
        edges
    }

    pub fn type_universe(&self) -> HashSet<String> {
        self.entries
            .iter()
            .flat_map(|e| [e.meta.source.clone(), e.meta.target.clone()])
            .collect()
    }

    pub fn find_gaps(&self) -> Vec<GapReport> {
        let all_types = self.type_universe();

        let existing: HashSet<(String, String)> = self
            .entries
            .iter()
            .map(|e| (e.meta.source.clone(), e.meta.target.clone()))
            .collect();

        let mut gaps: Vec<GapReport> = all_types
            .iter()
            .flat_map(|s| all_types.iter().map(move |t| (s, t)))
            .filter(|(s, t)| s != t && !existing.contains(&((*s).clone(), (*t).clone())))
            .map(|(s, t)| {
                let via: Vec<String> = self
                    .type_universe()
                    .iter()
                    .filter(|mid| {
                        existing.contains(&(s.clone(), mid.to_string()))
                            && existing.contains(&(mid.to_string(), t.clone()))
                    })
                    .cloned()
                    .collect();

                let source_count = self.query_by_source(s).len() as f64;
                let target_count = self.query_by_target(t).len() as f64;
                let priority = (source_count * target_count).sqrt();

                GapReport {
                    source: s.clone(),
                    target: t.clone(),
                    composable_via: via,
                    priority,
                }
            })
            .collect();
        gaps.sort_by(|a, b| b.priority.partial_cmp(&a.priority).unwrap());
        gaps
    }

    pub fn domain_clusters(&self) -> HashMap<String, Vec<&RegistryEntry>> {
        self.entries.iter().fold(HashMap::new(), |mut clusters, e| {
            clusters.entry(e.domain.clone()).or_default().push(e);
            clusters
        })
    }

    pub fn import_similarity(&self) -> Vec<(usize, usize, f64)> {
        let mut pairs: Vec<(usize, usize, f64)> = self
            .entries
            .iter()
            .enumerate()
            .filter(|(_, a)| !a.imports.is_empty())
            .flat_map(|(i, a)| {
                let a_set: HashSet<&String> = a.imports.iter().collect();
                self.entries
                    .iter()
                    .enumerate()
                    .filter(move |(j, b)| *j > i && !b.imports.is_empty())
                    .filter_map(move |(j, b)| {
                        let b_set: HashSet<&String> = b.imports.iter().collect();
                        let intersection = a_set.intersection(&b_set).count() as f64;
                        let union = a_set.union(&b_set).count() as f64;
                        if union > 0.0 {
                            let jaccard = intersection / union;
                            if jaccard > 0.0 {
                                return Some((i, j, jaccard));
                            }
                        }
                        None
                    })
            })
            .collect();
        pairs.sort_by(|a, b| b.2.partial_cmp(&a.2).unwrap_or(std::cmp::Ordering::Equal));
        pairs
    }

    pub fn to_json(&self) -> anyhow::Result<String> {
        Ok(serde_json::to_string_pretty(self)?)
    }

    pub fn from_json(json: &str) -> anyhow::Result<Self> {
        Ok(serde_json::from_str(json)?)
    }

    pub fn report(&self) -> String {
        let mut lines = Vec::new();
        lines.push(format!("# Lambda Registry Report (v{})", self.version));
        lines.push(format!("## {} registered morphisms\n", self.entries.len()));

        let types = self.type_universe();
        lines.push(format!("### Type Universe ({} objects)", types.len()));
        types.iter().for_each(|t| {
            let as_source = self.query_by_source(t).len();
            let as_target = self.query_by_target(t).len();
            lines.push(format!(
                "  - `{}`: {} outgoing, {} incoming",
                t, as_source, as_target
            ));
        });
        lines.push(String::new());

        let clusters = self.domain_clusters();
        lines.push(format!("### Domains ({} clusters)", clusters.len()));
        clusters.iter().for_each(|(domain, entries)| {
            let avg_sbe: f64 =
                entries.iter().map(|e| e.sbe_score).sum::<f64>() / entries.len() as f64;
            lines.push(format!(
                "  - `{}`: {} morphisms, avg SBE={:.2}",
                domain,
                entries.len(),
                avg_sbe
            ));
        });
        lines.push(String::new());

        let comps = self.composable_pairs();
        lines.push(format!(
            "### Composition Opportunities ({} pairs)",
            comps.len()
        ));
        comps.iter().take(10).for_each(|edge| {
            let f = &self.entries[edge.f_idx];
            let g = &self.entries[edge.g_idx];
            lines.push(format!(
                "  - `{} . {}`: {} -> {} (est. Q={:.2})",
                g.meta.name, f.meta.name, edge.source, edge.target, edge.estimated_quality
            ));
        });
        lines.push(String::new());

        let gaps = self.find_gaps();
        let actionable_gaps: Vec<&GapReport> = gaps.iter().filter(|g| g.priority > 0.0).collect();
        lines.push(format!(
            "### Gaps ({} missing arrows, {} actionable)",
            gaps.len(),
            actionable_gaps.len()
        ));
        actionable_gaps.iter().take(10).for_each(|gap| {
            let via_str = if gap.composable_via.is_empty() {
                String::from("no composition path")
            } else {
                format!("composable via: {}", gap.composable_via.join(", "))
            };
            lines.push(format!(
                "  - `{} -> {}`: priority={:.1}, {}",
                gap.source, gap.target, gap.priority, via_str
            ));
        });

        lines.join("\n")
    }
}

impl Default for LambdaRegistry {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_entry(
        id: &str,
        source: &str,
        target: &str,
        domain: &str,
        sbe: f64,
        code_len: usize,
    ) -> RegistryEntry {
        RegistryEntry::new(
            MorphismMeta::new(id, id, source, target, MorphismKind::Compute, vec![]),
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
        reg.register(make_entry(
            "tumor_growth",
            "Task",
            "Code",
            "cancer",
            0.9,
            31178,
        ));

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
        assert_eq!(ranked[0].meta.id, "berry"); // highest SBE
        assert_eq!(ranked[1].meta.id, "tumor");
        assert_eq!(ranked[2].meta.id, "hydrogen");
    }

    #[test]
    fn test_composition_detection() {
        let mut reg = LambdaRegistry::new();
        reg.register(make_entry("monkey", "Task", "Code", "agent", 0.9, 1000));
        reg.register(make_entry(
            "jester",
            "Code",
            "CritiquedCode",
            "agent",
            0.85,
            500,
        ));
        reg.register(make_entry(
            "sentinel",
            "CritiquedCode",
            "HardenedCode",
            "agent",
            0.9,
            2000,
        ));
        reg.register(make_entry(
            "pedagogy",
            "Code",
            "Lesson",
            "education",
            0.88,
            3000,
        ));

        let pairs = reg.composable_pairs();
        assert!(pairs.len() >= 3);

        let best = &pairs[0];
        assert!(best.estimated_quality > 0.7);
    }

    #[test]
    fn test_gap_detection() {
        let mut reg = LambdaRegistry::new();
        reg.register(make_entry("monkey", "Task", "Code", "agent", 0.9, 1000));
        reg.register(make_entry(
            "sentinel",
            "CritiquedCode",
            "HardenedCode",
            "agent",
            0.9,
            2000,
        ));

        let gaps = reg.find_gaps();
        let code_to_critiqued = gaps
            .iter()
            .find(|g| g.source == "Code" && g.target == "CritiquedCode");
        assert!(code_to_critiqued.is_some());
    }

    #[test]
    fn test_domain_clusters() {
        let mut reg = LambdaRegistry::new();
        reg.register(make_entry("hydrogen", "Task", "Code", "qm", 0.9, 4560));
        reg.register(make_entry("berry", "Task", "Code", "qm", 0.85, 9134));
        reg.register(make_entry("tumor", "Task", "Code", "cancer", 0.9, 31178));
        reg.register(make_entry(
            "hvac",
            "Task",
            "Code",
            "construction",
            0.9,
            32865,
        ));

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
            make_entry("hydrogen", "Task", "Code", "qm", 0.9, 4560).with_imports(vec![
                "numpy".into(),
                "scipy.linalg".into(),
                "matplotlib".into(),
            ]),
        );
        reg.register(
            make_entry("berry", "Task", "Code", "qm", 0.85, 9134).with_imports(vec![
                "numpy".into(),
                "scipy.integrate".into(),
                "matplotlib".into(),
            ]),
        );
        reg.register(
            make_entry("tumor", "Task", "Code", "cancer", 0.9, 31178).with_imports(vec![
                "pandas".into(),
                "scipy.optimize".into(),
                "matplotlib".into(),
            ]),
        );

        let sims = reg.import_similarity();
        assert!(!sims.is_empty());
        let (i, j, jaccard) = &sims[0];
        assert!(*jaccard > 0.3);
        let names: HashSet<&str> = [
            reg.entries[*i].meta.id.as_str(),
            reg.entries[*j].meta.id.as_str(),
        ]
        .into_iter()
        .collect();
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
        reg.register(make_entry(
            "jester",
            "Code",
            "CritiquedCode",
            "agent",
            0.85,
            500,
        ));
        reg.register(make_entry(
            "sentinel",
            "CritiquedCode",
            "HardenedCode",
            "agent",
            0.9,
            2000,
        ));
        reg.register(make_entry(
            "pedagogy",
            "Code",
            "Lesson",
            "education",
            0.88,
            3000,
        ));
        reg.register(make_entry("hydrogen", "Task", "Code", "qm", 0.9, 4560));

        let report = reg.report();
        assert!(report.contains("Lambda Registry Report"));
        assert!(report.contains("5 registered morphisms"));
        assert!(report.contains("Composition Opportunities"));
        assert!(report.contains("Gaps"));
    }

    #[test]
    fn test_education_morphisms() {
        let mut reg = LambdaRegistry::new();
        reg.register(make_entry(
            "concept_explainer",
            "Concept",
            "Explanation",
            "education",
            0.92,
            5000,
        ));
        reg.register(make_entry(
            "quiz_generator",
            "Explanation",
            "Quiz",
            "education",
            0.88,
            3000,
        ));
        reg.register(make_entry(
            "assessor",
            "Quiz",
            "Assessment",
            "education",
            0.85,
            2000,
        ));
        reg.register(make_entry(
            "adaptive_path",
            "Assessment",
            "LearningPath",
            "education",
            0.80,
            4000,
        ));

        let pairs = reg.composable_pairs();
        assert_eq!(pairs.len(), 3); // 3 consecutive compositions

        let best = reg.best("Concept", "Explanation");
        assert!(best.is_some());
        assert_eq!(best.unwrap().meta.id, "concept_explainer");

        let types = reg.type_universe();
        assert_eq!(types.len(), 5);
        assert!(types.contains("Concept"));
        assert!(types.contains("LearningPath"));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__lambda_registry.rs
