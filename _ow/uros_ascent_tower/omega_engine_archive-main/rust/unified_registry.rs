// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__unified_registry.rs bytes=26224 sha256=d2dfb8b23786a18ed3bd1fb7fdd8f8f81fa4c8080fb6ab2b0087faf6044d458c
//! --- yaml
//! title: unified_registry
//! file_name: unified_registry.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l161/unified_registry.rs
//! lambda: L161
//! tower_address: ascent/lambdas/l161/unified_registry.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 2baa4526eba9234ea618146eb02ce5a7b55d12114f94ac36246d0d9eef534ae8
//! version: 2
//! ---
//!
//! # Unified Registry — Central agent/skill/family registry
//!
//! Merges `.agents/` and `.skills/` into a single categorical registry.
//! Provides the UROS pipeline stages (01, 02, 03, 09) with real logic.

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use crate::ascent::algebra::lambdas::l028::coboundary::{CoboundaryNorm, FinitePoset, Section};
use crate::ascent::lambdas::l161::agent_functor::AgentFunctor;
use crate::ascent::lambdas::l161::agent_parser::AgentWiring;
use crate::ascent::lambdas::l161::family_category::FamilyFunctor;
use crate::ascent::lambdas::l161::family_parser::FamilyParser;
use crate::ascent::lambdas::l161::meta_skill_nat_trans::MetaSkillNatTrans;
use crate::ascent::lambdas::l161::skill_representation::{
    RepSwitchMap, RepresentationScanner, SkillRepresentation,
};

// ---------------------------------------------------------------------------
// 1. UROS Pipeline Definition Types
// ---------------------------------------------------------------------------

/// UROS-01: Raw definition intake from markdown file.
#[derive(Debug, Clone)]
pub struct RawDefinition {
    /// Filesystem path to the source .md file
    pub path: PathBuf,
    /// Extracted frontmatter key-value pairs
    pub frontmatter: HashMap<String, String>,
    /// Body content (after frontmatter)
    pub body: String,
}

/// UROS-02: Domain-signed definition with tier/role extracted.
#[derive(Debug, Clone)]
pub struct DomainSignedDefinition {
    pub raw: RawDefinition,
    /// Sovereign tier (0-15)
    pub tier: u8,
    /// Role: Analyst, Cartographer, or Inspector
    pub role: SovereignRole,
    /// Status: Diamond, Solid, Coal, Goo
    pub status: DefinitionStatus,
}

/// UROS-03: Routed definition assigned to family functor(s).
#[derive(Debug, Clone)]
pub struct RoutedDefinition {
    pub signed: DomainSignedDefinition,
    /// Families this definition belongs to
    pub families: Vec<String>,
}

/// UROS-09: Verified definition with category law check.
#[derive(Debug, Clone)]
pub struct VerifiedDefinition {
    pub routed: RoutedDefinition,
    /// L1 coboundary norm ||δσ||₁ (0.0 = fully consistent)
    pub coboundary_norm: f64,
    /// Category law violations found
    pub violations: Vec<String>,
}

/// Sovereign SDLC role classification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SovereignRole {
    Analyst,
    Cartographer,
    Inspector,
}

impl SovereignRole {
    pub fn from_tier(tier: u8) -> Self {
        match tier {
            0..=4 => SovereignRole::Analyst,
            5..=9 => SovereignRole::Cartographer,
            10..=15 => SovereignRole::Inspector,
            _ => SovereignRole::Analyst,
        }
    }
}

/// Definition status classification.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DefinitionStatus {
    Diamond,
    Solid,
    Coal,
    Goo,
}

impl DefinitionStatus {
    pub fn from_str(s: &str) -> Self {
        match s.to_lowercase().as_str() {
            "diamond" => DefinitionStatus::Diamond,
            "solid" => DefinitionStatus::Solid,
            "coal" => DefinitionStatus::Coal,
            _ => DefinitionStatus::Goo,
        }
    }
}

/// Global Topological Metrics over the Object Category Space.
#[derive(Debug, Clone)]
pub struct ArchitectureInvariants {
    /// Betti number 0: Total number of disjoint operational zones
    pub betti_0: usize,
    /// Betti number 1: Total architectural cyclic dependency rank limit
    pub betti_1: usize,
    /// Sheaf Defect: The total L1 coboundary measure across the entire architecture Space
    pub sheaf_defect: f64,
}

// ---------------------------------------------------------------------------
// 2. UnifiedRegistry — Central registry
// ---------------------------------------------------------------------------

/// Central registry holding all agents, skills, families, meta-skills,
/// and representations.
pub struct UnifiedRegistry {
    /// Agent functors indexed by agent ID
    pub agents: HashMap<String, AgentFunctor>,
    /// Skill families indexed by family ID
    pub families: HashMap<String, FamilyFunctor>,
    /// Meta-skill natural transformations indexed by meta-skill ID
    pub meta_skills: HashMap<String, MetaSkillNatTrans>,
    /// Representation switch map
    pub representations: RepSwitchMap,
    /// Project root for resolving paths
    pub root: PathBuf,
}

impl UnifiedRegistry {
    pub fn new(root: &Path) -> Self {
        Self {
            agents: HashMap::new(),
            families: HashMap::new(),
            meta_skills: HashMap::new(),
            representations: RepSwitchMap::new(),
            root: root.to_path_buf(),
        }
    }

    /// Load everything from disk: agents, families, representations.
    pub fn load_from_disk(&mut self) -> Result<RegistryLoadReport, String> {
        let mut report = RegistryLoadReport::default();

        // 1. Load agents via AgentWiring
        let agents_dir = self.root.join("anomalon_kernel").join(".agents");
        if agents_dir.exists() {
            let wiring = AgentWiring::new(&agents_dir);
            match wiring.parse_all() {
                Ok(agent_functors) => {
                    report.agents_loaded = agent_functors.len();
                    for af in agent_functors {
                        self.agents.insert(af.id.clone(), af);
                    }
                }
                Err(e) => report.warnings.push(format!("Agent parsing: {}", e)),
            }
        }

        // 2. Load families via FamilyParser
        let registry_path = self
            .root
            .join(".claude")
            .join("skills")
            .join("_shared")
            .join("family_registry.md");
        if registry_path.exists() {
            let parser = FamilyParser::new(&registry_path);
            match parser.parse_all() {
                Ok(skill_families) => {
                    report.families_loaded = skill_families.len();
                    for sf in skill_families {
                        let id = sf.id.clone();
                        self.families.insert(id, FamilyFunctor::from_family(sf));
                    }
                }
                Err(e) => report.warnings.push(format!("Family parsing: {}", e)),
            }
        }

        // 3. Scan representations
        let scanner = RepresentationScanner::new(&self.root);
        self.representations = scanner.scan_all();
        report.representations_found = self.representations.total_representations();

        Ok(report)
    }

    // -----------------------------------------------------------------------
    // UROS Pipeline Stages
    // -----------------------------------------------------------------------

    /// UROS-01: Intake — Read a markdown file and extract frontmatter + body.
    pub fn uros_01_intake(&self, path: &Path) -> Result<RawDefinition, String> {
        let content = std::fs::read_to_string(path)
            .map_err(|e| format!("Failed to read {}: {}", path.display(), e))?;

        let (frontmatter, body) = self.extract_frontmatter(&content);

        Ok(RawDefinition {
            path: path.to_path_buf(),
            frontmatter,
            body,
        })
    }

    /// UROS-02: Domain Signature — Extract tier, role, status from frontmatter.
    pub fn uros_02_domain_sign(&self, raw: RawDefinition) -> DomainSignedDefinition {
        let tier = raw
            .frontmatter
            .get("tier")
            .or_else(|| raw.frontmatter.get("invariance_level"))
            .and_then(|v| {
                // Parse "Tier 3" or just "3"
                v.strip_prefix("Tier ")
                    .or(Some(v.as_str()))
                    .and_then(|n| n.trim().parse::<u8>().ok())
            })
            .unwrap_or(0);

        let role = SovereignRole::from_tier(tier);

        let status = raw
            .frontmatter
            .get("status")
            .map(|s| DefinitionStatus::from_str(s))
            .unwrap_or(DefinitionStatus::Goo);

        DomainSignedDefinition {
            raw,
            tier,
            role,
            status,
        }
    }

    /// UROS-03: Route — Assign definition to family functor(s).
    pub fn uros_03_route(&self, signed: DomainSignedDefinition) -> RoutedDefinition {
        let name = signed
            .raw
            .path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("")
            .to_string();

        let mut matched_families = Vec::new();

        for (family_id, functor) in &self.families {
            if functor.family.contains_active(&name) {
                matched_families.push(family_id.clone());
            }
        }

        RoutedDefinition {
            signed,
            families: matched_families,
        }
    }

    /// UROS-09: Verify — Check category law consistency via L1 coboundary norm.
    ///
    /// Builds a local FinitePoset from the routed definition's family memberships
    /// and computes `CoboundaryNorm::compute_l1_rigidity()` for the real L1 norm.
    pub fn uros_09_verify(&self, routed: RoutedDefinition) -> VerifiedDefinition {
        let mut violations = Vec::new();

        // Build a local poset: definition node + family nodes + edges
        let def_name = routed
            .signed
            .raw
            .path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("unknown")
            .to_string();

        let mut nodes = vec![def_name.clone()];
        let mut edges = Vec::new();
        let mut values = HashMap::new();

        // Section value for the definition: true geometric density
        let reps_count = self.get_representations(&def_name).len() as f64;
        let families_count = routed.families.len() as f64;
        let meta_skills_count = self
            .meta_skills
            .values()
            .filter(|m| m.source_family == def_name || m.target_family == def_name)
            .count() as f64;

        let def_value = (reps_count + families_count + meta_skills_count).max(1.0) * 1000.0;
        values.insert(def_name.clone(), def_value);

        // Check families and add edges
        for family_id in &routed.families {
            if !self.families.contains_key(family_id) {
                violations.push(format!("Family '{}' not found in registry", family_id));
            }
            if !nodes.contains(family_id) {
                nodes.push(family_id.clone());
            }
            edges.push((def_name.clone(), family_id.clone()));

            let fam_reps = self
                .families
                .get(family_id)
                .map(|f| f.family.active_members().len() as f64)
                .unwrap_or(1.0);
            values.insert(family_id.clone(), fam_reps * 500.0);

            // Layer 3: Representations
            for rep in self.get_representations(&def_name) {
                let rep_node = format!("{}_rep_{}", def_name, rep.kind_label().replace(" ", ""));
                if !nodes.contains(&rep_node) {
                    nodes.push(rep_node.clone());
                    values.insert(rep_node.clone(), 100.0);
                }
                edges.push((family_id.clone(), rep_node.clone()));
            }

            // Layer 3: Agents that bind to this family
            for (agent_id, agent) in &self.agents {
                if agent.domain == *family_id || agent.domain == "general" {
                    let agent_node = format!("agent_{}", agent_id);
                    if !nodes.contains(&agent_node) {
                        nodes.push(agent_node.clone());
                        values.insert(agent_node.clone(), 200.0);
                    }
                    edges.push((family_id.clone(), agent_node.clone()));
                }
            }
        }

        // Check that the definition's status is consistent with its role
        if let (SovereignRole::Inspector, DefinitionStatus::Goo) =
            (routed.signed.role, routed.signed.status)
        {
            violations.push("Inspector-tier definition has Goo status".to_string());
        }

        // Compute real L1 coboundary norm
        let poset = FinitePoset {
            nodes,
            covering_edges: edges,
        };
        let section = Section { values };
        let coboundary_norm = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

        VerifiedDefinition {
            routed,
            coboundary_norm,
            violations,
        }
    }

    /// Run the full UROS pipeline (01 -> 02 -> 03 -> 09) on a single file.
    pub fn uros_pipeline(&self, path: &Path) -> Result<VerifiedDefinition, String> {
        let raw = self.uros_01_intake(path)?;
        let signed = self.uros_02_domain_sign(raw);
        let routed = self.uros_03_route(signed);
        let verified = self.uros_09_verify(routed);
        Ok(verified)
    }

    // -----------------------------------------------------------------------
    // Query Methods
    // -----------------------------------------------------------------------

    /// Compute formal topological invariants over the global unified registry space.
    pub fn compute_architecture_invariants(&self) -> ArchitectureInvariants {
        let mut nodes = std::collections::HashSet::new();
        let mut edges = Vec::new();
        let mut values = HashMap::new();

        for (family_id, functor) in &self.families {
            nodes.insert(family_id.clone());
            let fam_reps = functor.family.active_members().len() as f64;
            values.insert(family_id.clone(), fam_reps * 500.0);

            for member in functor.family.active_members() {
                let def_name = member.skill_id.clone();
                nodes.insert(def_name.clone());
                edges.push((def_name.clone(), family_id.clone()));

                let reps_count = self.get_representations(&def_name).len() as f64;
                let families_count = self.get_families_for_skill(&def_name).len() as f64;
                let meta_skills_count = self
                    .meta_skills
                    .values()
                    .filter(|m| m.source_family == def_name || m.target_family == def_name)
                    .count() as f64;

                let def_value = (reps_count + families_count + meta_skills_count).max(1.0) * 1000.0;
                values.insert(def_name.clone(), def_value);

                for rep in self.get_representations(&def_name) {
                    let rep_node =
                        format!("{}_rep_{}", def_name, rep.kind_label().replace(" ", ""));
                    nodes.insert(rep_node.clone());
                    edges.push((family_id.clone(), rep_node.clone()));
                    values.insert(rep_node.clone(), 100.0);
                }
            }

            for (agent_id, agent) in &self.agents {
                if agent.domain == *family_id || agent.domain == "general" {
                    let agent_node = format!("agent_{}", agent_id);
                    nodes.insert(agent_node.clone());
                    edges.push((family_id.clone(), agent_node.clone()));
                    values.insert(agent_node.clone(), 200.0);
                }
            }
        }

        let v_count = nodes.len();
        let e_count = edges.len();

        let mut adj: HashMap<String, Vec<String>> = HashMap::new();
        for (u, v) in &edges {
            adj.entry(u.clone()).or_default().push(v.clone());
            adj.entry(v.clone()).or_default().push(u.clone());
        }

        let mut visited = std::collections::HashSet::new();
        let mut betti_0 = 0;

        for node in &nodes {
            if !visited.contains(node) {
                betti_0 += 1;
                let mut stack = vec![node.clone()];
                while let Some(curr) = stack.pop() {
                    if visited.insert(curr.clone()) {
                        if let Some(neighbors) = adj.get(&curr) {
                            for nx in neighbors {
                                if !visited.contains(nx) {
                                    stack.push(nx.clone());
                                }
                            }
                        }
                    }
                }
            }
        }

        let betti_1 = (e_count as isize - v_count as isize + betti_0 as isize).max(0) as usize;

        let poset = FinitePoset {
            nodes: nodes.into_iter().collect(),
            covering_edges: edges,
        };
        let section = Section { values };
        let sheaf_defect = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

        ArchitectureInvariants {
            betti_0,
            betti_1,
            sheaf_defect,
        }
    }

    /// Get all families a skill belongs to.
    pub fn get_families_for_skill(&self, skill_id: &str) -> Vec<&str> {
        self.families
            .iter()
            .filter(|(_, f)| f.family.contains_active(skill_id))
            .map(|(id, _)| id.as_str())
            .collect()
    }

    /// Get all propagation targets for a skill across all its families.
    pub fn get_propagation_targets(&self, skill_id: &str) -> Vec<String> {
        let mut targets = std::collections::HashSet::new();

        for functor in self.families.values() {
            for t in functor.get_propagation_targets(skill_id) {
                targets.insert(t);
            }
        }

        let mut result: Vec<String> = targets.into_iter().collect();
        result.sort();
        result
    }

    /// Get all representations for a skill.
    pub fn get_representations(&self, skill_id: &str) -> Vec<&SkillRepresentation> {
        self.representations.get_all(skill_id)
    }

    /// Validate the entire registry for consistency.
    pub fn validate(&self) -> Vec<String> {
        let mut issues = Vec::new();

        // Check that all family members have at least one representation
        for (family_id, functor) in &self.families {
            for member in functor.family.active_members() {
                if self.representations.get_all(&member.skill_id).is_empty()
                    && !self.agents.contains_key(&member.skill_id)
                {
                    issues.push(format!(
                        "Family '{}' member '{}' has no representations on disk",
                        family_id, member.skill_id
                    ));
                }
            }
        }

        issues
    }

    // -----------------------------------------------------------------------
    // Internal Helpers
    // -----------------------------------------------------------------------

    /// Extract YAML-ish frontmatter from markdown content.
    /// Handles both `---` delimited YAML and `//! --- yaml` comment YAML.
    fn extract_frontmatter(&self, content: &str) -> (HashMap<String, String>, String) {
        let mut frontmatter = HashMap::new();
        let mut body = String::new();
        let mut in_frontmatter = false;
        let mut frontmatter_done = false;

        for line in content.lines() {
            let trimmed = line.trim();

            if !frontmatter_done {
                // Rust-style YAML in doc comments: //! key: value
                if let Some(comment) = trimmed.strip_prefix("//!") {
                    let comment = comment.trim();
                    if comment == "--- yaml" || comment == "---" {
                        if in_frontmatter {
                            frontmatter_done = true;
                        } else {
                            in_frontmatter = true;
                        }
                        continue;
                    }
                    if in_frontmatter {
                        if let Some((key, value)) = comment.split_once(':') {
                            let key = key.trim().to_string();
                            let value = value.trim().to_string();
                            if !key.is_empty() && key != "---" {
                                frontmatter.insert(key, value);
                            }
                        }
                    }
                    continue;
                }

                // Standard YAML frontmatter between ---
                if trimmed == "---" {
                    if in_frontmatter {
                        frontmatter_done = true;
                    } else {
                        in_frontmatter = true;
                    }
                    continue;
                }

                if in_frontmatter {
                    // Parse key: value pairs
                    if let Some((key, value)) = trimmed.split_once(':') {
                        let key = key.trim().to_string();
                        let value = value.trim().to_string();
                        if !key.is_empty() {
                            frontmatter.insert(key, value);
                        }
                    }
                    continue;
                }
            }

            body.push_str(line);
            body.push('\n');
        }

        (frontmatter, body)
    }
}

/// Report from loading the registry from disk.
#[derive(Debug, Default)]
pub struct RegistryLoadReport {
    pub agents_loaded: usize,
    pub families_loaded: usize,
    pub representations_found: usize,
    pub warnings: Vec<String>,
}

impl std::fmt::Display for RegistryLoadReport {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "Agents: {}, Families: {}, Representations: {}",
            self.agents_loaded, self.families_loaded, self.representations_found
        )?;
        if !self.warnings.is_empty() {
            write!(f, " ({} warnings)", self.warnings.len())?;
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sovereign_role_from_tier() {
        assert_eq!(SovereignRole::from_tier(0), SovereignRole::Analyst);
        assert_eq!(SovereignRole::from_tier(4), SovereignRole::Analyst);
        assert_eq!(SovereignRole::from_tier(5), SovereignRole::Cartographer);
        assert_eq!(SovereignRole::from_tier(9), SovereignRole::Cartographer);
        assert_eq!(SovereignRole::from_tier(10), SovereignRole::Inspector);
        assert_eq!(SovereignRole::from_tier(15), SovereignRole::Inspector);
    }

    #[test]
    fn test_definition_status_from_str() {
        assert_eq!(
            DefinitionStatus::from_str("Diamond"),
            DefinitionStatus::Diamond
        );
        assert_eq!(DefinitionStatus::from_str("solid"), DefinitionStatus::Solid);
        assert_eq!(DefinitionStatus::from_str("Coal"), DefinitionStatus::Coal);
        assert_eq!(
            DefinitionStatus::from_str("anything"),
            DefinitionStatus::Goo
        );
    }

    #[test]
    fn test_extract_frontmatter_yaml() {
        let registry = UnifiedRegistry::new(Path::new("/test"));
        let content = "---\ntitle: test\ntier: 3\nstatus: Diamond\n---\nBody here\n";
        let (fm, body) = registry.extract_frontmatter(content);

        assert_eq!(fm.get("title").unwrap(), "test");
        assert_eq!(fm.get("tier").unwrap(), "3");
        assert_eq!(fm.get("status").unwrap(), "Diamond");
        assert!(body.contains("Body here"));
    }

    #[test]
    fn test_extract_frontmatter_rust_doc_comments() {
        let registry = UnifiedRegistry::new(Path::new("/test"));
        let content =
            "//! --- yaml\n//! title: agent_functor\n//! status: Diamond\n//! ---\n//! Body\n";
        let (fm, _body) = registry.extract_frontmatter(content);

        assert_eq!(fm.get("title").unwrap(), "agent_functor");
        assert_eq!(fm.get("status").unwrap(), "Diamond");
    }

    #[test]
    fn test_uros_02_domain_sign() {
        let registry = UnifiedRegistry::new(Path::new("/test"));
        let raw = RawDefinition {
            path: PathBuf::from("test.md"),
            frontmatter: [
                ("tier".to_string(), "7".to_string()),
                ("status".to_string(), "Diamond".to_string()),
            ]
            .into_iter()
            .collect(),
            body: String::new(),
        };

        let signed = registry.uros_02_domain_sign(raw);
        assert_eq!(signed.tier, 7);
        assert_eq!(signed.role, SovereignRole::Cartographer);
        assert_eq!(signed.status, DefinitionStatus::Diamond);
    }

    #[test]
    fn test_registry_load_report_display() {
        let report = RegistryLoadReport {
            agents_loaded: 97,
            families_loaded: 18,
            representations_found: 250,
            warnings: vec!["test warning".to_string()],
        };
        let s = format!("{}", report);
        assert!(s.contains("97"));
        assert!(s.contains("18"));
        assert!(s.contains("1 warnings"));
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__unified_registry.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__unified_registry.rs bytes=21056 sha256=6a644fd84df649f8692ca6ac78a9f55183f659c1816eeedda3179a310028da95

use std::collections::HashMap;
use std::path::{Path, PathBuf};

use crate::ascent::algebra::lambdas::l028::coboundary::{CoboundaryNorm, FinitePoset, Section};
use crate::ascent::lambdas::l161::agent_functor::AgentFunctor;
use crate::ascent::lambdas::l161::agent_parser::AgentWiring;
use crate::ascent::lambdas::l161::family_category::FamilyFunctor;
use crate::ascent::lambdas::l161::family_parser::FamilyParser;
use crate::ascent::lambdas::l161::meta_skill_nat_trans::MetaSkillNatTrans;
use crate::ascent::lambdas::l161::skill_representation::{
    RepSwitchMap, RepresentationScanner, SkillRepresentation,
};

#[derive(Debug, Clone)]
pub struct RawDefinition {
    pub path: PathBuf,
    pub frontmatter: HashMap<String, String>,
    pub body: String,
}

#[derive(Debug, Clone)]
pub struct DomainSignedDefinition {
    pub raw: RawDefinition,
    pub tier: u8,
    pub role: SovereignRole,
    pub status: DefinitionStatus,
}

#[derive(Debug, Clone)]
pub struct RoutedDefinition {
    pub signed: DomainSignedDefinition,
    pub families: Vec<String>,
}

#[derive(Debug, Clone)]
pub struct VerifiedDefinition {
    pub routed: RoutedDefinition,
    pub coboundary_norm: f64,
    pub violations: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SovereignRole {
    Analyst,
    Cartographer,
    Inspector,
}

impl SovereignRole {
    pub fn from_tier(tier: u8) -> Self {
        match tier {
            0..=4 => SovereignRole::Analyst,
            5..=9 => SovereignRole::Cartographer,
            10..=15 => SovereignRole::Inspector,
            _ => SovereignRole::Analyst,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DefinitionStatus {
    Diamond,
    Solid,
    Coal,
    Goo,
}

impl DefinitionStatus {
    pub fn from_str(s: &str) -> Self {
        match s.to_lowercase().as_str() {
            "diamond" => DefinitionStatus::Diamond,
            "solid" => DefinitionStatus::Solid,
            "coal" => DefinitionStatus::Coal,
            _ => DefinitionStatus::Goo,
        }
    }
}

#[derive(Debug, Clone)]
pub struct ArchitectureInvariants {
    pub betti_0: usize,
    pub betti_1: usize,
    pub sheaf_defect: f64,
}

pub struct UnifiedRegistry {
    pub agents: HashMap<String, AgentFunctor>,
    pub families: HashMap<String, FamilyFunctor>,
    pub meta_skills: HashMap<String, MetaSkillNatTrans>,
    pub representations: RepSwitchMap,
    pub root: PathBuf,
}

impl UnifiedRegistry {
    pub fn new(root: &Path) -> Self {
        Self {
            agents: HashMap::new(),
            families: HashMap::new(),
            meta_skills: HashMap::new(),
            representations: RepSwitchMap::new(),
            root: root.to_path_buf(),
        }
    }

    pub fn load_from_disk(&mut self) -> Result<RegistryLoadReport, String> {
        let mut report = RegistryLoadReport::default();

        let agents_dir = self.root.join("anomalon_kernel").join(".agents");
        if agents_dir.exists() {
            let wiring = AgentWiring::new(&agents_dir);
            match wiring.parse_all() {
                Ok(agent_functors) => {
                    report.agents_loaded = agent_functors.len();
                    for af in agent_functors {
                        self.agents.insert(af.id.clone(), af);
                    }
                }
                Err(e) => report.warnings.push(format!("Agent parsing: {}", e)),
            }
        }

        let registry_path = self
            .root
            .join(".claude")
            .join("skills")
            .join("_shared")
            .join("family_registry.md");
        if registry_path.exists() {
            let parser = FamilyParser::new(&registry_path);
            match parser.parse_all() {
                Ok(skill_families) => {
                    report.families_loaded = skill_families.len();
                    for sf in skill_families {
                        let id = sf.id.clone();
                        self.families.insert(id, FamilyFunctor::from_family(sf));
                    }
                }
                Err(e) => report.warnings.push(format!("Family parsing: {}", e)),
            }
        }

        let scanner = RepresentationScanner::new(&self.root);
        self.representations = scanner.scan_all();
        report.representations_found = self.representations.total_representations();

        Ok(report)
    }

    pub fn uros_01_intake(&self, path: &Path) -> Result<RawDefinition, String> {
        let content = std::fs::read_to_string(path)
            .map_err(|e| format!("Failed to read {}: {}", path.display(), e))?;

        let (frontmatter, body) = self.extract_frontmatter(&content);

        Ok(RawDefinition {
            path: path.to_path_buf(),
            frontmatter,
            body,
        })
    }

    pub fn uros_02_domain_sign(&self, raw: RawDefinition) -> DomainSignedDefinition {
        let tier = raw
            .frontmatter
            .get("tier")
            .or_else(|| raw.frontmatter.get("invariance_level"))
            .and_then(|v| {
                v.strip_prefix("Tier ")
                    .or(Some(v.as_str()))
                    .and_then(|n| n.trim().parse::<u8>().ok())
            })
            .unwrap_or(0);

        let role = SovereignRole::from_tier(tier);

        let status = raw
            .frontmatter
            .get("status")
            .map(|s| DefinitionStatus::from_str(s))
            .unwrap_or(DefinitionStatus::Goo);

        DomainSignedDefinition {
            raw,
            tier,
            role,
            status,
        }
    }

    pub fn uros_03_route(&self, signed: DomainSignedDefinition) -> RoutedDefinition {
        let name = signed
            .raw
            .path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("")
            .to_string();

        let mut matched_families = Vec::new();

        for (family_id, functor) in &self.families {
            if functor.family.contains_active(&name) {
                matched_families.push(family_id.clone());
            }
        }

        RoutedDefinition {
            signed,
            families: matched_families,
        }
    }

    pub fn uros_09_verify(&self, routed: RoutedDefinition) -> VerifiedDefinition {
        let mut violations = Vec::new();

        let def_name = routed
            .signed
            .raw
            .path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("unknown")
            .to_string();

        let mut nodes = vec![def_name.clone()];
        let mut edges = Vec::new();
        let mut values = HashMap::new();

        let reps_count = self.get_representations(&def_name).len() as f64;
        let families_count = routed.families.len() as f64;
        let meta_skills_count = self
            .meta_skills
            .values()
            .filter(|m| m.source_family == def_name || m.target_family == def_name)
            .count() as f64;

        let def_value = (reps_count + families_count + meta_skills_count).max(1.0) * 1000.0;
        values.insert(def_name.clone(), def_value);

        for family_id in &routed.families {
            if !self.families.contains_key(family_id) {
                violations.push(format!("Family '{}' not found in registry", family_id));
            }
            if !nodes.contains(family_id) {
                nodes.push(family_id.clone());
            }
            edges.push((def_name.clone(), family_id.clone()));

            let fam_reps = self
                .families
                .get(family_id)
                .map(|f| f.family.active_members().len() as f64)
                .unwrap_or(1.0);
            values.insert(family_id.clone(), fam_reps * 500.0);

            for rep in self.get_representations(&def_name) {
                let rep_node = format!("{}_rep_{}", def_name, rep.kind_label().replace(" ", ""));
                if !nodes.contains(&rep_node) {
                    nodes.push(rep_node.clone());
                    values.insert(rep_node.clone(), 100.0);
                }
                edges.push((family_id.clone(), rep_node.clone()));
            }

            for (agent_id, agent) in &self.agents {
                if agent.domain == *family_id || agent.domain == "general" {
                    let agent_node = format!("agent_{}", agent_id);
                    if !nodes.contains(&agent_node) {
                        nodes.push(agent_node.clone());
                        values.insert(agent_node.clone(), 200.0);
                    }
                    edges.push((family_id.clone(), agent_node.clone()));
                }
            }
        }

        if let (SovereignRole::Inspector, DefinitionStatus::Goo) =
            (routed.signed.role, routed.signed.status)
        {
            violations.push("Inspector-tier definition has Goo status".to_string());
        }

        let poset = FinitePoset {
            nodes,
            covering_edges: edges,
        };
        let section = Section { values };
        let coboundary_norm = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

        VerifiedDefinition {
            routed,
            coboundary_norm,
            violations,
        }
    }

    pub fn uros_pipeline(&self, path: &Path) -> Result<VerifiedDefinition, String> {
        let raw = self.uros_01_intake(path)?;
        let signed = self.uros_02_domain_sign(raw);
        let routed = self.uros_03_route(signed);
        let verified = self.uros_09_verify(routed);
        Ok(verified)
    }

    pub fn compute_architecture_invariants(&self) -> ArchitectureInvariants {
        let mut nodes = std::collections::HashSet::new();
        let mut edges = Vec::new();
        let mut values = HashMap::new();

        for (family_id, functor) in &self.families {
            nodes.insert(family_id.clone());
            let fam_reps = functor.family.active_members().len() as f64;
            values.insert(family_id.clone(), fam_reps * 500.0);

            for member in functor.family.active_members() {
                let def_name = member.skill_id.clone();
                nodes.insert(def_name.clone());
                edges.push((def_name.clone(), family_id.clone()));

                let reps_count = self.get_representations(&def_name).len() as f64;
                let families_count = self.get_families_for_skill(&def_name).len() as f64;
                let meta_skills_count = self
                    .meta_skills
                    .values()
                    .filter(|m| m.source_family == def_name || m.target_family == def_name)
                    .count() as f64;

                let def_value = (reps_count + families_count + meta_skills_count).max(1.0) * 1000.0;
                values.insert(def_name.clone(), def_value);

                for rep in self.get_representations(&def_name) {
                    let rep_node =
                        format!("{}_rep_{}", def_name, rep.kind_label().replace(" ", ""));
                    nodes.insert(rep_node.clone());
                    edges.push((family_id.clone(), rep_node.clone()));
                    values.insert(rep_node.clone(), 100.0);
                }
            }

            for (agent_id, agent) in &self.agents {
                if agent.domain == *family_id || agent.domain == "general" {
                    let agent_node = format!("agent_{}", agent_id);
                    nodes.insert(agent_node.clone());
                    edges.push((family_id.clone(), agent_node.clone()));
                    values.insert(agent_node.clone(), 200.0);
                }
            }
        }

        let v_count = nodes.len();
        let e_count = edges.len();

        let mut adj: HashMap<String, Vec<String>> = HashMap::new();
        for (u, v) in &edges {
            adj.entry(u.clone()).or_default().push(v.clone());
            adj.entry(v.clone()).or_default().push(u.clone());
        }

        let mut visited = std::collections::HashSet::new();
        let mut betti_0 = 0;

        for node in &nodes {
            if !visited.contains(node) {
                betti_0 += 1;
                let mut stack = vec![node.clone()];
                while let Some(curr) = stack.pop() {
                    if visited.insert(curr.clone()) {
                        if let Some(neighbors) = adj.get(&curr) {
                            for nx in neighbors {
                                if !visited.contains(nx) {
                                    stack.push(nx.clone());
                                }
                            }
                        }
                    }
                }
            }
        }

        let betti_1 = (e_count as isize - v_count as isize + betti_0 as isize).max(0) as usize;

        let poset = FinitePoset {
            nodes: nodes.into_iter().collect(),
            covering_edges: edges,
        };
        let section = Section { values };
        let sheaf_defect = CoboundaryNorm::compute_l1_rigidity(&poset, &section);

        ArchitectureInvariants {
            betti_0,
            betti_1,
            sheaf_defect,
        }
    }

    pub fn get_families_for_skill(&self, skill_id: &str) -> Vec<&str> {
        self.families
            .iter()
            .filter(|(_, f)| f.family.contains_active(skill_id))
            .map(|(id, _)| id.as_str())
            .collect()
    }

    pub fn get_propagation_targets(&self, skill_id: &str) -> Vec<String> {
        let mut targets = std::collections::HashSet::new();

        for functor in self.families.values() {
            for t in functor.get_propagation_targets(skill_id) {
                targets.insert(t);
            }
        }

        let mut result: Vec<String> = targets.into_iter().collect();
        result.sort();
        result
    }

    pub fn get_representations(&self, skill_id: &str) -> Vec<&SkillRepresentation> {
        self.representations.get_all(skill_id)
    }

    pub fn validate(&self) -> Vec<String> {
        let mut issues = Vec::new();

        for (family_id, functor) in &self.families {
            for member in functor.family.active_members() {
                if self.representations.get_all(&member.skill_id).is_empty()
                    && !self.agents.contains_key(&member.skill_id)
                {
                    issues.push(format!(
                        "Family '{}' member '{}' has no representations on disk",
                        family_id, member.skill_id
                    ));
                }
            }
        }

        issues
    }

    fn extract_frontmatter(&self, content: &str) -> (HashMap<String, String>, String) {
        let mut frontmatter = HashMap::new();
        let mut body = String::new();
        let mut in_frontmatter = false;
        let mut frontmatter_done = false;

        for line in content.lines() {
            let trimmed = line.trim();

            if !frontmatter_done {
                if let Some(comment) = trimmed.strip_prefix("//!") {
                    let comment = comment.trim();
                    if comment == "--- yaml" || comment == "---" {
                        if in_frontmatter {
                            frontmatter_done = true;
                        } else {
                            in_frontmatter = true;
                        }
                        continue;
                    }
                    if in_frontmatter {
                        if let Some((key, value)) = comment.split_once(':') {
                            let key = key.trim().to_string();
                            let value = value.trim().to_string();
                            if !key.is_empty() && key != "---" {
                                frontmatter.insert(key, value);
                            }
                        }
                    }
                    continue;
                }

                if trimmed == "---" {
                    if in_frontmatter {
                        frontmatter_done = true;
                    } else {
                        in_frontmatter = true;
                    }
                    continue;
                }

                if in_frontmatter {
                    if let Some((key, value)) = trimmed.split_once(':') {
                        let key = key.trim().to_string();
                        let value = value.trim().to_string();
                        if !key.is_empty() {
                            frontmatter.insert(key, value);
                        }
                    }
                    continue;
                }
            }

            body.push_str(line);
            body.push('\n');
        }

        (frontmatter, body)
    }
}

#[derive(Debug, Default)]
pub struct RegistryLoadReport {
    pub agents_loaded: usize,
    pub families_loaded: usize,
    pub representations_found: usize,
    pub warnings: Vec<String>,
}

impl std::fmt::Display for RegistryLoadReport {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "Agents: {}, Families: {}, Representations: {}",
            self.agents_loaded, self.families_loaded, self.representations_found
        )?;
        if !self.warnings.is_empty() {
            write!(f, " ({} warnings)", self.warnings.len())?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_sovereign_role_from_tier() {
        assert_eq!(SovereignRole::from_tier(0), SovereignRole::Analyst);
        assert_eq!(SovereignRole::from_tier(4), SovereignRole::Analyst);
        assert_eq!(SovereignRole::from_tier(5), SovereignRole::Cartographer);
        assert_eq!(SovereignRole::from_tier(9), SovereignRole::Cartographer);
        assert_eq!(SovereignRole::from_tier(10), SovereignRole::Inspector);
        assert_eq!(SovereignRole::from_tier(15), SovereignRole::Inspector);
    }

    #[test]
    fn test_definition_status_from_str() {
        assert_eq!(
            DefinitionStatus::from_str("Diamond"),
            DefinitionStatus::Diamond
        );
        assert_eq!(DefinitionStatus::from_str("solid"), DefinitionStatus::Solid);
        assert_eq!(DefinitionStatus::from_str("Coal"), DefinitionStatus::Coal);
        assert_eq!(
            DefinitionStatus::from_str("anything"),
            DefinitionStatus::Goo
        );
    }

    #[test]
    fn test_extract_frontmatter_yaml() {
        let registry = UnifiedRegistry::new(Path::new("/test"));
        let content = "---\ntitle: test\ntier: 3\nstatus: Diamond\n---\nBody here\n";
        let (fm, body) = registry.extract_frontmatter(content);

        assert_eq!(fm.get("title").unwrap(), "test");
        assert_eq!(fm.get("tier").unwrap(), "3");
        assert_eq!(fm.get("status").unwrap(), "Diamond");
        assert!(body.contains("Body here"));
    }

    #[test]
    fn test_extract_frontmatter_rust_doc_comments() {
        let registry = UnifiedRegistry::new(Path::new("/test"));
        let content =
            "//! --- yaml\n//! title: agent_functor\n//! status: Diamond\n//! ---\n//! Body\n";
        let (fm, _body) = registry.extract_frontmatter(content);

        assert_eq!(fm.get("title").unwrap(), "agent_functor");
        assert_eq!(fm.get("status").unwrap(), "Diamond");
    }

    #[test]
    fn test_uros_02_domain_sign() {
        let registry = UnifiedRegistry::new(Path::new("/test"));
        let raw = RawDefinition {
            path: PathBuf::from("test.md"),
            frontmatter: [
                ("tier".to_string(), "7".to_string()),
                ("status".to_string(), "Diamond".to_string()),
            ]
            .into_iter()
            .collect(),
            body: String::new(),
        };

        let signed = registry.uros_02_domain_sign(raw);
        assert_eq!(signed.tier, 7);
        assert_eq!(signed.role, SovereignRole::Cartographer);
        assert_eq!(signed.status, DefinitionStatus::Diamond);
    }

    #[test]
    fn test_registry_load_report_display() {
        let report = RegistryLoadReport {
            agents_loaded: 97,
            families_loaded: 18,
            representations_found: 250,
            warnings: vec!["test warning".to_string()],
        };
        let s = format!("{}", report);
        assert!(s.contains("97"));
        assert!(s.contains("18"));
        assert!(s.contains("1 warnings"));
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__unified_registry.rs
