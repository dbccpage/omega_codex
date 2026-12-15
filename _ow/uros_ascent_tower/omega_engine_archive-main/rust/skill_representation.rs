// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__skill_representation.rs bytes=12296 sha256=f15463af21997d3e90194d5bd44535cba80d3df8f63613c5998e655dcbac0e2b
//! --- yaml
//! title: skill_representation
//! file_name: skill_representation.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l161/skill_representation.rs
//! lambda: L161
//! tower_address: ascent/lambdas/l161/skill_representation.rs
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: 31177705e035f9290bc21611eb91cfbfbdcfcf43fa20fe20b3366d7df040548b
//! version: 2
//! ---
//!
//! # Skill Representation — REPSWITCH Types
//!
//! The same agent/skill can exist in multiple representations:
//! - `anomalon_kernel/.agents/blackrod.md` (AgentPrompt)
//! - `anomalon_kernel/.skills/blackrod/SKILL.md` (McpSkill)
//! - `.claude/agents/blackrod.md` (ClaudeCode secondary)
//!
//! REPSWITCH functor maps between them, ensuring consistency.

use std::collections::HashMap;
use std::path::{Path, PathBuf};

// ---------------------------------------------------------------------------
// 1. Skill Representation — enum of on-disk forms
// ---------------------------------------------------------------------------

/// The representation of a skill on disk.
/// A single logical skill can exist in multiple representations simultaneously.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SkillRepresentation {
    /// MCP skill in `anomalon_kernel/.skills/{name}/SKILL.md`
    McpSkill(PathBuf),
    /// Claude Code slash command in `.claude/skills/{name}/skill.md`
    ClaudeCodeSlash(PathBuf),
    /// Agent prompt in `anomalon_kernel/.agents/{name}.md`
    AgentPrompt(PathBuf),
    /// Claude Code agent in `.claude/agents/{name}.md`
    ClaudeCodeAgent(PathBuf),
}

impl SkillRepresentation {
    /// Get the filesystem path for this representation.
    pub fn path(&self) -> &PathBuf {
        match self {
            SkillRepresentation::McpSkill(p)
            | SkillRepresentation::ClaudeCodeSlash(p)
            | SkillRepresentation::AgentPrompt(p)
            | SkillRepresentation::ClaudeCodeAgent(p) => p,
        }
    }

    /// Get a human-readable label for this representation type.
    pub fn kind_label(&self) -> &'static str {
        match self {
            SkillRepresentation::McpSkill(_) => "MCP Skill",
            SkillRepresentation::ClaudeCodeSlash(_) => "Claude Code Slash",
            SkillRepresentation::AgentPrompt(_) => "Agent Prompt",
            SkillRepresentation::ClaudeCodeAgent(_) => "Claude Code Agent",
        }
    }

    /// Is this the canonical (primary) representation?
    /// Agent prompts in `anomalon_kernel/.agents/` are canonical.
    /// MCP skills in `anomalon_kernel/.skills/` are canonical.
    /// `.claude/` variants are secondary.
    pub fn is_canonical(&self) -> bool {
        matches!(
            self,
            SkillRepresentation::AgentPrompt(_) | SkillRepresentation::McpSkill(_)
        )
    }
}

// ---------------------------------------------------------------------------
// 2. RepSwitchMap — Maps between representations
// ---------------------------------------------------------------------------

/// Key for the representation switch map: (skill_id, source_repr_kind).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RepSwitchKey {
    pub skill_id: String,
    pub source_kind: RepKind,
}

/// Simplified representation kind (without path data) for map keys.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RepKind {
    McpSkill,
    ClaudeCodeSlash,
    AgentPrompt,
    ClaudeCodeAgent,
}

impl RepKind {
    pub fn from_repr(repr: &SkillRepresentation) -> Self {
        match repr {
            SkillRepresentation::McpSkill(_) => RepKind::McpSkill,
            SkillRepresentation::ClaudeCodeSlash(_) => RepKind::ClaudeCodeSlash,
            SkillRepresentation::AgentPrompt(_) => RepKind::AgentPrompt,
            SkillRepresentation::ClaudeCodeAgent(_) => RepKind::ClaudeCodeAgent,
        }
    }
}

/// Maps a skill's representation in one form to its representation in another.
///
/// ```text
/// REPSWITCH: (skill_id, McpSkill) -> AgentPrompt
///            (skill_id, AgentPrompt) -> ClaudeCodeAgent
/// ```
pub struct RepSwitchMap {
    /// All known representations per skill
    pub representations: HashMap<String, Vec<SkillRepresentation>>,
}

impl RepSwitchMap {
    pub fn new() -> Self {
        Self {
            representations: HashMap::new(),
        }
    }

    /// Register a representation for a skill.
    pub fn register(&mut self, skill_id: &str, repr: SkillRepresentation) {
        self.representations
            .entry(skill_id.to_string())
            .or_default()
            .push(repr);
    }

    /// Get all representations for a skill.
    pub fn get_all(&self, skill_id: &str) -> Vec<&SkillRepresentation> {
        self.representations
            .get(skill_id)
            .map(|v| v.iter().collect())
            .unwrap_or_default()
    }

    /// Get a specific representation kind for a skill.
    pub fn get_by_kind(&self, skill_id: &str, kind: RepKind) -> Option<&SkillRepresentation> {
        self.representations
            .get(skill_id)?
            .iter()
            .find(|r| RepKind::from_repr(r) == kind)
    }

    /// Switch: given a skill_id and target kind, find the target representation.
    pub fn switch(&self, skill_id: &str, target_kind: RepKind) -> Option<&SkillRepresentation> {
        self.get_by_kind(skill_id, target_kind)
    }

    /// Get all canonical representations for a skill.
    pub fn get_canonical(&self, skill_id: &str) -> Vec<&SkillRepresentation> {
        self.get_all(skill_id)
            .into_iter()
            .filter(|r| r.is_canonical())
            .collect()
    }

    /// Find all skills that have multiple representations (candidates for consistency checks).
    pub fn multi_repr_skills(&self) -> Vec<(&str, usize)> {
        self.representations
            .iter()
            .filter(|(_, reprs)| reprs.len() > 1)
            .map(|(id, reprs)| (id.as_str(), reprs.len()))
            .collect()
    }

    /// Count total registered representations.
    pub fn total_representations(&self) -> usize {
        self.representations.values().map(|v| v.len()).sum()
    }

    /// Count unique skills.
    pub fn skill_count(&self) -> usize {
        self.representations.len()
    }
}

impl Default for RepSwitchMap {
    fn default() -> Self {
        Self::new()
    }
}

// ---------------------------------------------------------------------------
// 3. Disk Scanner — Discover representations from filesystem
// ---------------------------------------------------------------------------

/// Scan known directories for skill representations.
pub struct RepresentationScanner {
    /// Project root directory
    pub root: PathBuf,
}

impl RepresentationScanner {
    pub fn new(root: &Path) -> Self {
        Self {
            root: root.to_path_buf(),
        }
    }

    /// Scan all representation directories and build a RepSwitchMap.
    pub fn scan_all(&self) -> RepSwitchMap {
        let mut map = RepSwitchMap::new();

        // Scan anomalon_kernel/.agents/*.md
        self.scan_agents_dir(
            &self.root.join("anomalon_kernel").join(".agents"),
            &mut map,
            SkillRepresentation::AgentPrompt,
        );

        // Scan .claude/agents/*.md
        self.scan_agents_dir(&self.root.join(".claude").join("agents"), &mut map, |p| {
            SkillRepresentation::ClaudeCodeAgent(p)
        });

        // Scan anomalon_kernel/.skills/*/SKILL.md
        self.scan_skills_dir(
            &self.root.join("anomalon_kernel").join(".skills"),
            &mut map,
            SkillRepresentation::McpSkill,
        );

        // Scan .claude/skills/*/skill.md
        self.scan_skills_dir(&self.root.join(".claude").join("skills"), &mut map, |p| {
            SkillRepresentation::ClaudeCodeSlash(p)
        });

        map
    }

    fn scan_agents_dir<F>(&self, dir: &PathBuf, map: &mut RepSwitchMap, make_repr: F)
    where
        F: Fn(PathBuf) -> SkillRepresentation,
    {
        if let Ok(entries) = std::fs::read_dir(dir) {
            for entry in entries.flatten() {
                let path = entry.path();
                if path.extension().and_then(|e| e.to_str()) == Some("md") {
                    if let Some(stem) = path.file_stem().and_then(|s| s.to_str()) {
                        map.register(stem, make_repr(path.clone()));
                    }
                }
            }
        }
    }

    fn scan_skills_dir<F>(&self, dir: &PathBuf, map: &mut RepSwitchMap, make_repr: F)
    where
        F: Fn(PathBuf) -> SkillRepresentation,
    {
        if let Ok(entries) = std::fs::read_dir(dir) {
            for entry in entries.flatten() {
                let path = entry.path();
                if path.is_dir() {
                    if let Some(name) = path.file_name().and_then(|s| s.to_str()) {
                        // Skip _shared and other underscore-prefixed dirs
                        if name.starts_with('_') {
                            continue;
                        }
                        // Check for SKILL.md or skill.md
                        let skill_upper = path.join("SKILL.md");
                        let skill_lower = path.join("skill.md");
                        let skill_path = if skill_upper.exists() {
                            Some(skill_upper)
                        } else if skill_lower.exists() {
                            Some(skill_lower)
                        } else {
                            None
                        };
                        if let Some(sp) = skill_path {
                            map.register(name, make_repr(sp));
                        }
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// 4. Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_rep_switch_map() {
        let mut map = RepSwitchMap::new();

        map.register(
            "blackrod",
            SkillRepresentation::AgentPrompt(PathBuf::from("agents/blackrod.md")),
        );
        map.register(
            "blackrod",
            SkillRepresentation::McpSkill(PathBuf::from("skills/blackrod/SKILL.md")),
        );
        map.register(
            "blackrod",
            SkillRepresentation::ClaudeCodeAgent(PathBuf::from(".claude/agents/blackrod.md")),
        );

        assert_eq!(map.get_all("blackrod").len(), 3);
        assert_eq!(map.get_canonical("blackrod").len(), 2);
        assert_eq!(map.skill_count(), 1);
        assert_eq!(map.total_representations(), 3);

        let switched = map.switch("blackrod", RepKind::McpSkill).unwrap();
        assert_eq!(switched.kind_label(), "MCP Skill");
    }

    #[test]
    fn test_multi_repr_detection() {
        let mut map = RepSwitchMap::new();

        map.register(
            "blackrod",
            SkillRepresentation::AgentPrompt(PathBuf::from("a")),
        );
        map.register(
            "blackrod",
            SkillRepresentation::McpSkill(PathBuf::from("b")),
        );
        map.register(
            "lint",
            SkillRepresentation::ClaudeCodeSlash(PathBuf::from("c")),
        );

        let multi = map.multi_repr_skills();
        assert_eq!(multi.len(), 1);
        assert_eq!(multi[0].0, "blackrod");
        assert_eq!(multi[0].1, 2);
    }

    #[test]
    fn test_is_canonical() {
        assert!(SkillRepresentation::AgentPrompt(PathBuf::from("x")).is_canonical());
        assert!(SkillRepresentation::McpSkill(PathBuf::from("x")).is_canonical());
        assert!(!SkillRepresentation::ClaudeCodeSlash(PathBuf::from("x")).is_canonical());
        assert!(!SkillRepresentation::ClaudeCodeAgent(PathBuf::from("x")).is_canonical());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__skill_representation.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__skill_representation.rs bytes=8171 sha256=a5fda24284c58b74484c5c1d0ce54dd0d25294c02354af3ac9ff87e670dd3f48

use std::collections::HashMap;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SkillRepresentation {
    McpSkill(PathBuf),
    ClaudeCodeSlash(PathBuf),
    AgentPrompt(PathBuf),
    ClaudeCodeAgent(PathBuf),
}

impl SkillRepresentation {
    pub fn path(&self) -> &PathBuf {
        match self {
            SkillRepresentation::McpSkill(p)
            | SkillRepresentation::ClaudeCodeSlash(p)
            | SkillRepresentation::AgentPrompt(p)
            | SkillRepresentation::ClaudeCodeAgent(p) => p,
        }
    }

    pub fn kind_label(&self) -> &'static str {
        match self {
            SkillRepresentation::McpSkill(_) => "MCP Skill",
            SkillRepresentation::ClaudeCodeSlash(_) => "Claude Code Slash",
            SkillRepresentation::AgentPrompt(_) => "Agent Prompt",
            SkillRepresentation::ClaudeCodeAgent(_) => "Claude Code Agent",
        }
    }

    pub fn is_canonical(&self) -> bool {
        matches!(
            self,
            SkillRepresentation::AgentPrompt(_) | SkillRepresentation::McpSkill(_)
        )
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct RepSwitchKey {
    pub skill_id: String,
    pub source_kind: RepKind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum RepKind {
    McpSkill,
    ClaudeCodeSlash,
    AgentPrompt,
    ClaudeCodeAgent,
}

impl RepKind {
    pub fn from_repr(repr: &SkillRepresentation) -> Self {
        match repr {
            SkillRepresentation::McpSkill(_) => RepKind::McpSkill,
            SkillRepresentation::ClaudeCodeSlash(_) => RepKind::ClaudeCodeSlash,
            SkillRepresentation::AgentPrompt(_) => RepKind::AgentPrompt,
            SkillRepresentation::ClaudeCodeAgent(_) => RepKind::ClaudeCodeAgent,
        }
    }
}

pub struct RepSwitchMap {
    pub representations: HashMap<String, Vec<SkillRepresentation>>,
}

impl RepSwitchMap {
    pub fn new() -> Self {
        Self {
            representations: HashMap::new(),
        }
    }

    pub fn register(&mut self, skill_id: &str, repr: SkillRepresentation) {
        self.representations
            .entry(skill_id.to_string())
            .or_default()
            .push(repr);
    }

    pub fn get_all(&self, skill_id: &str) -> Vec<&SkillRepresentation> {
        self.representations
            .get(skill_id)
            .map(|v| v.iter().collect())
            .unwrap_or_default()
    }

    pub fn get_by_kind(&self, skill_id: &str, kind: RepKind) -> Option<&SkillRepresentation> {
        self.representations
            .get(skill_id)?
            .iter()
            .find(|r| RepKind::from_repr(r) == kind)
    }

    pub fn switch(&self, skill_id: &str, target_kind: RepKind) -> Option<&SkillRepresentation> {
        self.get_by_kind(skill_id, target_kind)
    }

    pub fn get_canonical(&self, skill_id: &str) -> Vec<&SkillRepresentation> {
        self.get_all(skill_id)
            .into_iter()
            .filter(|r| r.is_canonical())
            .collect()
    }

    pub fn multi_repr_skills(&self) -> Vec<(&str, usize)> {
        self.representations
            .iter()
            .filter(|(_, reprs)| reprs.len() > 1)
            .map(|(id, reprs)| (id.as_str(), reprs.len()))
            .collect()
    }

    pub fn total_representations(&self) -> usize {
        self.representations.values().map(|v| v.len()).sum()
    }

    pub fn skill_count(&self) -> usize {
        self.representations.len()
    }
}

impl Default for RepSwitchMap {
    fn default() -> Self {
        Self::new()
    }
}

pub struct RepresentationScanner {
    pub root: PathBuf,
}

impl RepresentationScanner {
    pub fn new(root: &Path) -> Self {
        Self {
            root: root.to_path_buf(),
        }
    }

    pub fn scan_all(&self) -> RepSwitchMap {
        let mut map = RepSwitchMap::new();

        self.scan_skills_dir(
            &self.root.join("anomalon_kernel").join(".skills"),
            &mut map,
            SkillRepresentation::McpSkill,
        );

        self.scan_skills_dir(&self.root.join(".claude").join("skills"), &mut map, |p| {
            SkillRepresentation::ClaudeCodeSlash(p)
        });

        map
    }

    fn scan_agents_dir<F>(&self, dir: &PathBuf, map: &mut RepSwitchMap, make_repr: F)
    where
        F: Fn(PathBuf) -> SkillRepresentation,
    {
        if let Ok(entries) = std::fs::read_dir(dir) {
            for entry in entries.flatten() {
                let path = entry.path();
                if path.extension().and_then(|e| e.to_str()) == Some("md") {
                    if let Some(stem) = path.file_stem().and_then(|s| s.to_str()) {
                        map.register(stem, make_repr(path.clone()));
                    }
                }
            }
        }
    }

    fn scan_skills_dir<F>(&self, dir: &PathBuf, map: &mut RepSwitchMap, make_repr: F)
    where
        F: Fn(PathBuf) -> SkillRepresentation,
    {
        if let Ok(entries) = std::fs::read_dir(dir) {
            for entry in entries.flatten() {
                let path = entry.path();
                if path.is_dir() {
                    if let Some(name) = path.file_name().and_then(|s| s.to_str()) {
                        if name.starts_with('_') {
                            continue;
                        }
                        let skill_upper = path.join("SKILL.md");
                        let skill_lower = path.join("skill.md");
                        let skill_path = if skill_upper.exists() {
                            Some(skill_upper)
                        } else if skill_lower.exists() {
                            Some(skill_lower)
                        } else {
                            None
                        };
                        if let Some(sp) = skill_path {
                            map.register(name, make_repr(sp));
                        }
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_rep_switch_map() {
        let mut map = RepSwitchMap::new();

        map.register(
            "blackrod",
            SkillRepresentation::AgentPrompt(PathBuf::from("agents/blackrod.md")),
        );
        map.register(
            "blackrod",
            SkillRepresentation::McpSkill(PathBuf::from("skills/blackrod/SKILL.md")),
        );
        map.register(
            "blackrod",
            SkillRepresentation::ClaudeCodeAgent(PathBuf::from(".claude/agents/blackrod.md")),
        );

        assert_eq!(map.get_all("blackrod").len(), 3);
        assert_eq!(map.get_canonical("blackrod").len(), 2);
        assert_eq!(map.skill_count(), 1);
        assert_eq!(map.total_representations(), 3);

        let switched = map.switch("blackrod", RepKind::McpSkill).unwrap();
        assert_eq!(switched.kind_label(), "MCP Skill");
    }

    #[test]
    fn test_multi_repr_detection() {
        let mut map = RepSwitchMap::new();

        map.register(
            "blackrod",
            SkillRepresentation::AgentPrompt(PathBuf::from("a")),
        );
        map.register(
            "blackrod",
            SkillRepresentation::McpSkill(PathBuf::from("b")),
        );
        map.register(
            "lint",
            SkillRepresentation::ClaudeCodeSlash(PathBuf::from("c")),
        );

        let multi = map.multi_repr_skills();
        assert_eq!(multi.len(), 1);
        assert_eq!(multi[0].0, "blackrod");
        assert_eq!(multi[0].1, 2);
    }

    #[test]
    fn test_is_canonical() {
        assert!(SkillRepresentation::AgentPrompt(PathBuf::from("x")).is_canonical());
        assert!(SkillRepresentation::McpSkill(PathBuf::from("x")).is_canonical());
        assert!(!SkillRepresentation::ClaudeCodeSlash(PathBuf::from("x")).is_canonical());
        assert!(!SkillRepresentation::ClaudeCodeAgent(PathBuf::from("x")).is_canonical());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__skill_representation.rs
