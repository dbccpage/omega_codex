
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
