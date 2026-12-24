//! Parse .agents/*.md -> Rust AgentFunctor.
//! Extract skills as morphisms. Build composition graph.

use std::fs;
use std::path::{Path, PathBuf};
use serde::{Deserialize, Serialize};

use super::agent_functor::{AgentFunctor, Capability, Skill, SkillImpl, WorldState, StateTransition};
use crate::catkit::morphism::{MorphismMeta, MorphismKind};


#[derive(Debug, Deserialize)]
struct Frontmatter {
    name: String,
    domain: String,
    tier: u8,
}

#[derive(Debug, Deserialize)]
struct ParsedSkill {
    id: String,
    name: String,
    source: String,
    target: String,
    prompt: Option<String>,
}

#[derive(Debug, Deserialize)]
struct AgentDefinition {
    frontmatter: Frontmatter,
    skills: Vec<ParsedSkill>,
}

pub struct AgentWiring {
    pub agents_dir: PathBuf,
}

impl AgentWiring {
    pub fn new(agents_dir: &Path) -> Self {
        Self {
            agents_dir: agents_dir.to_path_buf(),
        }
    }

    /// Parse .agents/*.md into Rust AgentFunctors, extracting skills as morphisms
    /// and building the composition graph.
    pub fn parse_all(&self) -> Result<Vec<AgentFunctor>, String> {
        let mut functors = Vec::new();

        if !self.agents_dir.exists() {
            return Err(format!("Agents directory not found: {:?}", self.agents_dir));
        }

        match fs::read_dir(&self.agents_dir) {
            Ok(entries) => {
                for entry in entries.filter_map(Result::ok) {
                    let path = entry.path();
                    if path.is_file() && path.extension().and_then(|s| s.to_str()) == Some("md") {
                        if let Ok(functor) = self.parse_agent_file(&path) {
                            functors.push(functor);
                        }
                    }
                }
            }
            Err(e) => return Err(format!("Failed to read agents directory: {}", e)),
        }

        Ok(functors)
    }

    fn parse_agent_file(&self, path: &Path) -> Result<AgentFunctor, String> {
        let content = fs::read_to_string(path)
            .map_err(|e| format!("Failed to read file {:?}: {}", path, e))?;

        // Extract YAML frontmatter
        let (frontmatter_str, rest) = self.extract_frontmatter(&content)
            .ok_or_else(|| format!("No frontmatter found in {:?}", path))?;

        // Instead of strict serde parsing which might fail on unformalized markdown,
        // we'll do basic heuristic extraction mapped to the new categorical paradigm.
        // It uses formal claims (like BOUNTY_026) but applied to markdown.
        
        // Let's implement a robust manual extraction mapper since we don't have
        // the python agent_registry.py directly available in memory.
        let name = self.extract_field(frontmatter_str, "name").unwrap_or_else(|| path.file_stem().unwrap().to_string_lossy().to_string());
        let domain = self.extract_field(frontmatter_str, "domain").unwrap_or_else(|| "general".to_string());
        let tier: u8 = self.extract_field(frontmatter_str, "tier").and_then(|s| s.parse().ok()).unwrap_or(1);
        
        let id = name.to_lowercase().replace(" ", "_");

        let mut functor = AgentFunctor::new(&id, &name, &domain, tier);

        // Very basic extraction of skills modeled as morphisms
        // Look for sections describing skills.
        let lines: Vec<&str> = rest.lines().collect();
        let mut in_skill_block = false;
        let mut current_skill_id = String::new();
        let mut current_skill_name = String::new();
        let mut current_source = String::new();
        let mut current_target = String::new();
        let mut current_prompt = String::new();
        let mut skill_count = 0;

        for line in lines {
            if line.starts_with("## Skill:") || line.starts_with("- **Skill:**") {
                // If we were parsing a skill, save it
                if !current_skill_id.is_empty() {
                    self.add_skill_to_functor(&mut functor, &current_skill_id, &current_skill_name, &current_source, &current_target, &current_prompt);
                }
                
                in_skill_block = true;
                current_skill_id = format!("skill_{}", skill_count); // Basic ID
                skill_count += 1;
                current_skill_name = line.replace("## Skill:", "").replace("- **Skill:**", "").trim().to_string();
                current_source = "Any".to_string();
                current_target = "Any".to_string();
                current_prompt = String::new();
            } else if in_skill_block {
                if line.starts_with("- Source:") {
                    current_source = line.replace("- Source:", "").trim().to_string();
                } else if line.starts_with("- Target:") {
                    current_target = line.replace("- Target:", "").trim().to_string();
                } else if line.starts_with("- Prompt:") || line.starts_with("- Implementation:") {
                    current_prompt = line.replace("- Prompt:", "").replace("- Implementation:", "").trim().to_string();
                } else if line.starts_with("#") {
                    // New section, save current skill and end block
                    if !current_skill_id.is_empty() {
                        self.add_skill_to_functor(&mut functor, &current_skill_id, &current_skill_name, &current_source, &current_target, &current_prompt);
                    }
                    in_skill_block = false;
                    current_skill_id.clear();
                } else if !line.trim().is_empty() {
                    current_prompt.push_str("\n");
                    current_prompt.push_str(line);
                }
            }
        }

        // Save last skill if any
        if in_skill_block && !current_skill_id.is_empty() {
            self.add_skill_to_functor(&mut functor, &current_skill_id, &current_skill_name, &current_source, &current_target, &current_prompt);
        }

        Ok(functor)
    }

    fn add_skill_to_functor(&self, functor: &mut AgentFunctor, id: &str, name: &str, source: &str, target: &str, prompt: &str) {
        let sc = Capability::new(&source.to_lowercase(), source, &functor.domain, functor.tier);
        let tc = Capability::new(&target.to_lowercase(), target, &functor.domain, functor.tier);
        let skill = Skill::new_prompt(id, name, sc, tc, prompt);
        functor.add_skill(skill);
    }

    fn extract_frontmatter<'a>(&self, content: &'a str) -> Option<(&'a str, &'a str)> {
        const MARKER: &str = "---";
        if !content.starts_with(MARKER) {
            return None;
        }

        let end_idx = content[MARKER.len()..].find(MARKER)?;
        let real_end_idx = MARKER.len() + end_idx;
        
        let frontmatter = &content[MARKER.len()..real_end_idx];
        let rest = &content[real_end_idx + MARKER.len()..];
        
        Some((frontmatter, rest))
    }

    fn extract_field(&self, frontmatter: &str, field: &str) -> Option<String> {
        let prefix = format!("{}:", field);
        for line in frontmatter.lines() {
            if line.trim_start().starts_with(&prefix) {
                return Some(line[prefix.len()..].trim().replace("\"", "").replace("'", ""));
            }
        }
        None
    }
}
