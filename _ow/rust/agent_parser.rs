// --- begin source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__agent_parser.rs bytes=11071 sha256=eca937fd6300ad6232f9cfbe4a39d6005f90b040bdb696082c117e653e3a6bdc
//! --- yaml
//! title: Agent Parser — Markdown to AgentFunctor
//! lambda: L161
//! tower_address: ascent/lambdas/l161/agent_parser.rs
//! status: Diamond
//! invariance_level: Tier 3
//! logic_system: Subobject Classifier (Omega)
//! substrate: Rust
//! content_hash: a0f2ad17a880532eb812dbda4bfe70b0aac7b8cb36e1bac62830414359eb19f8
//! version: 2
//! ---

//! Parse .agents/*.md -> Rust AgentFunctor.
//! Extract skills as morphisms. Build composition graph.

use serde::Deserialize;
use std::fs;
use std::path::{Path, PathBuf};

use super::agent_functor::{AgentFunctor, Capability, Skill};

#[derive(Debug, Deserialize)]
#[allow(dead_code)]
struct Frontmatter {
    name: String,
    domain: String,
    tier: u8,
}

#[derive(Debug, Deserialize)]
#[allow(dead_code)]
struct ParsedSkill {
    id: String,
    name: String,
    source: String,
    target: String,
    prompt: Option<String>,
}

#[derive(Debug, Deserialize)]
#[allow(dead_code)]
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
        let (frontmatter_str, rest) = self
            .extract_frontmatter(&content)
            .ok_or_else(|| format!("No frontmatter found in {:?}", path))?;

        // Instead of strict serde parsing which might fail on unformalized markdown,
        // we'll do basic heuristic extraction mapped to the new categorical paradigm.
        // It uses formal claims (like LAMBDA_026) but applied to markdown.

        // Let's implement a robust manual extraction mapper since we don't have
        // the python agent_registry.py directly available in memory.
        let name = self
            .extract_field(frontmatter_str, "name")
            .unwrap_or_else(|| path.file_stem().unwrap().to_string_lossy().to_string());
        let domain = self
            .extract_field(frontmatter_str, "domain")
            .unwrap_or_else(|| "general".to_string());
        let tier: u8 = self
            .extract_field(frontmatter_str, "tier")
            .and_then(|s| s.parse().ok())
            .unwrap_or(1);

        let id = name.to_lowercase().replace(" ", "_");

        let mut functor = AgentFunctor::new(
            &id,
            &name,
            &domain,
            tier,
            super::structcat::MorphismClass::Unknown,
        );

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
                    self.add_skill_to_functor(
                        &mut functor,
                        &current_skill_id,
                        &current_skill_name,
                        &current_source,
                        &current_target,
                        &current_prompt,
                    );
                }

                in_skill_block = true;
                current_skill_id = format!("skill_{}", skill_count); // Basic ID
                skill_count += 1;
                current_skill_name = line
                    .replace("## Skill:", "")
                    .replace("- **Skill:**", "")
                    .trim()
                    .to_string();
                current_source = "Any".to_string();
                current_target = "Any".to_string();
                current_prompt = String::new();
            } else if in_skill_block {
                if line.starts_with("- Source:") {
                    current_source = line.replace("- Source:", "").trim().to_string();
                } else if line.starts_with("- Target:") {
                    current_target = line.replace("- Target:", "").trim().to_string();
                } else if line.starts_with("- Prompt:") || line.starts_with("- Implementation:") {
                    current_prompt = line
                        .replace("- Prompt:", "")
                        .replace("- Implementation:", "")
                        .trim()
                        .to_string();
                } else if line.starts_with("#") {
                    // New section, save current skill and end block
                    if !current_skill_id.is_empty() {
                        self.add_skill_to_functor(
                            &mut functor,
                            &current_skill_id,
                            &current_skill_name,
                            &current_source,
                            &current_target,
                            &current_prompt,
                        );
                    }
                    in_skill_block = false;
                    current_skill_id.clear();
                } else if !line.trim().is_empty() {
                    current_prompt.push('\n');
                    current_prompt.push_str(line);
                }
            }
        }

        // Save last skill if any
        if in_skill_block && !current_skill_id.is_empty() {
            self.add_skill_to_functor(
                &mut functor,
                &current_skill_id,
                &current_skill_name,
                &current_source,
                &current_target,
                &current_prompt,
            );
        }

        Ok(functor)
    }

    fn add_skill_to_functor(
        &self,
        functor: &mut AgentFunctor,
        id: &str,
        name: &str,
        source: &str,
        target: &str,
        prompt: &str,
    ) {
        let sc = Capability::new(
            &source.to_lowercase(),
            source,
            &functor.domain,
            functor.tier,
        );
        let tc = Capability::new(
            &target.to_lowercase(),
            target,
            &functor.domain,
            functor.tier,
        );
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
                return Some(
                    line[prefix.len()..]
                        .trim()
                        .replace("\"", "")
                        .replace("'", ""),
                );
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn wiring() -> AgentWiring {
        AgentWiring::new(Path::new("/nonexistent"))
    }

    #[test]
    fn test_extract_frontmatter_valid() {
        let w = wiring();
        let content = "---\nname: test\ntier: 3\n---\n# Body\nSome content";
        let result = w.extract_frontmatter(content);
        assert!(result.is_some());
        let (fm, rest) = result.unwrap();
        assert!(fm.contains("name: test"));
        assert!(fm.contains("tier: 3"));
        assert!(rest.contains("# Body"));
    }

    #[test]
    fn test_extract_frontmatter_no_marker() {
        let w = wiring();
        let content = "No frontmatter here\nJust content";
        assert!(w.extract_frontmatter(content).is_none());
    }

    #[test]
    fn test_extract_frontmatter_single_marker() {
        let w = wiring();
        let content = "---\nname: test\nNo closing marker";
        // No second --- so find returns None
        assert!(w.extract_frontmatter(content).is_none());
    }

    #[test]
    fn test_extract_field_basic() {
        let w = wiring();
        let fm = "name: Monkey\ndomain: chaos\ntier: 2";
        assert_eq!(w.extract_field(fm, "name"), Some("Monkey".to_string()));
        assert_eq!(w.extract_field(fm, "domain"), Some("chaos".to_string()));
        assert_eq!(w.extract_field(fm, "tier"), Some("2".to_string()));
    }

    #[test]
    fn test_extract_field_quoted() {
        let w = wiring();
        let fm = "name: \"Quoted Agent\"\ndomain: 'test'";
        assert_eq!(
            w.extract_field(fm, "name"),
            Some("Quoted Agent".to_string())
        );
        assert_eq!(w.extract_field(fm, "domain"), Some("test".to_string()));
    }

    #[test]
    fn test_extract_field_missing() {
        let w = wiring();
        let fm = "name: test";
        assert!(w.extract_field(fm, "domain").is_none());
    }

    #[test]
    fn test_parse_all_nonexistent_dir() {
        let w = wiring();
        let result = w.parse_all();
        assert!(result.is_err());
    }
}
// --- end source: omega_engine_v0.1.0__omega_core__src__ascent__algebra__lambdas__l161__agent_parser.rs
// --- begin source: omega_engine_v0.0.1__.oe_legacy__agent_parser.rs bytes=9700 sha256=c5b8016d1ea2346387a931254b1669e6b417f304646417c7276cb09bbb30a5bd


use serde::Deserialize;
use std::fs;
use std::path::{Path, PathBuf};

use super::agent_functor::{AgentFunctor, Capability, Skill};

#[derive(Debug, Deserialize)]
#[allow(dead_code)]
struct Frontmatter {
    name: String,
    domain: String,
    tier: u8,
}

#[derive(Debug, Deserialize)]
#[allow(dead_code)]
struct ParsedSkill {
    id: String,
    name: String,
    source: String,
    target: String,
    prompt: Option<String>,
}

#[derive(Debug, Deserialize)]
#[allow(dead_code)]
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

        let (frontmatter_str, rest) = self
            .extract_frontmatter(&content)
            .ok_or_else(|| format!("No frontmatter found in {:?}", path))?;

        let name = self
            .extract_field(frontmatter_str, "name")
            .unwrap_or_else(|| path.file_stem().unwrap().to_string_lossy().to_string());
        let domain = self
            .extract_field(frontmatter_str, "domain")
            .unwrap_or_else(|| "general".to_string());
        let tier: u8 = self
            .extract_field(frontmatter_str, "tier")
            .and_then(|s| s.parse().ok())
            .unwrap_or(1);

        let id = name.to_lowercase().replace(" ", "_");

        let mut functor = AgentFunctor::new(
            &id,
            &name,
            &domain,
            tier,
            super::structcat::MorphismClass::Unknown,
        );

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
                if !current_skill_id.is_empty() {
                    self.add_skill_to_functor(
                        &mut functor,
                        &current_skill_id,
                        &current_skill_name,
                        &current_source,
                        &current_target,
                        &current_prompt,
                    );
                }

                in_skill_block = true;
                current_skill_id = format!("skill_{}", skill_count); // Basic ID
                skill_count += 1;
                current_skill_name = line
                    .replace("## Skill:", "")
                    .replace("- **Skill:**", "")
                    .trim()
                    .to_string();
                current_source = "Any".to_string();
                current_target = "Any".to_string();
                current_prompt = String::new();
            } else if in_skill_block {
                if line.starts_with("- Source:") {
                    current_source = line.replace("- Source:", "").trim().to_string();
                } else if line.starts_with("- Target:") {
                    current_target = line.replace("- Target:", "").trim().to_string();
                } else if line.starts_with("- Prompt:") || line.starts_with("- Implementation:") {
                    current_prompt = line
                        .replace("- Prompt:", "")
                        .replace("- Implementation:", "")
                        .trim()
                        .to_string();
                } else if line.starts_with("#") {
                    if !current_skill_id.is_empty() {
                        self.add_skill_to_functor(
                            &mut functor,
                            &current_skill_id,
                            &current_skill_name,
                            &current_source,
                            &current_target,
                            &current_prompt,
                        );
                    }
                    in_skill_block = false;
                    current_skill_id.clear();
                } else if !line.trim().is_empty() {
                    current_prompt.push('\n');
                    current_prompt.push_str(line);
                }
            }
        }

        if in_skill_block && !current_skill_id.is_empty() {
            self.add_skill_to_functor(
                &mut functor,
                &current_skill_id,
                &current_skill_name,
                &current_source,
                &current_target,
                &current_prompt,
            );
        }

        Ok(functor)
    }

    fn add_skill_to_functor(
        &self,
        functor: &mut AgentFunctor,
        id: &str,
        name: &str,
        source: &str,
        target: &str,
        prompt: &str,
    ) {
        let sc = Capability::new(
            &source.to_lowercase(),
            source,
            &functor.domain,
            functor.tier,
        );
        let tc = Capability::new(
            &target.to_lowercase(),
            target,
            &functor.domain,
            functor.tier,
        );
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
                return Some(
                    line[prefix.len()..]
                        .trim()
                        .replace("\"", "")
                        .replace("'", ""),
                );
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn wiring() -> AgentWiring {
        AgentWiring::new(Path::new("/nonexistent"))
    }

    #[test]
    fn test_extract_frontmatter_valid() {
        let w = wiring();
        let content = "---\nname: test\ntier: 3\n---\n# Body\nSome content";
        let result = w.extract_frontmatter(content);
        assert!(result.is_some());
        let (fm, rest) = result.unwrap();
        assert!(fm.contains("name: test"));
        assert!(fm.contains("tier: 3"));
        assert!(rest.contains("# Body"));
    }

    #[test]
    fn test_extract_frontmatter_no_marker() {
        let w = wiring();
        let content = "No frontmatter here\nJust content";
        assert!(w.extract_frontmatter(content).is_none());
    }

    #[test]
    fn test_extract_frontmatter_single_marker() {
        let w = wiring();
        let content = "---\nname: test\nNo closing marker";
        assert!(w.extract_frontmatter(content).is_none());
    }

    #[test]
    fn test_extract_field_basic() {
        let w = wiring();
        let fm = "name: Monkey\ndomain: chaos\ntier: 2";
        assert_eq!(w.extract_field(fm, "name"), Some("Monkey".to_string()));
        assert_eq!(w.extract_field(fm, "domain"), Some("chaos".to_string()));
        assert_eq!(w.extract_field(fm, "tier"), Some("2".to_string()));
    }

    #[test]
    fn test_extract_field_quoted() {
        let w = wiring();
        let fm = "name: \"Quoted Agent\"\ndomain: 'test'";
        assert_eq!(
            w.extract_field(fm, "name"),
            Some("Quoted Agent".to_string())
        );
        assert_eq!(w.extract_field(fm, "domain"), Some("test".to_string()));
    }

    #[test]
    fn test_extract_field_missing() {
        let w = wiring();
        let fm = "name: test";
        assert!(w.extract_field(fm, "domain").is_none());
    }

    #[test]
    fn test_parse_all_nonexistent_dir() {
        let w = wiring();
        let result = w.parse_all();
        assert!(result.is_err());
    }
}
// --- end source: omega_engine_v0.0.1__.oe_legacy__agent_parser.rs
// --- begin source: omega_engine_v0/agent_parser.rs bytes=7440 sha256=8ac21256d2b05b68035030392178b59ca8be1766729d8a8ee3ebfda66a6e4105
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
// --- end source: omega_engine_v0/agent_parser.rs
