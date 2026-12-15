
use std::path::Path;

use crate::ascent::lambdas::l161::family_category::{
    Constraint, FamilyMember, MemberStatus, PropagationRule, Severity, SkillFamily,
};

pub struct FamilyParser {
    pub registry_path: std::path::PathBuf,
}

impl FamilyParser {
    pub fn new(registry_path: &Path) -> Self {
        Self {
            registry_path: registry_path.to_path_buf(),
        }
    }

    pub fn parse_all(&self) -> Result<Vec<SkillFamily>, String> {
        let content = std::fs::read_to_string(&self.registry_path)
            .map_err(|e| format!("Failed to read {}: {}", self.registry_path.display(), e))?;

        self.parse_content(&content)
    }

    pub fn parse_content(&self, content: &str) -> Result<Vec<SkillFamily>, String> {
        let sections = self.split_family_sections(content);

        let families: Vec<SkillFamily> = sections
            .into_iter()
            .filter_map(|(family_id, section_body)| {
                self.parse_family_section(&family_id, &section_body).ok()
            })
            .collect();

        if let Some(py_registry) = self.extract_python_registry(content) {
            self.cross_check(&families, &py_registry);
        }

        Ok(families)
    }

    fn split_family_sections(&self, content: &str) -> Vec<(String, String)> {
        let (mut sections, final_id, final_body) = content.lines().fold(
            (Vec::new(), None::<String>, String::new()),
            |(mut sections, current_id, mut current_body), line| {
                if let Some(header) = line.strip_prefix("### ") {
                    if let Some(id) = current_id {
                        sections.push((id, current_body));
                        current_body = String::new();
                    } else {
                        current_body.clear();
                    }
                    (sections, Some(header.trim().to_string()), current_body)
                } else if current_id.is_some() {
                    current_body.push_str(line);
                    current_body.push('\n');
                    (sections, current_id, current_body)
                } else {
                    (sections, current_id, current_body)
                }
            },
        );

        if let Some(id) = final_id {
            sections.push((id, final_body));
        }

        sections
    }

    fn parse_family_section(&self, id: &str, body: &str) -> Result<SkillFamily, String> {
        let description = self.extract_description(body);
        let mut family = SkillFamily::new(id, &description);

        family.members = self.parse_members(body);
        family.constraints = self.parse_constraints(body);
        family.propagation_rules = self.parse_propagation_rules(body);
        family.related_skills = self.parse_related_skills(body);

        Ok(family)
    }

    fn extract_description(&self, body: &str) -> String {
        body.lines()
            .map(|l| l.trim())
            .skip_while(|t| t.is_empty())
            .take_while(|t| {
                !t.is_empty() && !t.starts_with("**") && !t.starts_with('>') && !t.starts_with('|')
            })
            .collect::<Vec<_>>()
            .join(" ")
    }

    fn parse_members(&self, body: &str) -> Vec<FamilyMember> {
        body.lines()
            .map(|l| l.trim())
            .skip_while(|t| *t != "**Members:**")
            .skip(1) // skip the "**Members:**" line itself
            .take_while(|t| !t.starts_with("**") && !t.starts_with("---"))
            .filter(|t| t.starts_with("- `"))
            .filter_map(|t| self.parse_member_line(t))
            .collect()
    }

    fn parse_member_line(&self, line: &str) -> Option<FamilyMember> {
        let line = line.strip_prefix("- `")?;

        let backtick_end = line.find('`')?;
        let skill_id = &line[..backtick_end];
        let rest = &line[backtick_end + 1..];

        let bracket_start = rest.find('[')?;
        let bracket_end = rest.find(']')?;
        let status_str = &rest[bracket_start + 1..bracket_end];

        Some(FamilyMember::new(skill_id, MemberStatus::parse(status_str)))
    }

    fn parse_constraints(&self, body: &str) -> Vec<Constraint> {
        body.lines()
            .map(|l| l.trim())
            .skip_while(|t| *t != "**Shared Constraints:**")
            .skip(1) // skip the marker line itself
            .take_while(|t| !t.starts_with("**") && !t.starts_with("---"))
            .filter_map(|t| t.strip_prefix("- "))
            .map(|text| {
                let text = text.trim_start_matches("**").trim_end_matches("**");
                let id = self.extract_constraint_id(text);
                Constraint::new(&id, text, Severity::Medium) // Default; refined by propagation rules
            })
            .collect()
    }

    fn extract_constraint_id(&self, text: &str) -> String {
        if let Some(colon_pos) = text.find(':') {
            let candidate = text[..colon_pos].trim();
            if candidate
                .chars()
                .all(|c| c.is_uppercase() || c == '_' || c == ' ')
                && !candidate.is_empty()
            {
                return candidate.replace(' ', "_");
            }
        }

        text.split_whitespace()
            .take(4)
            .collect::<Vec<_>>()
            .join("_")
            .to_lowercase()
            .replace(|c: char| !c.is_alphanumeric() && c != '_', "")
    }

    fn parse_propagation_rules(&self, body: &str) -> Vec<PropagationRule> {
        let table_lines: Vec<&str> = body
            .lines()
            .map(|l| l.trim())
            .skip_while(|t| *t != "**Propagation Patterns:**")
            .skip(1) // skip the marker line itself
            .take_while(|t| {
                if t.starts_with("**") {
                    false
                } else if t.starts_with("---") && !t.contains('|') {
                    false
                } else {
                    true
                }
            })
            .filter(|t| t.starts_with('|'))
            .collect();

        table_lines
            .into_iter()
            .skip_while(|t| t.contains("Pattern") && t.contains("Example")) // skip header
            .filter(|t| !t.contains("---")) // skip separator rows
            .filter_map(|t| self.parse_table_row(t))
            .collect()
    }

    fn parse_table_row(&self, line: &str) -> Option<PropagationRule> {
        let cells: Vec<&str> = line.split('|').collect();
        if cells.len() < 4 {
            return None;
        }

        let pattern = cells[1].trim();
        let example = cells[2].trim();
        let targets_str = cells[3].trim();

        if pattern.is_empty() || pattern.contains("---") {
            return None;
        }

        let targets: Vec<String> = if targets_str == "All members" {
            vec!["All members".to_string()]
        } else {
            targets_str
                .split(',')
                .map(|t| t.trim().to_string())
                .filter(|t| !t.is_empty())
                .collect()
        };

        Some(PropagationRule::new(pattern, example, targets))
    }

    fn parse_related_skills(&self, body: &str) -> Vec<String> {
        body.lines()
            .map(|l| l.trim())
            .find(|t| t.starts_with("**Related Skills"))
            .map(|line| {
                line.split('`')
                    .enumerate()
                    .filter(|(i, _)| i % 2 == 1)
                    .map(|(_, s)| s.to_string())
                    .collect()
            })
            .unwrap_or_default()
    }

    fn extract_python_registry(
        &self,
        content: &str,
    ) -> Option<std::collections::HashMap<String, Vec<String>>> {
        let start = content.find("FAMILY_REGISTRY = {")?;
        let block = &content[start..];
        let end = block.find("\n}")?;
        let block = &block[..end + 2];

        let (mut registry, final_family, final_members) = block.lines().fold(
            (
                std::collections::HashMap::new(),
                None::<String>,
                Vec::<String>::new(),
            ),
            |(mut reg, current_family, mut current_members), line| {
                let trimmed = line.trim();

                if trimmed.starts_with('"')
                    && (trimmed.contains("]: [") || trimmed.contains("\": ["))
                {
                    if let Some(ref fam) = current_family {
                        reg.insert(fam.clone(), current_members);
                        current_members = Vec::new();
                    }
                    let new_family = trimmed
                        .get(1..)
                        .and_then(|s| s.find('"').map(|end| s[..end].to_string()));
                    return (reg, new_family, current_members);
                }

                if current_family.is_some() {
                    let t = trimmed
                        .trim_start_matches('[')
                        .trim_end_matches("],")
                        .trim_end_matches(']');
                    let new_members: Vec<String> = t
                        .split(',')
                        .map(|part| part.trim().trim_matches('"'))
                        .filter(|part| {
                            !part.is_empty()
                                && !part.contains('{')
                                && !part.contains('}')
                                && !part.contains(':')
                        })
                        .map(|s| s.to_string())
                        .collect();
                    current_members.extend(new_members);
                }

                (reg, current_family, current_members)
            },
        );

        if let Some(fam) = final_family {
            registry.insert(fam, final_members);
        }

        if registry.is_empty() {
            None
        } else {
            Some(registry)
        }
    }

    fn cross_check(
        &self,
        families: &[SkillFamily],
        py_registry: &std::collections::HashMap<String, Vec<String>>,
    ) {
        py_registry.iter().for_each(|(py_family, py_members)| {
            if let Some(family) = families.iter().find(|f| f.id == *py_family) {
                let active_ids: Vec<String> = family
                    .active_member_ids()
                    .iter()
                    .map(|s| s.to_string())
                    .collect();
                py_members.iter().for_each(|pm| {
                    if !active_ids.contains(pm) {
                    }
                });
            }
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_registry() -> &'static str {
        r#"# Skill Family Registry

Central registry for skill families.

## Families

### code-quality

Skills that enforce code standards and quality checks.

**Members:**

- `lint` [EXISTS]
- `code-review` [EXISTS]
- `frontend-code-review` [PLANNED]
- `run-tests` [EXISTS]
- `ci-cd` [EXISTS]

**Shared Constraints:**

- Pre-commit checklist items
- CI pipeline integration
- Severity classifications (CRITICAL/HIGH/MEDIUM/LOW)

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| Severity thresholds | "CRITICAL blocks merge" | All members |
| Tool configuration | ruff rules, mypy strict | lint, run-tests |

**Related Skills (cross-family):** `github`, `ci-cd`

---

### retinue

Character wrapper skills.

**Members:**

- `hella` [EXISTS]
- `jester` [EXISTS]
- `monkey` [EXISTS]
- `master` [EXISTS]

**Shared Constraints:**

- All invoke `woland_cli` with `--character` parameter
- Execution-only: no file editing

**Propagation Patterns:**

| Pattern | Example | Propagate To |
|---------|---------|--------------|
| CLI invocation format | `woland_cli --unleash --character X` | All members |

**Related Skills (cross-family):** `code-review`
"#
    }

    #[test]
    fn test_parse_families_from_content() {
        let parser = FamilyParser::new(Path::new("test.md"));
        let families = parser.parse_content(sample_registry()).unwrap();

        assert_eq!(families.len(), 2);
        assert_eq!(families[0].id, "code-quality");
        assert_eq!(families[1].id, "retinue");
    }

    #[test]
    fn test_parse_members() {
        let parser = FamilyParser::new(Path::new("test.md"));
        let families = parser.parse_content(sample_registry()).unwrap();

        let cq = &families[0];
        assert_eq!(cq.members.len(), 5);
        assert_eq!(cq.active_members().len(), 4);
        assert!(cq.contains_active("lint"));
        assert!(!cq.contains_active("frontend-code-review"));
    }

    #[test]
    fn test_parse_constraints() {
        let parser = FamilyParser::new(Path::new("test.md"));
        let families = parser.parse_content(sample_registry()).unwrap();

        let cq = &families[0];
        assert_eq!(cq.constraints.len(), 3);
    }

    #[test]
    fn test_parse_propagation_rules() {
        let parser = FamilyParser::new(Path::new("test.md"));
        let families = parser.parse_content(sample_registry()).unwrap();

        let cq = &families[0];
        assert_eq!(cq.propagation_rules.len(), 2);
        assert!(cq.propagation_rules[0].targets_all());
        assert!(!cq.propagation_rules[1].targets_all());
        assert_eq!(cq.propagation_rules[1].targets.len(), 2);
    }

    #[test]
    fn test_parse_related_skills() {
        let parser = FamilyParser::new(Path::new("test.md"));
        let families = parser.parse_content(sample_registry()).unwrap();

        assert_eq!(families[0].related_skills, vec!["github", "ci-cd"]);
        assert_eq!(families[1].related_skills, vec!["code-review"]);
    }

    #[test]
    fn test_member_line_parsing() {
        let parser = FamilyParser::new(Path::new("test.md"));

        let m = parser.parse_member_line("- `lint` [EXISTS]").unwrap();
        assert_eq!(m.skill_id, "lint");
        assert_eq!(m.status, MemberStatus::Exists);

        let m = parser
            .parse_member_line("- `procurator-cc` [CONSOLIDATED -> procurators]")
            .unwrap();
        assert_eq!(m.skill_id, "procurator-cc");
        assert_eq!(
            m.status,
            MemberStatus::Consolidated {
                target: "procurators".to_string()
            }
        );
    }

    #[test]
    fn test_propagation_targets() {
        let parser = FamilyParser::new(Path::new("test.md"));
        let families = parser.parse_content(sample_registry()).unwrap();

        let cq = &families[0];
        let targets = cq.get_propagation_targets("lint");
        assert!(targets.contains(&"code-review".to_string()));
        assert!(targets.contains(&"run-tests".to_string()));
        assert!(targets.contains(&"ci-cd".to_string()));
        assert!(!targets.contains(&"lint".to_string()));
    }
}
