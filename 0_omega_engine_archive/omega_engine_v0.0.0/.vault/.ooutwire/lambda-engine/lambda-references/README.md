--- yaml
title: lambda-references_readme
file_name: README.md
file_location: ~/anomalon/anomalon_kernel/.vault/.ooutwire/lambda-engine/lambda-references/README.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Lambda reference documents

These files are **reference content for the Lambda Engine**, not skills.

- They are **not** Skill packages: no `SKILL.md` naming, no directory-per-skill layout, and most do not have valid Anthropic YAML front matter (`name` / `description`). They are not discoverable as "skills" by the MCP or Claude Code skill loader.
- They **are** long-form reference docs: kernel specs, tier descriptions, and verification curricula used when the orchestrator or agents need Lambda context (e.g. via `get_skill_context` over `.anomalon/skills/`). The SkillDispatcher indexes them by filename tokens and returns raw markdown.

**Location:** `.anomalon/skills/lambda-engine/lambda-references/`  
**Shared hierarchy:** [../../_shared/lambda_hierarchy.md](../../_shared/lambda_hierarchy.md)  
**Template for new refs:** [../../_templates/lambda_reference_front_matter.md](../../_templates/lambda_reference_front_matter.md)
