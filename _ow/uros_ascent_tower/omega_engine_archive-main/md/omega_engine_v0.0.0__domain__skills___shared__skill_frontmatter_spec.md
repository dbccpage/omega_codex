--- yaml
title: skill_frontmatter_spec
file_name: skill_frontmatter_spec.md
file_location: ~/anomalon/anomalon_kernel/domain/skills/_shared/skill_frontmatter_spec.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Skill front matter specification (Anthropic)

All skills must use **YAML front matter** so tools and Claude can discover and load them correctly.

**Source:** [Agent Skills – Overview](https://docs.anthropic.com/en/docs/agents-and-tools/agent-skills/overview) (Anthropic).

## Required: YAML block first

Every `SKILL.md` (and, for consistency, every lambda reference `.md` in `.anomalon/skills/`) must start with a YAML block between `---` delimiters:

```yaml
---
name: your-skill-name
description: Brief description of what this skill does and when to use it.
---
```

## Required fields

| Field | Rules |
|-------|--------|
| **name** | Required. Max 64 characters. Lowercase letters, numbers, and hyphens only. No XML. Reserved words forbidden: `anthropic`, `claude`. |
| **description** | Required, non-empty. Max 1024 characters. No XML. Should state both what the skill does and when Claude should use it. |

## Why YAML

- **Progressive disclosure:** Claude (and the MCP server) loads only `name` and `description` at startup for discovery; the full file is read only when the skill is triggered.
- **Parsing:** `mcp_servers/agents_mcp/skills.parse_skill_frontmatter()` and `sync/definition_sync.parse_yaml_frontmatter()` expect content to start with `---` and parse the first YAML block. Without it, metadata is empty and the skill is not properly indexed.
- **Cross-surface:** The same format is used for Claude Code (`.claude/skills/`), Claude API, and Agent SDK; `.anomalon/skills/` should match for consistency.

## Optional fields (Anthropic / MCP)

- `allowed-tools`: list of tool names (MCP).
- `triggers`, `user-invocable`, `specialties`, `shared_refs`: used by definition_sync for agent/skill metadata.

## Lambda reference files

Lambda reference docs live in **`.anomalon/skills/lambda-engine/lambda-references/`**. They are not skills (no SKILL.md, no directory-per-skill); they are long-form reference content for the Lambda Engine, indexed by SkillDispatcher for `get_skill_context`. They should still start with YAML so that:

1. They comply with the same “legal” front matter as directory skills.
2. Any future indexing or listing can parse `name` and `description`.
3. The bold header block (Lambda Kernels, Role, Tier, etc.) remains in the **body** after the closing `---`.

Example:

```yaml
---
name: lambda-analyst-algtop-diffgeo-reference
description: Verify homotopy invariants, cohomology, spectral sequences, Cartan formalism, spinor geometry, principal bundles, and differential-geometric index theorems. Use for algebraic topology and advanced differential geometry (Lambdas 76-85).
---

# The Analyst: Algebraic Topology & Advanced Differential Geometry Reference

**Lambda Kernels:** ...
**Role:** ...
```
