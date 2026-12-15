--- yaml
title: lambda_reference_front_matter
file_name: lambda_reference_front_matter.md
file_location: ~/anomalon/anomalon_kernel/.skills/_templates/lambda_reference_front_matter.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Lambda reference front matter (standard header)

**Lambda reference docs are not skills.** They live in `.anomalon/skills/lambda-engine/lambda-references/` as reference content for the Lambda Engine (no SKILL.md, no directory-per-skill). They still use YAML + bold header + hierarchy for consistency.

**Spec:** [Skill front matter spec](_shared/skill_frontmatter_spec.md) | [Lambda hierarchy](_shared/lambda_hierarchy.md)  
**Refs location:** [lambda-engine/lambda-references/](../lambda-engine/lambda-references/README.md)

## 1. Required: YAML front matter (first block)

Anthropic requires every skill to start with a YAML block. Use lowercase `name` with hyphens; `description` must say what the reference does and when to use it (max 1024 chars).

```yaml
---
name: lambda-{role}-{topic}-reference
description: {One or two sentences: what this reference defines/verifies and when to use it.}
---
```

## 2. Required: Bold header block (in body, after YAML)

Then the standard bold block for Lambda traceability:

```markdown
# {Title} -- {Subtitle}

**Lambda Kernels:** {comma-separated kernel names and IDs, e.g. Lambda_compress (151), Lambda_expand (152)}
**Role:** {One sentence: what this reference defines and verifies.}
**Version:** 1.0
**Status:** CANONICAL | DRAFT
**Tier:** {N} -- {Tier name}   (optional but recommended)
**Part of:** {e.g. The Lambda Engine Tier 14 Extension (Lambdas 151-160), Sprint NNN}
**Depends on:** {optional; e.g. Lambda_MMO (Tier 9), lower-tier kernels}

---

## Standard Lambda Hierarchy

See: [Lambda hierarchy](_shared/lambda_hierarchy.md) for tier stack, roles, and CODEX index. (From a file in `lambda-references/` use `../../_shared/lambda_hierarchy.md`.)

---

## {First section of your reference}
```

## Rules

1. **YAML first:** File must start with `---` and a valid `name` and `description` so parsers (MCP, definition_sync) and Anthropic’s skill format are satisfied.
2. **Lambda Kernels** must list kernel IDs (e.g. 151-154) so they match the manifest and codex.
3. **Tier** must align with the hierarchy (no Tier 11 in body if header says Tier 14).
4. **Part of** must name the extension/sprint for traceability.
5. Every file must include the "Standard Lambda Hierarchy" section (link or inline tables).
