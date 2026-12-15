---
name: education-engine
description: Import, validate, and manage educational content for the physics curriculum. Use when importing lesson sections, validating section format, querying lessons/sections, or bridging to Content Factory.
---
<!-- sovereign-header -->
```yaml
anomalon:
  category: education
  uros_mapping: UROS-8
  families: [education]
  status: Goo
  invariance_level: Tier 7
  codex_ref: tiers/t07_computational
```

# Education Engine Skill

Import, validate, and manage educational content for the physics curriculum.

## When to Activate

- Importing lesson sections into the education database
- Validating section file format against schema
- Querying lessons and sections
- Bridging content to the Content Factory for rendering

## Instructions

### 1. Section File Format

All section files should include YAML frontmatter following the strict schema.
See `section_template.yaml` for the canonical format and `section_schema.json` for validation.

**Required frontmatter fields:**
- `type` - File type (section, master_outline, handout, reference, social_hooks)
- `lesson` - Lesson number (integer)
- `section` - Section number (integer)
- `title` - Section title (string)

**Optional fields:**
- `part` - Part number within lesson (integer)
- `part_title` - Part title (string)
- `duration_minutes` - Estimated reading/teaching time (integer)
- `prerequisites` - List of prerequisite section codes
- `learning_objectives` - List of learning objectives
- `tldr` - One-line summary

### 2. Importing Lessons

```bash
# Using MCP tool
mcp__education__import_lesson(
    path="0_root/triangles_distinction_to_everything/lesson_001/en/",
    course_code="QM_TRIANGLES"
)
```

### 3. Querying Content

```bash
# Get section by code
mcp__education__get_section(section_code="001.06")

# List sections in lesson
mcp__education__list_sections(lesson_code="001")
```

### 4. Content Bridge

The Education Engine bridges to Content Factory for Manim rendering:

1. EE loads section from education database
2. EE generates AtomSpec from section content
3. EE calls Content Factory `create_content_item()`
4. Content appears in `aletheia.content_items`

## Checklist

- [ ] Section file has valid YAML frontmatter
- [ ] Frontmatter validates against `section_schema.json`
- [ ] Content sections use standard headers (## Big Idea, ## Summary, etc.)
- [ ] LaTeX blocks preserved in `$$...$$` delimiters
- [ ] Next section link parsed correctly

## Examples

### Valid Section File

```markdown
---
type: section
lesson: 1
section: 6
title: Why Triangles Are Rigid
part: 1
part_title: Foundations
duration_minutes: 15
learning_objectives:
  - Understand why triangles lock
  - Compare triangles vs squares
tldr: Triangles are rigid because SSS uniqueness - three fixed lengths form a unique shape.
---

# 1.06 Why Triangles Are Rigid

**Section:** 6 of 84
**Duration:** ~15 minutes
**Part:** I — Foundations

---

## Big Idea

Nature is lazy, but likes to be certain...

## Summary

Triangles are the only rigid polygon...

---

*Next: 1.07 — The Square Cannot Hold*
```

## Related Skills

| Skill | Relationship |
|-------|--------------|
| content-factory | Content rendering pipeline |
| alembic-migration | Database schema management |
| postgresql | Database patterns |
| pedagogy-improvement | Content quality evaluation |

**Family:** education (see [family_registry.md](../_shared/family_registry.md))

## Constraints

See: [constraints.md](../_shared/constraints.md)

Required: APPROVAL_REQUIRED

Summary:
- Educational content imports require validation before commit (APPROVAL_REQUIRED)
