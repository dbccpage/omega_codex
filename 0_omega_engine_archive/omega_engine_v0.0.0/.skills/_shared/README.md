--- yaml
title: _shared_readme
file_name: README.md
file_location: ~/anomalon/anomalon_kernel/.skills/_shared/README.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Shared Components for Skills

This directory contains reusable components that skills can reference.

## Usage

In your `SKILL.md` frontmatter, reference shared components:

```yaml
---
name: my-skill
description: ...
shared_refs:
  - _shared/constraints.md
  - _shared/faculty_base.md
---
```

## Available Components

### [constraints.md](constraints.md)
Reusable constraint definitions (APPROVAL_REQUIRED, NO_DELETE, etc.)

### [faculty_base.md](faculty_base.md)
Base template for faculty/consolidated agents with specialties

### [output_formats.md](output_formats.md)
Standard output format templates

## Design Philosophy

Following Claude Code's paradigm:
- `_shared/` = Reusable components (constraints, base templates)
- `_templates/` = Scaffolding templates for creating new skills
- Individual skills reference shared components via `shared_refs`
