--- yaml
title: constraints
file_name: constraints.md
file_location: ~/anomalon/anomalon_kernel/domain/skills/_shared/constraints.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Skill Constraints Catalog

Reusable constraints that skills can reference by ID. This enables:

- Consistent constraint language across skills
- Easier constraint analysis
- Reduced duplication

## How to Use

In your SKILL.md, reference constraints:

```markdown
## Constraints

Required: APPROVAL_REQUIRED, NO_DELETE, PRESERVE_STRUCTURE
Optional: ADDITIVE_CHANGES
```

Or for full constraint text, include this file.

---

## Core Constraints

### APPROVAL_REQUIRED

**Text**: Wait for explicit user approval before making any changes.
**Applies to**: Skills that edit files, make commits, or modify system state.

### NO_DELETE

**Text**: Never delete existing content without explicit instruction.
**Applies to**: Refactoring skills, autoskill, any skill that modifies files.

### PRESERVE_STRUCTURE

**Text**: Preserve existing file structure and formatting tone.
**Applies to**: Skills that edit existing files.

### ADDITIVE_CHANGES

**Text**: Prefer additive changes over rewrites. One concept per change for easy revert.
**Applies to**: autoskill, any skill that proposes modifications.

---

## Analysis Constraints

### EVIDENCE_BASED

**Text**: All proposals must cite specific evidence (files, patterns, metrics).
**Applies to**: Meta-skills, review skills, analysis skills.

### MIN_SPECIMENS

**Text**: Never propose abstractions from fewer than 3 specimens.
**Applies to**: symmetry-hunter, pattern detection skills.

### PRESERVE_VARIATION

**Text**: Not all differences are accidents. Preserve meaningful domain-specific variations.
**Applies to**: symmetry-hunter, refactoring skills.

---

## Meta-Skill Constraints

### SELF_REFERENCE

**Text**: Always check if findings apply to the skill itself. Include self-modification proposals when applicable.
**Applies to**: All meta-skills (autoskill, improve-autoskill, symmetry-hunter).

### ROI_FOCUSED

**Text**: Abstractions must reduce total complexity, not just move it. Estimate ROI before proposing.
**Applies to**: symmetry-hunter, abstraction proposals.

---

## Code Modification Constraints

### NO_HARDCODED_SECRETS

**Text**: Never commit secrets, tokens, passwords, or API keys.
**Applies to**: All skills that write code.

### MAINTAIN_TESTS

**Text**: When modifying code, ensure tests still pass. Add tests for new functionality.
**Applies to**: debug, refactor, any implementation skill.

### SECURITY_FIRST

**Text**: Review security implications before making changes. Do not introduce OWASP vulnerabilities.
**Applies to**: All code-modifying skills.

---

## Git Constraints

### NO_FORCE_PUSH

**Text**: Never force push to main/master. Warn user if requested.
**Applies to**: commit, github.

### DESCRIPTIVE_COMMITS

**Text**: Commit messages must describe the "why", not just the "what".
**Applies to**: commit.

### NO_AMEND_PUSHED

**Text**: Never amend commits that have been pushed to remote.
**Applies to**: commit.

---

## Constraint Combinations

Common constraint sets for skill types:

### File-Editing Skills

```
APPROVAL_REQUIRED, NO_DELETE, PRESERVE_STRUCTURE, ADDITIVE_CHANGES
```

### Meta-Skills

```
APPROVAL_REQUIRED, EVIDENCE_BASED, SELF_REFERENCE, ROI_FOCUSED
```

### Code Implementation Skills

```
NO_HARDCODED_SECRETS, MAINTAIN_TESTS, SECURITY_FIRST
```

### Git Skills

```
NO_FORCE_PUSH, DESCRIPTIVE_COMMITS, NO_AMEND_PUSHED
```

---

## Path Conventions

### CANONICAL_PATHS

**Text**: All sprint artifacts live under `.anomalon/sprints/`, not `sdlc/sprints/`. The `sdlc/` directory is deprecated. Use `.anomalon/` for all agent, skill, sprint, and prompt paths. Double-nested paths (`sdlc/agents/agents/`, `sdlc/skills/skills/`) were flattened to `.anomalon/agents/` and `.anomalon/skills/`.
**Applies to**: All sprint-workflow skills, any skill referencing filesystem paths.

**Source:** Sprint 112 -- 18 files fixed for stale sdlc/ paths (2026-02-05)

---

## Adding New Constraints

When adding a constraint:

1. Give it a SCREAMING_CASE ID
2. Provide one-sentence **Text**
3. List which skill types it **Applies to**
4. Add to appropriate section
5. Update relevant constraint combinations

## Constraint Usage Tracking

To track which skills use which constraints:

```bash
grep -r "APPROVAL_REQUIRED\|NO_DELETE\|PRESERVE_STRUCTURE" .claude/skills/*/SKILL.md
```

This helps identify:

- Underutilized constraints
- Skills missing important constraints
- Patterns in constraint usage
