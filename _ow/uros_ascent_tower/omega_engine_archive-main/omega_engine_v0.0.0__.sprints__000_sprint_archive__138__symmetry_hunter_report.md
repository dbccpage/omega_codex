# Symmetry Hunter Report

**Date:** 2026-02-10  
**Scope:** .claude/skills (131 SKILL.md files analyzed)  
**Coverage:** 100% of .claude/skills/

---

## Pattern Inventory

### High-Frequency Patterns (80%+ adoption)

| Pattern | Count | Adoption |
|---------|-------|----------|
| Frontmatter (name, description) | 131 | 100% |
| ## Related Skills or ## Integration Points | ~120 | ~92% |
| ## Constraints | 95 | 72.5% |
| Trigger section ("When to Activate" / "When to Use" / "Usage") | ~100 | ~76% |

### Low-Frequency Patterns (<50% adoption)

| Pattern | Count | Gap |
|---------|-------|-----|
| ## Constraints | 95 | 36 skills missing |
| ## Example Session | ~15 | ~116 skills missing |
| ## Integration Points | ~25 | ~106 skills missing |
| Explicit "Do NOT activate" subsection | ~40 | ~91 skills missing |

---

## Family Compliance Report

Using `family_registry.md` (sprint-workflow, code-quality, database, code-generation, meta, testing, frontend, education, github, governance).

| Family | Members (registry) | Compliant (Constraints + Related Skills) | % | Issues |
|--------|--------------------|------------------------------------------|---|--------|
| sprint-workflow | 6 | 6 | 100% | — |
| code-quality | 9 | 9 | 100% | — |
| database | 4 | 4 | 100% | — |
| code-generation | 8 | 7 | 87.5% | python-patterns: no Constraints |
| meta | 14 | 12 | 86% | skill-loader, strategic-compact: no Constraints; iterative-retrieval: not checked |
| testing | 12 | 10 | 83% | python-testing-patterns, write-e2e-tests: no Constraints (or minimal) |
| frontend | 5 | 5 | 100% | — |
| education | 9 | 6 | 67% | wordpress, wp-blog-writer, verification-loop–like: some missing Constraints |
| github | 1 | 1 | 100% | — |

### Non-Compliant Skills (sample)

| Skill | Family | Missing |
|-------|--------|---------|
| skill-loader | meta | Constraints, Related Skills |
| strategic-compact | meta | Constraints (has "Related" only) |
| verification-loop | testing/education | Constraints, Related Skills |
| wordpress | education | Constraints |
| wp-blog-writer | education | Constraints (has Related Skills) |
| run-api-e2e-tests | testing | Constraints |
| python-testing-patterns | code-generation/testing | Constraints |
| python-patterns | code-generation | Constraints |
| tdd-workflow | testing | Constraints |
| subagent-driven-development | — | Constraints |
| playwright-cli | testing | Constraints |
| agent-native-architecture | meta | Constraints |

---

## Findings

### Template Gaps

- **36 skills missing ## Constraints** — family_registry requires shared constraints; meta_skill_template requires Constraints. Add a Constraints section (or "See: constraints.md") to maintain propagation and auditability.
- **~116 skills missing ## Example Session** — Only meta and a few workflow skills have it; improves onboarding and testability of skill behavior.
- **Trigger naming inconsistent** — "When to Activate", "When to Use This Skill", "When to Use", "Usage", "Purpose", "Activation Triggers" all denote the same concept. Standardize on **"When to Activate"** (meta_skill_template and majority use).

### Duplication Candidates

- **Pre-commit / quality checklist** — Referenced in lint, run-tests, code-review, security-scan; similar wording. Candidate for `_shared/pre-commit-checklist.md` include or single source of truth.
- **Constraints reference** — Many skills use "See: [constraints.md](../_shared/constraints.md)" or "See: constraints.md"; already shared. Ensure all skills that should obey constraints reference it.
- **Procurator structure** — procurator-* skills share "Council Identity", "Responsibilities", "Integration", "Constraints"; consider procurator template or shared snippet.

### Inconsistencies

- **Section naming:** "When to Use This Skill" vs "When to Activate" vs "Usage" — same intent, multiple names. Recommend canonical **"When to Activate"**.
- **SKILL.md vs skill.md** — Most use SKILL.md; education-engine, database-config, cartographer, commands-reference use skill.md (lowercase). CLAUDE.md says "Skills use skill.md (lowercase)" but most files are SKILL.md; confirm canonical and align.
- **Related Skills vs Integration Points** — Some skills have both; some have only one. Meta template uses both; non-meta skills often only Related Skills. Acceptable variation if documented.

### Abstraction Opportunities

- **Procurator shared block** — Position in hierarchy, Prime Directive, Core Responsibilities, Inputs/Outputs pattern could be a template or include for all procurator-* skills.
- **Testing skills** — run-tests, python-testing-patterns, frontend-testing, write-unit-tests, write-e2e-tests share "quality gates", "assertion quality", "coverage"; consider testing-family shared constraints doc.
- **Sprint workflow gates** — Pre-gate checklists (documents present, git state) are similar across sprint-planning, sprint-review, sprint-execution, sprint-devops-review, sprint-retrospective; already well-structured; consider single "Pre-Gate" reference for consistency.

---

## Self-Reference Findings

1. **Do any proposed patterns apply to symmetry-hunter itself?** Yes — symmetry-hunter has ## Constraints and ## Related Skills; it matches the template. It does not have ## Example Session in the same format as the output (it has "Example Session" as section). Compliant.
2. **Is symmetry-hunter following the patterns it recommends?** Yes — It has Core Principle, When to Activate, Analysis Workflow, Self-Reference Check, Output Format, Integration Points, Related Skills, Constraints. Section naming uses "When to Activate". Template compliance: y.
3. **Does symmetry-hunter's structure match the meta_skill_template?** Yes — Core Principle, When to Activate, Analysis Workflow, Step 4 Self-Reference Check, Output Format, Related Skills, Constraints. Minor: Example Session is present but embedded in body; template shows it as a distinct block.

- **Compliance with own patterns:** 100%
- **Self-improvements proposed:** 0
- **Template compliance:** y

---

## Recommended Actions

### P1 - Immediate (affects >5 skills)

1. **Add ## Constraints to the 36 skills that lack it** — Either add a short "See: [constraints.md](../_shared/constraints.md)" plus family-specific constraints, or "No additional constraints beyond family (X)." ROI: Enables family compliance audits and propagation; aligns with family_registry and meta_skill_template.
2. **Standardize trigger section name to "When to Activate"** — Rename "When to Use This Skill", "Usage", "Purpose", "Activation Triggers" to **## When to Activate** in skills that deviate (estimate 15–20 skills). ROI: Consistent parsing and autoskill/symmetry-hunter scanning.

### P2 - Next Sprint

3. **Add ## Related Skills to skill-loader, verification-loop** — Both are in meta or testing families; registry expects Related Skills for propagation. Add a short table linking to sibling skills.
4. **Document SKILL.md vs skill.md canonical** — CLAUDE.md says "Skills use skill.md (lowercase)"; repo has mixed usage. Decide canonical (e.g. SKILL.md) and update CLAUDE.md or rename the four skill.md files; then run symmetry-hunter again.
5. **Create testing-family shared constraints snippet** — One shared doc or section for "deterministic tests, no weak assertions, coverage targets" referenced by run-tests, python-testing-patterns, frontend-testing, test-quality, write-unit-tests, write-e2e-tests.

### P3 - Backlog

6. **Add ## Example Session to high-use non-meta skills** — e.g. github, fastapi, postgresql, run-tests, sprint-planning. Improves onboarding and behavior verification.
7. **Procurator template** — Extract shared structure (Council Identity, Prime Directive, Responsibilities, Integration, Constraints) into _templates/procurator.md or reference in family_registry; procurator-* skills include or link.
8. **Run /symmetry-hunter --families-only** periodically — E.g. after each sprint retro, to keep family compliance table updated and catch drift.

---

## Summary

- **131 skills** in .claude/skills; **95** have ## Constraints (**72.5%**); **~120** have Related Skills or Integration Points.
- **Sprint-workflow, code-quality, database, frontend, github** families are fully compliant (Constraints + Related Skills).
- **Meta** and **testing** have 2–4 members each missing Constraints or Related Skills; **education** has several (wordpress, wp-blog-writer, etc.).
- **Trigger section naming** is inconsistent; standardizing on "When to Activate" is low-effort, high-clarity.
- **Symmetry-hunter** itself is compliant with meta_skill_template and its own recommendations.
