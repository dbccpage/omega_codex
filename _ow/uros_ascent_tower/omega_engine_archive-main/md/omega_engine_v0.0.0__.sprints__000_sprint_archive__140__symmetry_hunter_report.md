# Symmetry Hunter Report

**Date:** 2026-02-10  
**Scope:** 127 skills analyzed (`.claude/skills/` skill directories only; excludes `_shared`, `_templates`)  
**Coverage:** 100% of skill ecosystem in `.claude/skills/`

---

## Pattern Inventory

### High-Frequency Patterns (80%+ adoption)

| Pattern | Count | Adoption |
|---------|-------|----------|
| ## Constraints | 98 | 77% |
| ## Related Skills (or Related skills) | 77 | 61% |

**Note:** No single section reaches 80% adoption. "Constraints" is the closest at 77%. Family registry and meta template expect Constraints + Related Skills for family compliance.

### Medium-Frequency Patterns (50–80%)

| Pattern | Count | Adoption |
|---------|-------|----------|
| ## When to Activate | 57 | 45% |
| ## Related Skills | 77 | 61% |

### Low-Frequency Patterns (<50% adoption)

| Pattern | Count | Gap |
|---------|-------|-----|
| ## Example Session | 12 | 115 skills missing |
| ## Integration Points | 4 | 123 skills missing |
| ## When to Activate | 57 | 70 skills missing |

---

## Findings

### Template Gaps

1. **Constraints section missing in 29 skills** — Affects family compliance (family_registry requires shared constraints). Many procurator-* skills have Constraints; the gap is concentrated in older or compact skills (e.g. physics, mathematics, narrative-denoising, manim-composer, run-api-e2e-tests, write-e2e-tests, e2e-test-loop, frontend-testing, react, refactor, incident-management, security-scan, student-learning, frontend-design, frontend-code-review, and others that have Constraints per grep—recount: 98 have it, so 29 missing).
2. **Related Skills section missing in ~50 skills** — Procurator singles (e.g. procurator-zet, procurator-tim) and several domain skills have "Related skills" only in the umbrella `procurators` SKILL; individual procurator-* SKILLs often have a short Related Skills table. So 77 have the section; 50 do not. Affects propagation and discoverability.
3. **Example Session present in only 12 skills** — test-quality, run-tests, postgresql, github, fastapi, code-review, sprint-review, debug, lint, subagent-driven-development, improve-autoskill, symmetry-hunter, cartographer. Meta template recommends it for meta-skills; non-meta skills rarely have it.
4. **Integration Points present in only 4 skills** — learnings-researcher, improve-autoskill, symmetry-hunter, cartographer. Valuable for meta and workflow skills; could be optional for domain-only skills.

### Duplication Candidates

1. **OWASP / security references** — Appear in `security-scan`, `vulnerability-management`, `_shared/constraints.md`, `_shared/checklists/security_checklist.md`. Candidate: single shared "Security reference" include or link from constraints.md.
2. **Pre-commit / code quality checklist** — Referenced in `lint`, `github`, `_shared/checklists/code_quality_checklist.md`, `family_registry.md` (code-quality family). Pre-commit checklist content is already centralized; skills could reference the shared checklist consistently.
3. **"Triggers" or "When to Activate"** — Same concept: when to invoke the skill. Most use "When to Activate"; wordpress also has "Triggers". Standardize on "When to Activate" (canonical per meta template and majority).

### Inconsistencies

1. **Section naming: "Commands" vs "Quick Commands"** — Same concept, two names.  
   - **## Commands:** playwright-cli, interface-design, coding-tutor (3).  
   - **## Quick Commands:** review-skills, lint, review-agents, pedagogy-improvement, frontend-testing (references) (4+).  
   **Recommendation:** Standardize on "## Quick Commands" for slash/command-heavy skills; "## Commands" for CLI/subcommand docs. Document in skill_family_template or meta template.
2. **"Related Skills" vs "Related skills"** — Procurators uses "Related skills" (lowercase s). All others use "Related Skills". Standardize on "## Related Skills" for grep/automation.
3. **Skill file naming: SKILL.md vs skill.md** — CLAUDE.md states "Skills use skill.md (lowercase)". In practice, 123 skills use `SKILL.md` and 4 use `skill.md`: commands-reference, database-config, education-engine, cartographer. Either rename the 4 to SKILL.md for consistency, or document that both are allowed and ensure tooling (autoskill, symmetry-hunter inventory) scans both.

### Abstraction Opportunities

1. **Shared "Pre-commit / quality gate" block** — code-quality family could reference `_shared/checklists/code_quality_checklist.md` in a single sentence so propagation is one place.
2. **OWASP reference** — One short include or link in `_shared/constraints.md` or a small `_shared/security_refs.md`, referenced by security-scan and vulnerability-management.
3. **Family compliance checklist** — family_registry already defines "Shared Constraints" and "Related Skills"; symmetry-hunter --families-only could output a machine-readable checklist (e.g. "Constraints present", "Related Skills present") for each member.

---

## Self-Reference Findings

1. **Do any proposed patterns apply to symmetry-hunter itself?**  
   **Yes.** (1) Symmetry-hunter’s inventory step says "Scan `.claude/skills/*/SKILL.md`"; 4 skills use `skill.md`. The scan should include both `SKILL.md` and `skill.md` (or document that only SKILL.md is counted and 4 skills are out of scope). (2) Symmetry-hunter uses "## Related Skills" and "## Constraints" and has Example Session and Integration Points—so it follows the patterns it recommends.

2. **Is symmetry-hunter following the patterns it recommends?**  
   **Yes.** It has: Core Principle, When to Activate, Analysis Workflow (with Step 4 Self-Reference Check), Output Format, Integration Points, Related Skills, Constraints, Example Session. Template compliance: high.

3. **Does symmetry-hunter's structure match the meta_skill_template?**  
   **Yes.** Meta template requires: When to Activate, Self-Reference Check (in workflow), Output Format (with Self-Reference Findings), Integration Points, Constraints, Example Session. All present. Minor self-modification: update Step 1 inventory to "Scan `.claude/skills/*/SKILL.md` and `.claude/skills/*/skill.md`" so the 4 lowercase skill.md skills are included in counts.

**Self-modification proposal:**  
- In **Step 1: Inventory Skills**, change the scan instruction to include both `SKILL.md` and `skill.md` (e.g. "Scan `.claude/skills/*/SKILL.md` and `.claude/skills/*/skill.md`") so adoption percentages and gaps are computed over all 127 skills.

---

## Recommended Actions

### P1 – Immediate (affects >5 skills or automation)

1. **Standardize trigger section name** — Use "When to Activate" everywhere; rename any "When to Use" or duplicate "Triggers" sections to "When to Activate" where they mean the same. ROI: consistent grep and autoskill triggers.
2. **Standardize "Related Skills"** — Use "## Related Skills" (capital S) in all skills; fix procurators if it uses "Related skills". ROI: family compliance checks and propagation.
3. **Document skill filename policy** — In CLAUDE.md or `_shared/README.md`, state whether both `SKILL.md` and `skill.md` are supported; if only one, list the 4 outliers for migration. ROI: clear inventory and tooling behavior.

### P2 – Next Sprint

4. **Add Constraints section to the 29 skills missing it** — Prioritize skills in families (sprint-workflow, code-quality, database, testing, meta) so family_registry compliance improves. Use `_shared/constraints.md` and family_registry Shared Constraints as source.
5. **Add Related Skills section to skills missing it** — Start with meta family and sprint-workflow; link to family_registry and related skill names.
6. **Standardize "Quick Commands" vs "Commands"** — Decide canonical: "Quick Commands" for project slash commands, "Commands" for CLI/subcommand reference; document in workflow_skill_template or skill_family_template and apply to the 7 skills that have either section.
7. **Update symmetry-hunter Step 1** — Include `skill.md` in inventory scan so counts and gaps cover all 127 skills.

### P3 – Backlog

8. **Extract OWASP/security reference** — Create `_shared/security_refs.md` (or add to constraints.md) and have security-scan, vulnerability-management reference it.
9. **Add Example Session to high-traffic non-meta skills** — e.g. run-tests, lint, github already have; consider postgresql, fastapi, code-review as pattern for others.
10. **Family compliance automation** — Run `/symmetry-hunter --families-only` and persist Family Compliance Report; add to sprint retro or review-skills so missing Constraints/Related Skills per family are tracked.

---

## Summary

- **Structural symmetry:** Constraints at 77%, Related Skills at 61%. No section at 80%+. Raising Constraints and Related Skills adoption (and standardizing their names) will improve family compliance and propagation.
- **Naming inconsistencies:** "Commands" vs "Quick Commands", "Related skills" vs "Related Skills", and SKILL.md vs skill.md should be standardized or explicitly documented.
- **Duplication:** OWASP and pre-commit content are good candidates for shared includes; scope is small (2–4 skills each).
- **Self-reference:** Symmetry-hunter complies with its own patterns and the meta template; the only proposed self-change is to include `skill.md` in the Step 1 inventory scan.

**Approval:** Per APPROVAL_REQUIRED constraint, no skills were edited. Apply P1–P3 with explicit user approval.
