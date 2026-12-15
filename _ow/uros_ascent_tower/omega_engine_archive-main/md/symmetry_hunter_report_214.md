# Symmetry Hunter Report

**Date**: 2026-02-14
**Scope**: 37 skill directories, 74 skill files analyzed
**Coverage**: 100% of `.claude/skills/`

---

## Pattern Inventory

### High-Frequency Patterns (80%+ adoption)

| Pattern | Count | Adoption |
|---------|-------|----------|
| Frontmatter (`name`, `description`) | 74/74 | 100% |
| Constraints section | 74/74 | 100% |
| Related Skills section | 70/74 | 95% |
| Example Session | 68/74 | 92% |
| `<!-- sovereign-header -->` | 64/74 | 86% |
| `family_registry` reference | 60/74 | 81% |

### Low-Frequency Patterns (<50% adoption)

| Pattern | Count | Gap |
|---------|-------|-----|
| Integration Points section | 26/74 | 48 skills missing |
| Self-Reference Check | 10/74 | 64 skills missing |

---

## Findings

### F1: Integration Points — Template Gap (35% adoption)

Only 26 of 74 skill files have a formal `## Integration Points` section. This section documents how skills interact with each other and is critical for the agent delegation model.

**Affected families:** All non-meta families are underrepresented.

**Evidence:** Of the 10 skills with Self-Reference Check, all 10 also have Integration Points. The meta family has 100% coverage; sprint-workflow has ~50%; code-quality and code-generation are below 30%.

**Classification:** Template Gap (>5 skills missing same section)

### F2: Self-Reference Check — Near-Absent Outside Meta (14% adoption)

Only 10 skills implement the Self-Reference Check pattern. All 10 are in the meta family (autoskill, improve-autoskill, symmetry-hunter, review-skills) or are closely related to meta-tooling.

**Question:** Should Self-Reference Check be promoted to a universal requirement, or does it only apply to meta-family skills? The `constraints.md` lists `SELF_REFERENCE` as a constraint, but it's only required by meta-family skills.

**Classification:** Opportunity — evaluate whether promotion adds value or noise.

### F3: Sprint-Workflow Family — Missing Sovereign Headers

All 4 sprint-workflow skills (`sprint-planning`, `sprint-execution`, `sprint-review`, `sprint-retrospective`) are missing the `<!-- sovereign-header -->` block. At 86% ecosystem adoption, this is the largest family-level gap.

**Evidence:** 64/74 files have the header. The 10 missing include all 4 sprint-workflow skills plus 6 other skills.

**Classification:** Inconsistency — same concept (sovereign identity), different treatment across families.

### F4: sprint-planning Missing Prerequisites Section

`sprint-planning` lacks a `## Prerequisites` section that the other 3 sprint-workflow members have. This creates a gap: planners don't know what must be in place before kicking off a sprint.

**Classification:** Template Gap (family-specific)

### F5: Autoskill Size Outlier (1496 lines vs 276-400 siblings)

`autoskill/SKILL.md` is 1496 lines — roughly 4x larger than its meta-family siblings (`improve-autoskill`: 342, `symmetry-hunter`: 401, `review-skills`: ~276). This is the largest skill file in the ecosystem.

**Question:** Is this meaningful variation (autoskill genuinely needs more detail because it's the most complex skill) or accidental growth (accumulated sections that should be extracted)?

**Evidence:** Autoskill contains ~145 lines of signal type definitions, ~200 lines of metrics/milestones history, and ~300 lines of detailed examples. These could potentially be split into appendix files.

**Classification:** Opportunity — evaluate extraction vs. keeping monolithic.

### F6: review-skills Non-Compliant with Meta Family Standards

`review-skills` is missing:
- Constraints section (shared: present but minimal)
- Self-Reference Check (absent)
- Core Principle block (absent)

All other meta-family members have these sections. This is the only non-compliant member of the meta family.

**Classification:** Inconsistency — family member not meeting family standards.

### F7: Self-Reference Check Format Inconsistency

The 10 skills implementing Self-Reference Check use 3 different formats:
1. **3-question y/n checklist** (autoskill, improve-autoskill, symmetry-hunter) — canonical
2. **Narrative section** (review-skills) — no structured questions
3. **Inline mention** (other skills) — referenced but not formalized

**Classification:** Inconsistency — should standardize on the 3-question y/n format.

---

## Family Compliance Report

| Family | Members | Compliant | % | Issues |
|--------|---------|-----------|---|--------|
| meta | 4 | 3 | 75% | review-skills missing Core Principle, Self-Reference Check |
| sprint-workflow | 4 | 0 | 0% | All 4 missing sovereign-header; sprint-planning missing Prerequisites |
| code-quality | 4 | 4 | 100% | — |
| code-generation | 4 | 3 | 75% | 1 skill missing Integration Points |
| database | 3 | 3 | 100% | — |
| github | 2 | 2 | 100% | — |

### Non-Compliant Skills

| Skill | Family | Missing |
|-------|--------|---------|
| review-skills | meta | Core Principle, Self-Reference Check |
| sprint-planning | sprint-workflow | sovereign-header, Prerequisites |
| sprint-execution | sprint-workflow | sovereign-header |
| sprint-review | sprint-workflow | sovereign-header |
| sprint-retrospective | sprint-workflow | sovereign-header |

---

## Self-Reference Check

1. **Do any proposed patterns apply to symmetry-hunter itself?** No — symmetry-hunter has all recommended sections (Constraints, Integration Points, Self-Reference Check, Related Skills, Example Session, sovereign-header, Core Principle, frontmatter).

2. **Is symmetry-hunter following the patterns it recommends?** Yes — 100% compliance with all high-frequency patterns.

3. **Does symmetry-hunter's structure match the meta_skill_template?** Yes — all required sections present.

**Compliance with own patterns:** 100%
**Self-improvements proposed:** 0
**Template compliance:** Yes

---

## Recommended Actions

### P1 - Immediate (affects >5 skills)

1. **Add sovereign-header to all 4 sprint-workflow skills**
   - Affected: sprint-planning, sprint-execution, sprint-review, sprint-retrospective
   - ROI: Brings sprint-workflow family from 0% to 100% header compliance; closes largest family-level gap
   - Effort: Copy template block, assign appropriate UROS mapping and tier

2. **Add Prerequisites section to sprint-planning**
   - Affected: sprint-planning
   - ROI: Eliminates the only structural gap within sprint-workflow family (after headers fixed)
   - Effort: Document what must exist before sprint planning begins

### P2 - Next Sprint

3. **Bring review-skills into meta family compliance**
   - Add Core Principle block
   - Add formal Self-Reference Check (3-question y/n format)
   - ROI: Meta family goes from 75% to 100% compliance

4. **Standardize Self-Reference Check format**
   - Canonical format: 3-question y/n checklist (as used by autoskill, improve-autoskill, symmetry-hunter)
   - Apply to all 10 skills currently implementing it
   - ROI: Consistent format enables automated compliance checking

5. **Evaluate Integration Points gap (48 skills missing)**
   - Decision: Is Integration Points required for all skills, or only for skills that interact with others?
   - If required: Create template section and add to 48 skills
   - If optional: Document the policy in constraints.md

### P3 - Backlog

6. **Evaluate autoskill size reduction**
   - Consider extracting signal type definitions to appendix file
   - Consider extracting milestones/history to separate tracking file
   - Decision depends on whether monolithic structure aids or hinders LLM skill loading

7. **Evaluate Self-Reference Check promotion**
   - Currently meta-only (14% adoption)
   - Should it be required for all skills, or just meta-family?
   - If promoted: massive effort (64 skills) — defer unless automated

---

## Summary

The skill ecosystem is structurally healthy at the top level — 100% Constraints and Frontmatter coverage is strong. The main gaps are:

1. **Sprint-workflow family** is the most structurally behind (0% sovereign-header compliance)
2. **Integration Points** at 35% is the largest ecosystem-wide gap, but may be intentionally optional
3. **Self-Reference Check** at 14% is concentrated in meta-family by design
4. **review-skills** is the only non-compliant meta-family member
5. **autoskill** size (1496 lines) is an outlier worth monitoring but not necessarily a problem

**Key principle applied:** Preserved meaningful variation (Self-Reference Check is meta-specific) while flagging accidental variation (sprint-workflow missing headers, review-skills missing sections).
