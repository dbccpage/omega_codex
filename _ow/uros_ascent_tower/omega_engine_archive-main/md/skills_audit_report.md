--- yaml
title: skills_audit_report
file_name: skills_audit_report.md
file_location: ~/anomalon/anomalon_kernel/.skills/review-skills/skills_audit_report.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Skills Audit Report — 2026-02-08

**Scope:** `.claude/skills/` (Claude Code skills).  
**Target:** ~30 skills (per review-skills).  
**Constraints:** APPROVAL_REQUIRED, EVIDENCE_BASED — no deletions without explicit approval.

---

## Summary

| Metric | Count |
|--------|--------|
| **Total skills** | 98 |
| **Target** | ~30 |
| **Over by** | 68 |
| **With valid YAML (name + description)** | 98 |
| **Missing YAML front matter** | 0 *(fixed: commands-reference, database-config, education-engine)* |
| **Recommend KEEP (core + project)** | 32 |
| **Evaluate** | 18 |
| **Archive/delete candidates** | 48 |

---

## Skills that lacked YAML front matter (FIXED)

The following were updated to start with `---`, `name:`, and `description:` per Anthropic/MCP:

- **commands-reference**, **database-config**, **education-engine** — YAML added.

All 98 skills now have valid YAML front matter.

---

## Categorization

### Core (KEEP — high value)

- code-review, debug, lint, run-tests, github  
- *(commit, handoff listed in skill but not present under .claude/skills — may live in .anomalon only or be missing)*

### Project-specific (KEEP — Anomalon)

- alembic-migration, fastapi, postgresql, react, ci-cd, python-architect, async-patterns  
- redesign-golden-agent, blackrod, blackrod-followthrough  
- sprint-planning, sprint-review, sprint-execution, sprint-retrospective, sprint-devops-review  
- incident-management, vulnerability-management  
- api-design-principles, architecture-decision-records, docker-service-containers  
- e2e-test-loop, run-api-e2e-tests, security-scan  
- review-skills, review-agents, skill-loader, skill-compressor  
- database-config, commands-reference, education-engine

### Evaluate (potentially useful)

- architecture-governance, ppandt-calibration, delivery-health-audit  
- frontend-design, frontend-code-review, frontend-testing  
- pedagogy-improvement, test-quality, tdd-workflow, verification-loop  
- refactor, systematic-debugging  
- wordpress, wp-blog-writer, latex-rendering  
- manim, manim-composer (if educational video / math animation is in scope)  
- write-e2e-tests, write-unit-tests *(note: write-unit-tests description references "tldraw SDK" — likely copy-paste; confirm if Anomalon-specific)*

### Archive/delete candidates (consolidate or remove)

**Procurator council skills (12)** — narrow triggers; consider keeping 1–2 (e.g. procurator-cc, procurator-sadc) and loading others from MCP when needed:

- procurator-ac, procurator-cc, procurator-dc, procurator-ec, procurator-erc, procurator-gc, procurator-kc, procurator-lc, procurator-pc, procurator-sadc, procurator-tc, procurator-uc

**Governance / meta (can merge or drop if unused):**

- agent-native-architecture, cc-chair, consequence-design, council-peer-review, cross-council-symmetry  
- decision-log-and-followthrough, exec-questions, iterative-retrieval  
- symmetry-hunter, strategic-compact, triad-inquiry  

**Domain / content (likely unused unless actively used):**

- anti-bullshit-audit, epistemic-audit, narrative-denoising  
- mathematics, physics, computation  
- magic-gap-measurement, presentation-monetizer  
- coding-tutor, learnings-researcher, student-learning  
- interface-design, tailwind-design-system  
- pydantic-models, sqlalchemy-orm, python-patterns, python-testing-patterns  

**Media / tooling (e.g. Manim, Playwright — keep only if in use):**

- manim, manim-composer, playwright-cli  

**Other:**

- cartographer (keep if ecosystem mapping is used)  
- improve-autoskill, subagent-driven-development (keep if autoskill/subagent workflows are used)

---

## Actions required

### High priority

1. ~~**Add YAML front matter** to commands-reference, database-config, education-engine~~ — **Done.**
2. **Confirm scope of write-unit-tests and write-e2e-tests** — fix description if they are for Anomalon, not tldraw.

### Before any delete

- Get **explicit approval** for each skill (or batch) to archive/delete.  
- Prefer **consolidation** (e.g. procurator-* → one “procurator” skill that points to MCP or a single reference) over mass delete where it preserves value.

### Suggested next steps

1. Fix the 3 skills missing YAML.  
2. Decide which procurator-* and governance/meta skills to keep vs. remove (or consolidate).  
3. Remove or consolidate the 48 archive candidates in batches, with approval per batch.

---

## Quick reference — skill count by category

- **Keep (core + project):** ~32  
- **Evaluate:** ~18  
- **Archive candidates:** ~48  
- **Total:** 98 → target ~30 after cleanup and consolidation.
