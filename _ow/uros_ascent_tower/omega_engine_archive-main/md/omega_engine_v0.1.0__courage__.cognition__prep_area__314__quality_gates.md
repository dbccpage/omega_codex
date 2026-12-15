--- yaml
title: quality_gates
file_name: quality_gates.md
file_location: .sprints/314/
status: Coal
invariance_level: Tier 11
logic_system: Quality Enforcement
substrate: Markdown
version: 1
---

# Sprint 314 Quality Gates

## Gate Definitions

| Gate | Threshold | Applies To | Status |
|------|-----------|------------|--------|
| Pattern validation | First physics extension reviewed before continuing | STORY-314-001 | Pending |
| New skill template | CS skill reviewed as canonical template before remaining 4 | STORY-314-003 | Pending |
| Oracle routing | Test routing for all 13+ domains | STORY-314-008-A | Pending |
| Integration | Phase 0i tested in tower workflow | STORY-314-008-B | Pending |
| Sovereign YAML header | All new/modified skills have valid headers | All stories | Pending |
| Constraints section | Every skill has constraints section | All new skills | Pending |
| Related skills | Every skill has related skills section | All new skills | Pending |
| No broken invocations | Grep for meta-10-fsp references after retirement | STORY-314-008-C | Pending |

## Verification Checklist

- [ ] Each new skill follows canonical pattern (invocation, domains, checks, lexicon, pitfalls)
- [ ] `/physics` 6 new domains each have 5-7 verification checks
- [ ] `/mathematics` 7 new domains each have 5-7 verification checks
- [ ] CS skill serves as reusable template for remaining 4 skills
- [ ] Oracle routing table covers all 13+ domains
- [ ] Phase 0i correctly blocks on domain FAIL verdict
- [ ] Oracle routes multi-domain queries to multiple skills
- [ ] No broken skill invocations after meta-10-fsp retirement
- [ ] All references to meta-10-fsp updated to domain-oracle

## Sprint Type Classification

**Sprint type:** Skill/documentation sprint (no Rust code, no database migrations, no security-critical changes)

**Applicable gates:**
- Markdown structure validation
- Skill pattern consistency
- Reference integrity (grep verification)

**Not applicable:**
- Ruff lint (no Python code)
- mypy (no Python code)
- pytest (no test code)
- cargo check (no Rust code)
- Security scan (no backend changes)
- Coverage threshold (no executable code)
