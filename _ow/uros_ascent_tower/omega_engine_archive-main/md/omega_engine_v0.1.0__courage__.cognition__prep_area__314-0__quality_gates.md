# Sprint 314-0 Quality Gates

## Gate Definitions

| Gate | Threshold | Applies To | Status |
|------|-----------|------------|--------|
| Planning doc enforcement clear | Step 11 in sprint-planning has templates + gate check | STORY-314-0-001 | Pending |
| Agent retirement policy complete | Policy covers deprecation, removal, grace period, references | STORY-314-0-002 | Pending |
| Granularity criteria documented | Evaluation table with disposition for all 7 skills | STORY-314-0-003 | Pending |
| Dry-run mode documented | 3+ test case examples, output format, invocation syntax | STORY-314-0-004 | Pending |
| No broken references | All modified files internally consistent | All stories | Pending |

## Verification Checklist

- [ ] sprint-planning SKILL.md has explicit document creation step with templates
- [ ] Agent retirement policy has clear lifecycle stages (active -> deprecated -> archived -> removed)
- [ ] Domain granularity evaluation references actual line counts and domain counts
- [ ] Dry-run examples are consistent with domain oracle routing table
- [ ] No broken references in any modified skill files

## Sprint Type Classification

**Sprint type:** Skill/documentation cleanup sprint (no executable code)

**Applicable gates:**
- Markdown structure validation
- Skill pattern consistency
- Reference integrity

**Not applicable:**
- Ruff lint (no Python code)
- mypy (no Python code)
- pytest (no test code)
- cargo check (no Rust code)
- Security scan (no backend changes)
- Coverage threshold (no executable code)
