# Sprint 111 Kickoff

**Date:** 2026-02-05
**Theme:** GitHub Consolidation -- "The Master GitHub Guru"
**Branch:** sprint-112 (combined with Sprint 112 work)
**Status:** BACKFILLED (retroactive documentation)

---

## Sprint Context

Sprint 111 consolidates all GitHub/git operations under a unified skill and agent:
- `github` skill v2.0.0 (absorbs `commit` skill)
- `github-mgr` agent v9 (supersedes `master-github-manager`)

## Source Materials

- `.anomalon/sprints/111/ooutwire_backlog.md` -- O1: GitHub Consolidation
- `.anomalon/sprints/111/github-manager/playbooks.md` -- Recovery playbooks from Sprint 101
- `.anomalon/sprints/111/github-manager/SKILL.md` -- Draft skill content
- `.anomalon/sprints/111/git_discipline.md` -- Git discipline policy document

## Team

| Role | Agent | Responsibility |
|------|-------|---------------|
| Developer | developers_dev | Implementation (STORY-111-001 through 006) |
| QA | qa_dev | Integration testing (STORY-111-007) |
| Enforcer | blackrod | Quality gates |

## Execution Plan

1. Merge commit skill into github skill (STORY-111-001)
2. Integrate playbooks (STORY-111-002)
3. Policy and versioning (STORY-111-003)
4. Agent cleanup (STORY-111-004)
5. Path audit (STORY-111-005)
6. Windows enhancements (STORY-111-006)
7. Integration testing (STORY-111-007)

## Risks

| Risk | Mitigation |
|------|------------|
| Deprecating commit skill breaks existing workflows | Redirect in commit/SKILL.md points to github skill |
| Path references break after rename | Comprehensive audit in STORY-111-005 |

---

**BACKFILL NOTE:** Created retroactively. Sprint 111 did not have a formal kickoff.
