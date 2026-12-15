--- yaml
title: sprint_workflow_compliance
file_name: sprint_workflow_compliance.md
file_location: ~/anomalon/anomalon_kernel/domain/skills/_shared/checklists/sprint_workflow_compliance.md
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Markdown
---

# Sprint Workflow Compliance Checklist

**Source:** Sprint 061 Retrospective, Sprint 061-0 Cleanup (STORY-061-0-001)
**Version:** 1.0
**Date:** 2026-01-30

## Overview

This checklist ensures every sprint (primary and cleanup) follows the complete workflow.

**The workflow MUST be:**

```
/sprint-planning → /sprint-review → /sprint-execution → /sprint-retrospective
```

**No exceptions.** Cleanup sprints (N-0 pattern) require the same rigor as primary sprints.

---

## Phase 1: Planning (`/sprint-planning`)

### Required Artifacts

| Artifact | Path | Status |
|----------|------|--------|
| Sprint folder | `.anomalon/sprints/{N}/` | Required |
| Planning documents dir | `.anomalon/sprints/{N}/0_planning_documents/` | Required |
| Issues dir | `.anomalon/sprints/{N}/1_issues/` | Required |
| Sprint plan | `.anomalon/sprints/{N}/sprint_{N}_plan.md` | Required |
| Kickoff document | `.anomalon/sprints/{N}/kickoff.md` | Required |
| Quality gates | `.anomalon/sprints/{N}/quality_gates.md` | Required |
| Backlog | `.anomalon/sprints/{N}/backlog.md` | Optional (ooutwire input) |

### Pre-Flight Checks

- [ ] PostgreSQL available on port 5432
- [ ] Alembic available (`py -3.12 -m alembic --version`)
- [ ] Git branch matches sprint number
- [ ] Working directory clean (recommended)

### Completion Criteria

- [ ] All required artifacts created
- [ ] Stories use user story format
- [ ] Acceptance criteria defined per story
- [ ] Point estimates assigned
- [ ] Quality gates are measurable

---

## Phase 2: Review (`/sprint-review`)

### Required Artifacts

| Artifact | Path | Status |
|----------|------|--------|
| Review document | `.anomalon/sprints/{N}/review.md` | Required |

### Review Checklist

- [ ] Product Owner reviewed and approved
- [ ] Blackrod quality review passed
- [ ] Scrum Master capacity check passed
- [ ] Review status is APPROVED

### Gate

**BLOCKING:** Sprint execution CANNOT begin without `review.md` containing APPROVED status.

---

## Phase 3: Execution (`/sprint-execution`)

### Pre-Execution Gate

```bash
# This check is MANDATORY before any story work begins
test -f .anomalon/sprints/{N}/review.md && grep -q "APPROVED" .anomalon/sprints/{N}/review.md
```

### Execution Checklist

- [ ] Pre-execution gate passed
- [ ] Database migrations checked (`alembic current`, `alembic heads`)
- [ ] Stories executed in dependency order
- [ ] Quality gates validated per story
- [ ] All acceptance criteria verified

### Completion Criteria

- [ ] All stories in DONE state
- [ ] All quality gates passed
- [ ] Tests passing

---

## Phase 4: Retrospective (`/sprint-retrospective`)

### Required Artifacts

| Artifact | Path | Status |
|----------|------|--------|
| Retrospective | `.anomalon/sprints/{N}/retrospective.md` | Required |
| Completion doc | `.anomalon/sprints/{N}/completion.md` | Required |

### Retrospective Checklist

- [ ] Sprint metrics documented
- [ ] "What went well" captured
- [ ] "What could improve" captured
- [ ] Action items assigned owners
- [ ] Cleanup sprint created if action items exist

### Mandatory Steps

1. **Create cleanup sprint if action items exist** (Step 6.5)
   - Create `.anomalon/sprints/{N}-0/` directory
   - Write sprint plan with stories for each action item
   - Direct user to run full workflow on cleanup sprint

2. **Capture technical debt** (Step 6.6)
   - Document in retrospective
   - Include in next sprint plan

3. **Run meta-learning** (Step 9.5)
   - Execute `/improve-autoskill` or `/autoskill`

---

## Cleanup Sprints (N-0 Pattern)

**CRITICAL:** Cleanup sprints are NOT shortcuts. They require the FULL workflow.

### Why?

Cleanup sprints address:

- Retrospective action items
- Technical debt
- Process improvements

These deserve the same rigor as primary sprints.

### Workflow

```
/sprint-planning {N}-0 → /sprint-review {N}-0 → /sprint-execution {N}-0 → /sprint-retrospective {N}-0
```

### Violation Handling

Skipping any phase triggers Blackrod escalation.

---

## Skill Integration

The following skills enforce this workflow automatically:

| Skill | Enforcement |
|-------|-------------|
| `sprint-review` | Auto-triggers `/sprint-execution` after APPROVED; `/sprint-retrospective` remains a separate phase |
| `sprint-retrospective` | Directs to full workflow for cleanup sprints |
| `sprint-planning` | Documents cleanup sprint workflow requirements |
| `sprint-execution` | Blocks without review.md APPROVED status |

---

## Audit Trail

Sprint compliance can be verified via:

```bash
# Check all required artifacts exist
for phase in "sprint_*_plan.md" "kickoff.md" "quality_gates.md" "review.md" "retrospective.md"; do
  test -f ".anomalon/sprints/{N}/$phase" && echo "PASS: $phase" || echo "FAIL: $phase"
done
```

---

**Source:** Sprint 061 learning - "WE NEED TO REVIEW THESE SPRINTS THE SAME WAY EVERY TIME"
