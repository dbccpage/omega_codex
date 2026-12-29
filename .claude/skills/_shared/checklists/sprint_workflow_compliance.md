---
kind: checklist
authority_effect: None
status: live
owner: techne-council
---
# Sprint Workflow Compliance Checklist

Canonical sprint directory: `omega_engine_ppo/plans/sprints/{NNN}/`.
Full gate law: [sprint_gates.md](../sprint_gates.md#hard-gates).

## Lifecycle Order

```text
/techne-sprint-planning {NNN}
  -> /techne-sprint-planning-review {NNN}
  -> /techne-sprint-execution {NNN}
  -> /techne-sprint-devops-review {NNN}
  -> /techne-sprint-retrospective {NNN}
  -> /techne-sprint-vp-briefing {NNN}
```

## Phase Gates (Verified via `sprint_gate_verifier`)

### 1. Planning (`/techne-sprint-planning`)

- [ ] Pre-gate: confirmed sprint not already committed on `main`
- [ ] Created `0_planning_documents/discovery.md`, `1_issues/`, `evidence/`, `kickoff.md`, `quality_gates.md`, `sprint_{NNN}_plan.md`
- [ ] Capacity `<= 20` pts target (`<= 30` pts hard max); Sprint Type selected
- [ ] Every code story names a test file, test tier, negative control, and mutation target
- [ ] Passed `python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage planning`

### 2. Planning Review (`/techne-sprint-planning-review`)

- [ ] Product Owner scope & priority approved
- [ ] `techne-code-soviet-inspector` passed story test designs (0 weak/missing negative controls)
- [ ] Blackrod approved `quality_gates.md` (including Vercel/Render/Supabase/CircleCI dispositions)
- [ ] Emitted `review.md` with `Status: APPROVED` and passed `--stage review`

### 3. Execution (`/techne-sprint-execution`)

- [ ] Active git branch matches `sprint-{NNN}` (never `main` or `master`)
- [ ] Every story passed `techne-software-qa-manager` + `sprint_gate_verifier --diff-base origin/main`
- [ ] Mutation witness recorded for critical predicates; zero silent skips or mock-only tests
- [ ] Every `DONE_WITH_RECEIPT` story points to a non-empty file under `evidence/`
- [ ] Emitted `completion.md` and passed `--stage execution --check-git`

### 4. DevOps Review (`/techne-sprint-devops-review`)

- [ ] `pr_fast_gate --base origin/main` passed across all selected lanes
- [ ] `local_ci` receipt verified (when core/release crates touched)
- [ ] All 4 platform rows (Vercel, Render, Supabase, CircleCI) dispositioned (`PASS` + receipt or `N/A -- <reason>`)
- [ ] Emitted `devops_review.md` (`SPRINT_DEVOPS_REVIEW: PASS`) and passed `--stage devops`

### 5. Retrospective & VP Briefing (`/techne-sprint-retrospective`, `/techne-sprint-vp-briefing`)

- [ ] Applied cleanup stopping rule (spawn `N-0` only if actionable defects remain)
- [ ] Emitted `retrospective.md` with Soviet Inspector metrics and Meta-Learning hash
- [ ] Emitted `vp_briefing.md` with `Risk Score` (`> 0.7` escalated to `1_issues/vp_escalation_to_svp.yaml` + `1_issues/svp_briefing.md`)
- [ ] Passed `--stage archive` before closing or archiving
