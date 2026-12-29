# Planning Instructions

`AuthorityEffect: None.` Reference for [`techne-sprint-planning`](../SKILL.md).

## Step-by-Step Procedure

1. **Resolve Sprint ID & Branch:**
   - Use explicit sprint ID `{NNN}` (or active `sprint-{NNN}` branch).
   - Check `git log --oneline --grep="sprint-{NNN}"` to confirm the sprint has not already shipped.
   - Ensure active branch is `sprint-{NNN}` (create from `main` if new).

2. **Scaffold Sprint Folder:**
   - Copy `omega_engine_ppo/plans/sprints/000_sprint_template/` to `omega_engine_ppo/plans/sprints/{NNN}/`.
   - Ensure `0_planning_documents/`, `1_issues/`, and `evidence/` exist.

3. **Run Pre-Flight & Discovery Witness:**
   - Execute checks in [`preflight-checklist.md`](preflight-checklist.md).
   - Capture real baseline commands (`git status --short`, `pr_fast_gate --base origin/main --plan`, and `cargo check -j 1` / `ruff check` / `npm test`) into `0_planning_documents/discovery.md`.
   - Classify every uncommitted file as disposable or sprint dependency.
   - Sample quoted `file:line` elements for any AC asserting source content, and pre-declare dual-side evidence for merge/port/dedup ACs.

4. **Author `sprint_{NNN}_plan.md`:**
   - Prioritize from ratified roadmaps/epics or `backlog.md` (`<= 20` pts target, `<= 30` pts max).
   - Keep `Duplicate-claim` and `Doc-ref` rules: grep workspace before scoping any deduplication or canonical move story.
   - Declare every story's `Test tier`, exact `Test file`, `Negative control`, `Mutation target`, and `Deploy / Migration Impact`.

5. **Author `kickoff.md` and `quality_gates.md`:**
   - Record worktree list, story owners, and risks in `kickoff.md`.
   - Select exactly one Sprint Type in `quality_gates.md` (`rust-code | python-code | web-ts | fullstack-prod | doc-no-code`).
   - Disposition all 4 platform rows (**Vercel**, **Render**, **Supabase**, **CircleCI**).

6. **Verify & Hand Off:**
   - Run `python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage planning`.
   - Fix every finding before invoking `/techne-sprint-planning-review {NNN}`.
