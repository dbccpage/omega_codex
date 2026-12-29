# Retrospective Instructions

`AuthorityEffect: None.` Reference for [`techne-sprint-retrospective`](../SKILL.md).

## Procedure

1. **Verify Upstream Gates:** Run `sprint_gate_verifier --stage devops`. Block if `completion.md` or `devops_review.md` is missing or failed.
2. **Audit Story Receipts & Test Quality:**
   - Confirm every `DONE_WITH_RECEIPT` story points to an existing non-empty file under `evidence/`.
   - Count `techne-code-soviet-inspector` VETOs, `sprint_gate_verifier` anti-slop hits, and mutations killed.
   - Check git history on the sprint branch for direct web edits that bypassed local hooks.
3. **Apply Cleanup Stopping Rule (`## Cleanup Disposition`):**
   - If zero code or content defects remain, state `"Stopping rule: 0 defects found; no Sprint {NNN}-0 created."`
   - Only spawn `{NNN}-0` when concrete defect rows exist; copy `000_sprint_template/` and run full `/techne-sprint-planning {NNN}-0`.
4. **Capture Technical Debt:** List any deferred work in `retrospective.md` with priority and target sprint `{NNN+1}`.
5. **Run Scoped Learning & Parity:** If skills, rules, or workflows were modified, sync cross-host mirrors via `skill_mirror_cli` and verify `check_host_parity.py` passes. Record `Autoskill Hash: <sha|none>` in `## Meta-Learning`.
6. **Verify & Commit Explicitly:**
   - Stage explicit paths: `git add omega_engine_ppo/plans/sprints/{NNN}/ <named_files>`
   - Verify: `python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage retrospective`
   - Hand off to `/techne-sprint-vp-briefing {NNN}`.
