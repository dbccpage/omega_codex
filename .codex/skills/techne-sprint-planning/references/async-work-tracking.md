# Async Work Tracking Protocol

`AuthorityEffect: None.` Reference for [`techne-sprint-planning`](../SKILL.md).

## Handling Pre-Completed Work Discovered at Planning

1. **Verify Literally:** Check that existing code satisfies every acceptance criterion and passes `techne-software-qa-manager` + `sprint_gate_verifier`.
2. **Use 0-Point Verification Stories (Cleanup/Verification Only):** When a cleanup item landed prior to sprint start, assign `0` points (`Label: verification`) so velocity is not inflated while verification receipts remain mandatory under `evidence/`.
3. **Adjust Estimates:** Reduce points on partially implemented stories based on verified code on disk.

## Logging Out-of-Sprint Changes

If urgent fixes land between sprints (`> 1` pt or touching planned stories), record them in `omega_engine_ppo/plans/sprints/{NEXT_NNN}/0_planning_documents/async_work_log.md` with changed files, tests run, and commit SHA so the next `discovery.md` accounts for them.
