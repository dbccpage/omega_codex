# Workflow: Sprint Planning

**Stage:** 1 of 6 (`techne-sprint-planning`)
**Roles:** `oikonomia-product-manager`, `techne-sprint-manager`, `techne-code-soviet-inspector`, `blackrod`, domain specialists
**Canonical Root:** `omega_engine_ppo/plans/sprints/{NNN}/`

## Protocol

1. **Pre-Gate & Isolation:** Confirm sprint `{NNN}` is not already committed on `main` (`git log --oneline --grep="sprint-{NNN}"`). Create or switch to branch `sprint-{NNN}`.
2. **Scaffold:** Copy `omega_engine_ppo/plans/sprints/000_sprint_template/` to `omega_engine_ppo/plans/sprints/{NNN}/`.
3. **Pre-Sprint Discovery Witness:** Capture baseline (`git status --short`, `pr_fast_gate --base origin/main --plan`, language build/test baseline) before the first edit and record in `0_planning_documents/discovery.md`.
4. **Scope & Capacity:** Commit `<= 20` points target (`30` hard maximum). Select one Sprint Type in `quality_gates.md` and disposition Vercel, Render, Supabase, and CircleCI gates.
5. **Test-First Story Specs:** Every code story in `sprint_{NNN}_plan.md` specifies exact test file path, test tier (`unit`/`integration`/`e2e`), negative/failure-path criterion, and mutation target.
6. **Exit Gate:** Run:
   ```bash
   python -m omega_engine_operations.use_cases.cicd.sprint_gate_verifier --sprint-dir omega_engine_ppo/plans/sprints/{NNN} --stage planning
   ```
7. **Handoff:** Proceed to `/techne-sprint-planning-review {NNN}`.
