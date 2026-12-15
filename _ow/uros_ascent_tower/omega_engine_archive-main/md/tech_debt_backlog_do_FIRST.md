# Tech-debt backlog (do first)

Source context: PR #143 — feat(sprint-137): move workflow tables from SDLC agents to orchestration workflows.

## Tech-debt backlog items

- [ ] Orchestration migration 003: ensure `v_workflow_status` view is created/updated with `template_id` nullable as intended.
- [ ] Update `workflow_handlers` to consistently use `get_orchestration_pool()` and the `workflows.*` schema; remove any remaining references to the old SDLC agents workflow tables.
- [ ] Update the following scripts to use the orchestration DB (and keep `seed_curious_council_workflow` on `workflows`):
  - `run_sprint_from_plan`
  - `run_devops_review_sprint`
  - `monitor_sprint_workflow`
  - `kickoff_workflow_mcp`
  - `seed_curious_council_workflow` (confirm it still targets the `workflows` schema)
- [ ] Add SDLC migration 128 to drop legacy `agents.workflow_*` views, functions, tables, and enums once orchestration migration is verified in all environments.
- [ ] Maintain and, if needed, rerun helper scripts for the workflow move:
  - `run_orchestration_001_002.py`
  - `drop_sdlc_agents_workflow_tables.py`
  - `apply_workflow_move.ps1` (for applying 001+002 and dropping SDLC workflow objects)
- [ ] Ensure tests and kernel comments are updated to reference the `workflows` schema instead of the old SDLC agents workflow structures.
