# Sprint 137 – How to run the full workflow (Anomalon Kernel test)

Sprint 137 is a **kernel test**: two calculus tasks + one electrodynamics problem. The workflow is **sprint-planning → sprint-review → sprint-execution → sprint-retrospective** (and optionally sprint-devops-review before retro).

## You do **not** need a deleted file to start

Orchestration is **not** started by a file in this folder. It can be started either (A) by invoking sprint skills in Cursor, or (B) by using the agents_mcp server only (script + worker). See below.

---

## Option A: Kick off via Cursor (slash skills)

1. In **Cursor** (with Agents MCP connected), run **`/sprint-planning 137`** (or say *"Run sprint planning for sprint 137"*).
2. Then **`/sprint-review 137`** → **`/sprint-execution 137`** → **`/sprint-retrospective 137`** (and optionally **`/sprint-devops-review`**).

One skill at a time, in order. The AI and MCP tools do the work; you trigger each step.

---

## Option B: Kick off via agents_mcp only (no IDE, no slash commands)

To run **without** relying on Cursor or slash commands, use the **agents_mcp server** (DB + worker). Today the server can run **one step** of the workflow; the rest of the chain does not yet run end-to-end without a driver. See **`workflow_mcp_only_gap.md`** in this folder for the exact gaps and what to build.

### PowerShell: kick off + worker (one step)

```powershell
cd C:\Users\a343o\source\repos\anomalon

# 1) Set DB env (sdlc DB; adjust if your PG_* differ)
$env:PG_DB = "sdlc"
$env:PG_USER = "postgres"
$env:PG_PASSWORD = "password"

# 2) Kick off: creates workflow instance and enqueues first command (InitializeWorkflow)
python scripts/kickoff_workflow_mcp.py --sprint 137 --workflow sprint_planning

# 3) In a second terminal, run the worker so it processes the enqueued command
python -m mcp_servers.agents_mcp.worker
```

After the worker runs, the workflow will be in state **initializing** and then **stop** (no next command is auto-enqueued). That is **Gap 2** in `workflow_mcp_only_gap.md`. To run the full workflow without the IDE, the repo needs the state-machine driver and workflow-type step definitions described there.

### What the script does

- Uses the same DB and logic as the MCP handlers (`start_workflow_instance` + insert into `workflow_commands`).
- Enqueues **InitializeWorkflow** so the worker has one command to process.
- No Cursor, no slash commands, no MCP client — just Python and the sdlc DB.

---

## Backlog for this sprint

- **Canonical backlog (preferred by skill):** `.anomalon/sprints/137/ooutwire_backlog.md`
- **Current content:** `.anomalon/sprints/137/backlog.md`

---

## Summary

| Goal | Method |
|------|--------|
| Full workflow (planning → retro) today | **Option A**: Cursor + `/sprint-planning 137` then review, execution, retrospective. |
| MCP-only kickoff + one worker step | **Option B**: `python scripts/kickoff_workflow_mcp.py --sprint 137` then `python -m mcp_servers.agents_mcp.worker`. |
| Understand why MCP-only stops after one step | Read **`workflow_mcp_only_gap.md`** in this folder. |
| Run the full simulation as the manual driver | Read **`simulation_mcp_driver.md`** (enqueue sequence, worker loop, failure map, and what to build in worker.py). |
