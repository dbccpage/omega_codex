# Sprint 135 Ignition: Math Test (PowerShell full run)

Goal: **Initiate sprint planning and the entire sprint operation from PowerShell and see what breaks.** No IDE; DB + Sovereign Driver + worker only.

---

## Prerequisites

- **sdlc** database running (PostgreSQL); `.env` or env vars set: `PG_DB=sdlc`, `PG_USER`, `PG_PASSWORD` (and `PG_HOST`/`PG_PORT` if not localhost).
- **Two PowerShell windows** (one for driver/scripts, one for worker).

---

## 1. Set environment (PowerShell, Terminal 1)

```powershell
cd C:\Users\a343o\source\repos\anomalon

$env:PG_DB = "sdlc"
$env:PG_USER = "postgres"
$env:PG_PASSWORD = "password"   # or your actual password
# Optional if not default:
# $env:PG_HOST = "localhost"
# $env:PG_PORT = "5432"
```

---

## 2. Dry run (optional – verify plan parses)

```powershell
python scripts/run_sprint_from_plan.py --sprint-dir .anomalon/sprints/135 --sprint 135 --dry-run
```

**Expected:** Workflow type and CreateUOW payload with 3 work items (STORY-135-001, STORY-135-002, STORY-135-003). The driver creates `2_artifacts/` and `artifacts/` so a capture to e.g. `artifacts/dryrun_000.md` does not fail. If your environment reports "dryrun failed" with that path, ensure you ran from repo root and that the script completed; the payload at the end indicates success. You may see "Failed to parse agent file" warnings (from agent index loading elsewhere); they do not invalidate the dry-run.

---

## 3. Dispatch (start sprint planning + full command chain)

```powershell
python scripts/run_sprint_from_plan.py --sprint-dir .anomalon/sprints/135 --sprint 135
```

**Expected:** Printed `instance_id` (UUID) and “Sprint dir … 2_artifacts … (ensured)”. **Copy the `instance_id`** for monitoring.

If this errors (e.g. DB, no plan, parse failure), note the message — that’s what we’re testing.

---

## 4. Start the worker (Terminal 2)

In a **second** PowerShell window:

```powershell
cd C:\Users\a343o\source\repos\anomalon

$env:PG_DB = "sdlc"
$env:PG_USER = "postgres"
$env:PG_PASSWORD = "password"

python -m mcp_servers.agents_mcp.worker
```

Leave this running. It will process enqueued commands (InitializeWorkflow → SpawnOrchestrator → SpawnManager → CreateUOW). **Gap 2:** the chain may not auto-enqueue AssignWork/ExecuteWorkItem; the workflow may stop after CreateUOW until that’s implemented.

---

## 5. Monitor progress (Terminal 1)

Replace `YOUR_INSTANCE_ID` with the UUID from step 3.

```powershell
python scripts/monitor_sprint_workflow.py YOUR_INSTANCE_ID
```

Re-run to refresh. Check for failed commands or state stalls.

**One-liner (PowerShell, after setting `$instanceId`):**

```powershell
$instanceId = "paste-uuid-here"
python scripts/monitor_sprint_workflow.py $instanceId
```

---

## 6. What to watch for (what might break)

| Step            | Possible failure |
|-----------------|------------------|
| Dry run         | Plan not found, parse error (wrong story format). |
| Dispatch        | DB connection, `start_workflow_instance` fails, enqueue fails. |
| Worker          | DB timeout, handler error, missing agent/UOW. |
| After CreateUOW | Workflow stops (Gap 2: no auto AssignWork/ExecuteWorkItem). |
| ExecuteWorkItem | Not enqueued; need manual enqueue or follow-up script. |

See `0_planning/workflow_mcp_only_gap.md` and `0_planning/payloads_mcp_commands.md` for manual enqueue if the workflow stalls.

---

## 7. Expected outputs

- **`.anomalon/sprints/135/2_artifacts/`** – created by driver on dispatch. Worker may write receipts (e.g. `solutions.md`, `hallucination_registry.json`) when ExecuteWorkItem runs.
- **DB:** `agents.workflow_instances`, `agents.workflow_unit_of_work`, `agents.workflow_commands` for instance 135.

---

## 8. Next workflows (when run is done)

To trigger DevOps review or retrospective (worker must still be running):

```powershell
python scripts/run_devops_review_sprint.py --sprint 135
# or
python scripts/run_sprint_from_plan.py --sprint-dir .anomalon/sprints/135 --sprint 135 --workflow sprint_retrospective
```
