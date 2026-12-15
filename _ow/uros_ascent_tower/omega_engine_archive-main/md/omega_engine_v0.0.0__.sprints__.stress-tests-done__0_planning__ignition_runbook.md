# Sprint 137 Ignition: Math Sprint

Sprint 137 is the **Math Sprint** (kernel test): calculus tasks (derivative, integral) + CODEX-1 structural reasoning. Use this runbook to go from plan/kickoff to active execution.

---

## Execution Protocol (flow for math sprint)

**Ignition confirmed.** Execution runs through the **Anomalon Kernel** (agents_mcp). Math outputs can land in `.anomalon/sprints/137/2_artifacts/`.

You can run in two ways:

- **Path A (Sovereign Driver):** Use `run_sprint_from_plan.py` if you have a Markdown plan (`sprint_137_plan.md`). The driver creates **2_artifacts/** and enqueues InitializeWorkflow → SpawnOrchestrator → SpawnManager → CreateUOW.
- **Path B (MCP-only):** No plan file. Use `kickoff_workflow_mcp.py` then enqueue the rest of the chain (CreateUOW, AssignWork, ExecuteWorkItem) manually or via **`scripts/run_calculus_sprint.ps1`**. See **`payloads_mcp_commands.md`** and **`workflow_mcp_only_gap.md`** in this folder.

---

## Path A: Sovereign Driver (when you have a plan)

### Step 1: Dry run (optional)

```powershell
python scripts/run_sprint_from_plan.py --sprint-dir .anomalon/sprints/137 --sprint 137 --dry-run
```

Or with explicit plan path:

```powershell
python scripts/run_sprint_from_plan.py --plan .anomalon/sprints/137/sprint_137_plan.md --sprint 137 --dry-run
```

### Step 2: Dispatch

```powershell
python scripts/run_sprint_from_plan.py --sprint-dir .anomalon/sprints/137 --sprint 137
```

Note the printed **instance_id**. The driver ensures **2_artifacts/** exists.

### Step 3: Worker (separate terminal)

```powershell
python -m mcp_servers.agents_mcp.worker
```

ExecuteWorkItem may need to be enqueued manually or by a follow-up script (Gap 2). See **`workflow_mcp_only_gap.md`**.

---

## Path B: MCP-only (no plan file – calculus payloads)

### Step 1: Kick off + InitializeWorkflow

```powershell
# Set DB env (sdlc)
$env:PG_DB = "sdlc"
$env:PG_USER = "postgres"
$env:PG_PASSWORD = "password"

python scripts/kickoff_workflow_mcp.py --sprint 137 --workflow sprint_planning
```

Note the **instance_id** from the output.

### Step 2: Worker (separate terminal)

```powershell
python -m mcp_servers.agents_mcp.worker
```

### Step 3: Enqueue the rest of the chain

Either run the PowerShell script (enqueues InitializeWorkflow through CreateUOW and optionally AssignWork/ExecuteWorkItem):

```powershell
.\scripts\run_calculus_sprint.ps1
```

Or follow **`payloads_mcp_commands.md`** and enqueue by hand:

1. InitializeWorkflow, SpawnOrchestrator, SpawnManager (if not already enqueued by kickoff).
2. **CreateUOW** – calculus work items (TASK_01 derivative, TASK_02 integral).
3. **AssignWork** – assign UOW to Analyst / developers_dev.
4. **ExecuteWorkItem** – once per TASK_01, TASK_02.

See **`simulation_mcp_driver.md`** for the full sequence and failure map.

---

## Monitor progress

**Python (set `$instanceId` from kickoff/driver output):**

```powershell
python scripts/monitor_sprint_workflow.py $instanceId
```

**SQL (sdlc DB):**

```sql
SELECT wi.instance_id, wi.current_state, uow.objective_key, uow.work_items_completed, uow.work_items_count
FROM agents.workflow_instances wi
LEFT JOIN agents.workflow_unit_of_work uow ON uow.instance_id = wi.instance_id
WHERE wi.instance_id = '<instance_id>';
```

```sql
SELECT command_type, status, completed_at, result::text
FROM agents.workflow_commands
WHERE instance_id = '<instance_id>'
ORDER BY scheduled_at;
```

---

## Expected outputs

| Location | Content |
|----------|---------|
| `.anomalon/sprints/137/2_artifacts/` | Machine-generated receipts (e.g. `solutions.md`, `ci_results.log`). Created by driver on dispatch (Path A); for Path B you can create the folder manually if needed. |
| Worker / command result | Calculus results (derivative Product Rule, integral by parts) in ExecuteWorkItem result. |

---

## Next workflows (Gap 4)

When the chain is complete:

```powershell
python scripts/run_devops_review_sprint.py --sprint 137
# or
python scripts/run_sprint_from_plan.py --sprint-dir .anomalon/sprints/137 --sprint 137 --workflow sprint_retrospective
```

Worker must be running to process enqueued commands.

---

## References (in this folder)

| Doc | Purpose |
|-----|---------|
| **run_sprint_137.md** | Overview: Option A (Cursor skills) vs Option B (MCP-only). |
| **payloads_mcp_commands.md** | JSON payloads for CreateUOW, AssignWork, ExecuteWorkItem. |
| **workflow_mcp_only_gap.md** | Why the workflow stops after one step; what’s missing (Gap 2, etc.). |
| **simulation_mcp_driver.md** | Full enqueue sequence, worker loop, failure map. |
