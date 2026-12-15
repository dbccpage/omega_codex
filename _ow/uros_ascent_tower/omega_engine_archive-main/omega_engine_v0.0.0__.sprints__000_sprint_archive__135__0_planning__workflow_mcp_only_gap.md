# Sprint 137: MCP-Only Workflow — Gap Analysis

You want to run the full sprint workflow (planning → review → execution → retrospective) **without** relying on Cursor slash commands or any IDE. You want to kick off and run everything via the **agents_mcp server** (its methods, DB, and worker) so the system is **IDE- and frontier-model agnostic** except when strictly necessary.

This document states **what the server already has**, **where it fails** for a full MCP-only run, and **what would need to be built** to get there.

---

## Tasks (check off as completed)

Preferred: use the single plan-driven method (run_sprint_from_plan.py). Use this list to get the scripts right; scripts are embedded below so you don’t have to look them up.

- [ ] **Worker runs:** `python -m mcp_servers.agents_mcp.worker` in a separate terminal before running any driver.
- [ ] **Kickoff (no plan):** `python scripts/kickoff_workflow_mcp.py --sprint 137 --workflow sprint_planning` — starts instance + enqueue InitializeWorkflow only; set `$instanceId` from output if using PS1.
- [ ] **Optional PS1:** `scripts/run_calculus_sprint.ps1` is a one-off example; prefer `run_sprint_from_plan.py` with a plan path so work items come from the plan.
- [ ] **Sovereign Driver v2 (plan or JSON):** `run_sprint_from_plan.py` supports (1) Markdown: `--sprint-dir` / `--plan sprint_*_plan.md` → one work item per story; (2) JSON: `--plan .anomalon/workflows/sprint_devops_review.json` → workflow_type + steps, split into Security (Cartographer) and DevOps (Analyst) UOWs. Enqueues Init, SpawnOrchestrator, SpawnManager, CreateUOW (×1 or ×2), optional `--finalize-audit` for FinalizeWorkflow (sovereign_gh_action). Use `--dry-run` to print payloads only.
- [ ] **Unit of work:** One work item per story (## Stories / ### STORY-XXX-NNN). Parser: `mcp_servers/agents_mcp/workflow/parsers/plan_parser.py`; same logic used by CreateUOW when `sprint_docs_path` is set.
- [ ] **CreateUOW payload:** `objective_key`, `objective_description`, `work_items` array of `{ item_id, title, description }`. Plan parser produces this from the plan file.
- [ ] **uow_id / agent_id:** If enqueueing AssignWork/ExecuteWorkItem manually, resolve via `psql -d sdlc` from `agents.workflow_unit_of_work` and `agents.agents`, or paste manually.
- [ ] **Inspect results:** `psql -d sdlc -c "SELECT command_type, status, result FROM agents.workflow_commands WHERE instance_id = '<id>' AND command_type = 'ExecuteWorkItem';"` (or use `workflows.workflow_commands` if cut over to orchestration DB).
- [ ] **Lambda Density Report:** `python scripts/lambda_density_report.py --sprint 137` (or `--workflows-only` / `--agents-only`) audits which CODEX roles/lambdas are used most; `--json` for machine output.

---

## What the agents_mcp server already has

| Component | Status | Notes |
|-----------|--------|--------|
| **start_workflow** (MCP tool) | ✅ | Creates a workflow instance in DB (`workflow_instances`) with `workflow_type` (e.g. `sprint_planning`) and `sprint_number` (e.g. `137`). Instance starts in state `pending`. |
| **enqueue_workflow_command** (MCP tool) | ✅ | Inserts a command into `workflow_commands` (e.g. `InitializeWorkflow`, `SpawnOrchestrator`, `CreateUOW`, `AssignWork`, `ExecuteWorkItem`). |
| **Worker** | ✅ | `python -m mcp_servers.agents_mcp.worker` polls `get_pending_commands()`, deserializes, and dispatches to handlers. |
| **Command handlers** | ✅ | InitializeWorkflow, SpawnOrchestrator, SpawnManager, CreateUOW, AssignWork, ExecuteWorkItem, lifecycle, evaluation. Handlers transition workflow state and (for ExecuteWorkItem) can call **AgentExecutor** (Anthropic API). |
| **Workflow state machine** | ✅ | PENDING → INITIALIZING → ORCHESTRATOR_ACTIVATING → MANAGER_ACTIVATING → UOW_CREATING → WORK_DISTRIBUTING → WORK_EXECUTING → … → COMPLETED. |
| **ExecuteWorkItem + AgentExecutor** | ✅ | Running a work item can invoke an agent via `backend.sdlc.agent_executor.AgentExecutor` (real LLM calls). |

So: the **kernel** (DB, commands, worker, handlers, state machine, and optional LLM execution) exists. The **gap** is that nothing **drives** the workflow from “created” to “completed” without an external driver (today: you in the IDE running slash skills).

---

## Gap 1: No automatic first command after start_workflow

**Behavior today:** `start_workflow(sprint_planning, 137)` only inserts a row into `workflow_instances` with `current_state = 'pending'`. It does **not** insert any row into `workflow_commands`.

**Consequence:** The worker has nothing to process. The workflow stays in `pending` forever unless some other component enqueues a command.

**Fix options:**

- **A.** In the DB: change `start_workflow_instance` (or a trigger) so it also inserts an `InitializeWorkflow` (or `SpawnOrchestrator`) command for the new instance.
- **B.** In repo: a small script or CLI that (1) calls the same logic as `start_workflow`, (2) then enqueues `InitializeWorkflow` with `wf_type_name`, `sprint_number` in the payload. That script can be invoked from PowerShell and uses only server-side code (DB + handlers).

---

## Gap 2: No state-machine driver (next command never enqueued)

**Behavior today:** Each handler only **updates workflow state** (and does its own work, e.g. spawn agent, create UOW). **No handler** and **no other component** enqueues the **next** command when a handler completes.

So:

- After **InitializeWorkflow** runs → state becomes `initializing`. Nothing enqueues **SpawnOrchestrator**.
- After **SpawnOrchestrator** runs → state becomes `orchestrator_activating`. Nothing enqueues **SpawnManager**.
- Same for SpawnManager → CreateUOW → AssignWork → ExecuteWorkItem → … → FinalizeWorkflow.

The DB table `workflow_state_transitions` (in migration 026) defines *which* command type is the “next” one for each transition (e.g. `SpawnOrchestrator` when moving to `orchestrator_activating`), but **nothing reads that table and enqueues the corresponding command**.

**Consequence:** Even if you manually enqueue the first command, the workflow stops after that step. To run the full chain you would have to **manually** enqueue every next command (SpawnOrchestrator, SpawnManager, CreateUOW, AssignWork, ExecuteWorkItem for each work item, etc.) from outside (e.g. IDE or ad‑hoc scripts).

**Fix options:**

- **A.** **Post-command hook:** After the dispatcher marks a command completed, a small “driver” (in-process or separate) loads the workflow, reads `workflow_state_transitions` (or an in-memory map) for the new state, and enqueues the next command if `is_automatic = true`.
- **B.** **DB trigger:** On `workflow_commands.status = 'completed'`, a trigger calls a function that enqueues the next command for that instance from a transition table.
- **C.** **Orchestrator agent as driver:** One “meta” command runs Blackrod (or a thin orchestrator) via AgentExecutor; the prompt tells it to output “next command to enqueue” (e.g. JSON). A handler parses that and enqueues the command. That reuses the skill logic in an LLM call from the server, but adds latency and prompt dependency.

---

## Gap 3: No workflow-type-specific UOW definition in the server

**Behavior today:** The **sprint_planning** “steps” (product_owner requirements, architect decisions, sprint_architect task breakdown, etc.) and their descriptions exist only in the **skill markdown** (`.claude/skills/sprint-planning/SKILL.md`). The workflow engine’s **CreateUOW** and **AssignWork** handlers expect a **payload** that already contains:

- `objective_key`, `objective_description`
- `work_items`: list of `{ item_id, title, description }`
- For AssignWork: `uow_id`, `agent_id`, `agent_role`
- For ExecuteWorkItem: `uow_id`, `work_item_id`, (optional) `target_agent_id`

The server has **no** built-in definition of “for workflow_type = sprint_planning, here are the 6 UOWs and their work items”. So no component can auto-fill CreateUOW/AssignWork payloads from workflow type alone.

**Consequence:** Even with Gap 1 and 2 fixed, you would still need a **source of truth** for “what are the planning steps for sprint_planning?”. Today that source is the skill; for MCP-only, it would need to be either:

- **A.** DB or config: e.g. `workflow_type_steps` table or JSON in `workflow_types` that lists steps and work items per workflow type; the driver (or a dedicated handler) reads it and enqueues CreateUOW/AssignWork with that payload.
- **B.** LLM: an “orchestrator” command runs an agent that reads the skill (or a compact version) and outputs the CreateUOW/AssignWork payloads; the server enqueues them. Again, server stays in charge, but uses the model to “interpret” the workflow.

**Gap 3 bridge (sprint_devops_review):** A built-in UOW definition and script operationalize the DevOps review workflow without a DB/config table:
- **Built-in map:** `mcp_servers/agents_mcp/workflow/workflow_type_steps.py` defines the 7 steps (STEP_01–STEP_07), split into Security (STEP_03 → Cartographer) and DevOps (rest → Analyst). `get_devops_review_uow_payloads(sprint_number)` returns two CreateUOW payloads.
- **Script:** `scripts/run_devops_review_sprint.py --sprint N` starts `sprint_devops_review`, enqueues 2× CreateUOW (security + devops). After the worker runs, re-run with `--instance-id <id> --assign-only` to enqueue 2× AssignWork (Cartographer, devops). Agent IDs resolved from `agents.agents` by name (cartographer, devops).
- **Handoff (Gap 4):** When devops_review.md exists, start retrospective manually: `run_sprint_from_plan.py --sprint-dir .anomalon/sprints/<N> --sprint N --workflow sprint_retrospective`.

---

## Gap 4: Multi-workflow chain (planning → review → execution → retro)

**Behavior today:** Each MCP `start_workflow` creates **one** workflow instance of a **single** type (e.g. `sprint_planning`). There is no built-in notion of “when sprint_planning completes, start sprint_planning_review for the same sprint”, then “when review is approved, start sprint_execution”, etc.

**Consequence:** To run the full chain (planning → review → execution → retrospective) without the IDE, some **orchestrator** (script, driver, or agent) must:

- Wait for or detect completion of the current workflow (e.g. state = `completed`).
- Call `start_workflow(next_type, sprint_number)` and then feed the new instance with the first command (and, if Gap 2 is fixed, the driver will take over from there).

That “orchestrator” could be the same state-machine driver (extended to “next workflow in chain”) or a small process that only does workflow-type sequencing.

---

## Summary: Where we fail today

1. **start_workflow** alone never enqueues any command → worker has nothing to do.
2. **No component** enqueues the next command after each handler → workflow stops after one step.
3. **No server-side definition** of “sprint_planning steps” (UOW/work items) → CreateUOW/AssignWork cannot be auto-filled from workflow type.
4. **No chaining** of workflow types (planning → review → execution → retro) → each type is a separate instance and something must start the next.

So: **you can’t today “run the whole damn way” from a single MCP-only kickoff** because (1) and (2) stop the engine after creation or after one command, and (3)–(4) are missing for a full, unattended run.

---

## What to build to become IDE-detached

| Priority | Item | Purpose |
|----------|------|--------|
| P0 | **Kickoff: enqueue first command** | So that after `start_workflow(137)` something (DB or script) enqueues `InitializeWorkflow` (and optionally `SpawnOrchestrator`) so the worker can run at least one or two steps. |
| P0 | **State-machine driver** | After each successful command, enqueue the next command from the transition table (or a fixed map). So one “start” can drive the machine to COMPLETED for that workflow type. |
| P1 | **Workflow-type step definitions** | DB or config that defines, for `sprint_planning` (and later review/execution/retro), the UOWs and work items so CreateUOW/AssignWork payloads can be built without the skill. |
| P2 | **Chain driver** | When a workflow completes, start the next workflow type for the same sprint (planning → review → execution → retrospective) and enqueue its first command. |

A minimal **proof-of-concept** for “run via MCP only” from PowerShell would be:

1. **Script** (or MCP client) that: (a) calls `start_workflow(sprint_planning, 137)`, (b) enqueues `InitializeWorkflow` with payload `{ "wf_type_name": "sprint_planning", "sprint_number": "137" }`.
2. **Run the worker:** `python -m mcp_servers.agents_mcp.worker`.
3. Worker processes InitializeWorkflow → workflow moves to `initializing`. Then it **stops** (Gap 2). So you see “one step runs without the IDE”.

To go further without building the full driver: you can manually enqueue `SpawnOrchestrator` (payload e.g. `{ "orchestrator_name": "blackrod" }`) and run the worker again; then the workflow will be in `orchestrator_activating` and again stop. That demonstrates the engine works but needs the automatic “next command” logic.

---

## File references (for implementers)

- Workflow creation: `mcp_servers/agents_mcp/handlers/workflow_handlers.py` → `handle_start_workflow` (and DB `agents.start_workflow_instance`).
- Enqueue: `handle_enqueue_workflow_command` (inserts into `workflow_commands`).
- Worker loop: `mcp_servers/agents_mcp/worker.py` → `_run_loop` → `command_repo.get_pending()` → `dispatcher.dispatch(command)`.
- Handlers and transitions: `mcp_servers/agents_mcp/workflow/handlers/` (lifecycle, spawn, uow), `workflow/domain/aggregates/workflow_instance.py` (state machine).
- State transitions (DB): migration `alembic_sdlc/versions/026_workflow_engine_tables.py` (workflow_state_transitions seed).
- ExecuteWorkItem + LLM: `workflow/handlers/uow.py` → `ExecuteWorkItemHandler` → `backend.sdlc.agent_executor.AgentExecutor`.

This document is the **failure map**: where the system stops when you rely only on the agents_mcp server and the worker, and what is needed to run the full workflow without the IDE.

---

## PowerShell scripts (canonical)

Keep these in sync with `scripts/run_calculus_sprint.ps1` and `scripts/kickoff_workflow_mcp.py`. Use this section so you don’t have to look them up.

### 1. Full dispatcher: `scripts/run_calculus_sprint.ps1`

```powershell
# Calculus Sprint 137: Automated Command Dispatcher for Anomalon Kernel
# Prerequisites:
#   - Worker running in another terminal: python -m mcp_servers.agents_mcp.worker
#   - MCP client (mcp-call) or use scripts/kickoff_workflow_mcp.py for step 1 and set $instanceId manually
#   - Optional: psql in PATH to resolve uow_id and agent_id from DB for full automation

$ErrorActionPreference = "Stop"
$sprintNum = "137"
$wfType = "sprint_planning"

Write-Host "--- IGNITING SPRINT $sprintNum ---" -ForegroundColor Cyan

# 1. Start Workflow Instance (requires mcp-call agents_mcp)
try {
    $startResponse = mcp-call agents_mcp start_workflow --workflow_type $wfType --sprint_number $sprintNum | ConvertFrom-Json
    $instanceId = $startResponse.instance_id
} catch {
    Write-Host "mcp-call failed or not available. Start workflow and set instance_id manually:" -ForegroundColor Yellow
    Write-Host "  python scripts/kickoff_workflow_mcp.py --sprint $sprintNum --workflow $wfType" -ForegroundColor Gray
    Write-Host "  Then set: `$instanceId = '<instance_id from output>'"
    exit 1
}
Write-Host "[OK] Workflow Started. Instance ID: $instanceId" -ForegroundColor Green

# 2. Initialize Workflow (bridges Gap 1)
Write-Host "Enqueuing: InitializeWorkflow..."
$initPayload = "{`"wf_type_name`": `"$wfType`", `"sprint_number`": `"$sprintNum`"}"
mcp-call agents_mcp enqueue_workflow_command --instance_id $instanceId --command_type "InitializeWorkflow" --payload $initPayload | Out-Null
Start-Sleep -Seconds 5

# 3. Spawn Orchestrator (required for state machine to reach UOW_CREATING)
Write-Host "Enqueuing: SpawnOrchestrator..."
mcp-call agents_mcp enqueue_workflow_command --instance_id $instanceId --command_type "SpawnOrchestrator" --payload '{"orchestrator_name": "blackrod"}' | Out-Null
Start-Sleep -Seconds 5

# 4. Spawn Manager
Write-Host "Enqueuing: SpawnManager..."
mcp-call agents_mcp enqueue_workflow_command --instance_id $instanceId --command_type "SpawnManager" --payload '{"manager_name": "SADC_Director"}' | Out-Null
Start-Sleep -Seconds 5

# 5. Create Unit of Work (Calculus Tasks – CODEX-1)
Write-Host "Enqueuing: CreateUOW (Calculus Problems)..."
$uowPayload = @{
    objective_key         = "calculus_ops_v1"
    objective_description = "Execute structural calculus operations per CODEX-1."
    work_items            = @(
        @{ item_id = "TASK_01"; title = "Derivative"; description = "Differentiate f(x) = x^2 * sin(x) via Product Rule." },
        @{ item_id = "TASK_02"; title = "Integral"; description = "Integrate x * e^x dx via Integration by Parts." }
    )
} | ConvertTo-Json -Depth 4 -Compress
mcp-call agents_mcp enqueue_workflow_command --instance_id $instanceId --command_type "CreateUOW" --payload $uowPayload | Out-Null
Start-Sleep -Seconds 5

# 6. Resolve uow_id (required for AssignWork and ExecuteWorkItem)
$uowId = $null
if (Get-Command psql -ErrorAction SilentlyContinue) {
    $uowId = (psql -d sdlc -t -A -c "SELECT uow_id FROM agents.workflow_unit_of_work WHERE instance_id = '$instanceId' ORDER BY 1 LIMIT 1;" 2>$null)?.Trim()
}
if (-not $uowId) {
    Write-Host "Set `$uowId manually (from workflow_unit_of_work for this instance):" -ForegroundColor Yellow
    Write-Host "  psql -d sdlc -c `"SELECT uow_id FROM agents.workflow_unit_of_work WHERE instance_id = '$instanceId';`"" -ForegroundColor Gray
    $uowId = Read-Host "Paste uow_id (or leave empty to skip AssignWork/ExecuteWorkItem)"
}
if ($uowId) {
    # 7. Assign Work – kernel expects target_agent_id (UUID) and target_agent_role
    $agentUuid = $null
    if (Get-Command psql -ErrorAction SilentlyContinue) {
        $agentUuid = (psql -d sdlc -t -A -c "SELECT agent_id FROM agents.agents WHERE agent_name = 'developers_dev' LIMIT 1;" 2>$null)?.Trim()
    }
    if (-not $agentUuid) { $agentUuid = "00000000-0000-0000-0000-000000000001" }
    Write-Host "Enqueuing: AssignWork (target_agent_role=developers_dev)..."
    $assignPayload = "{`"uow_id`": `"$uowId`", `"target_agent_id`": `"$agentUuid`", `"target_agent_role`": `"developers_dev`"}"
    mcp-call agents_mcp enqueue_workflow_command --instance_id $instanceId --command_type "AssignWork" --payload $assignPayload | Out-Null
    Start-Sleep -Seconds 5

    # 8. Execute Tasks
    Write-Host "Enqueuing: ExecuteWorkItem (TASK_01)..."
    mcp-call agents_mcp enqueue_workflow_command --instance_id $instanceId --command_type "ExecuteWorkItem" --payload "{`"uow_id`": `"$uowId`", `"work_item_id`": `"TASK_01`"}" | Out-Null
    Start-Sleep -Seconds 3
    Write-Host "Enqueuing: ExecuteWorkItem (TASK_02)..."
    mcp-call agents_mcp enqueue_workflow_command --instance_id $instanceId --command_type "ExecuteWorkItem" --payload "{`"uow_id`": `"$uowId`", `"work_item_id`": `"TASK_02`"}" | Out-Null
}

Write-Host "--- DISPATCH COMPLETE ---" -ForegroundColor Cyan
Write-Host "Monitor the Worker terminal for math execution results."

# Retrospective check: results are in workflow_commands.result for ExecuteWorkItem
Write-Host "`nTo inspect results (psql):" -ForegroundColor Cyan
Write-Host "  psql -d sdlc -c `"SELECT command_type, status, result FROM agents.workflow_commands WHERE instance_id = '$instanceId' AND command_type = 'ExecuteWorkItem';`"" -ForegroundColor Gray
```

### 2. Kickoff without mcp-call: `scripts/kickoff_workflow_mcp.py`

When `mcp-call` is not available, start the workflow and enqueue the first command with:

```bash
# From repo root; set DB env if needed
$env:PG_DB="sdlc"; $env:PG_USER="postgres"; $env:PG_PASSWORD="password"
python scripts/kickoff_workflow_mcp.py --sprint 137 --workflow sprint_planning
```

Then set `$instanceId` from the script output and run the enqueue steps from the PS1 script manually (or use mcp-call for enqueue only if available).
