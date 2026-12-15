# Sprint 137 End-to-End Simulation: You as the State-Machine Driver

To run this calculus sprint **without IDE-based orchestration**, you interact directly with the **agents_mcp (Anomalon Kernel)** tools and the **worker** process. Because the system currently has **no automatic state-machine driver**, you are the driver: you enqueue each command; the worker executes it.

## Simulation setup: Sprint 137 calculus

- **Task 1:** Find the derivative of \(f(x) = x^2 \sin(x)\) (Product Rule).
- **Task 2:** Evaluate \(\int x e^x \, dx\) (Integration by Parts).

---

## Step 1: Planning initiation (manual kickoff)

The system does **not** enqueue the first command after `start_workflow` (Gap 1). You must start the workflow and enqueue the first command yourself.

### Option A: MCP tools (if you have an MCP client)

```powershell
# 1. Start the workflow instance (state → PENDING)
mcp-call agents_mcp start_workflow --workflow_type "sprint_planning" --sprint_number "137"
# → Save the returned instance_id.

# 2. Enqueue the first command (bridges Gap 1)
mcp-call agents_mcp enqueue_workflow_command --instance_id "YOUR_INSTANCE_ID" --command_type "InitializeWorkflow" --payload '{"wf_type_name": "sprint_planning", "sprint_number": "137"}'
```

### Option B: Repo script (no MCP client needed)

```powershell
cd C:\Users\a343o\source\repos\anomalon
$env:PG_DB = "sdlc"
$env:PG_USER = "postgres"
$env:PG_PASSWORD = "password"

# Does both: start_workflow + enqueue InitializeWorkflow
python scripts/kickoff_workflow_mcp.py --sprint 137 --workflow sprint_planning
# → Note the instance_id from output if you need it for later enqueues.
```

### Option C: Full automation (PowerShell + mcp-call)

With the worker running and **mcp-call** available, run the calculus sprint dispatcher:

```powershell
# Terminal 1: worker
python -m mcp_servers.agents_mcp.worker

# Terminal 2: dispatcher
./scripts/run_calculus_sprint.ps1
```

The script enqueues InitializeWorkflow → SpawnOrchestrator → SpawnManager → CreateUOW (inline calculus tasks) → AssignWork → ExecuteWorkItem (TASK_01, TASK_02). If **psql** is in PATH, it resolves **uow_id** and **agent_id** from the DB; otherwise it prompts for **uow_id**.

---

## Step 2: Worker loop

Run the worker in a **second** terminal. It polls the DB for pending commands and dispatches them.

```powershell
cd C:\Users\a343o\source\repos\anomalon
$env:PG_DB = "sdlc"
$env:PG_USER = "postgres"
$env:PG_PASSWORD = "password"

python -m mcp_servers.agents_mcp.worker
```

After the worker processes **InitializeWorkflow**, the workflow state becomes **initializing** and then **stops** (Gap 2: nothing enqueues the next command). To continue, you must manually enqueue the next commands in order.

---

## Step 3: Manual command sequence (driving the state machine)

Enqueue these commands **in order**, using the **same `instance_id`** from Step 1. After each enqueue, the worker (if running) will pick up and process the command; then you enqueue the next. Replace `YOUR_INSTANCE_ID` and any UUIDs you get from the DB (e.g. after CreateUOW/AssignWork) as needed.

| Order | Command type        | Payload (JSON) |
|-------|---------------------|----------------|
| 1     | InitializeWorkflow   | `{"wf_type_name": "sprint_planning", "sprint_number": "137"}` |
| 2     | SpawnOrchestrator    | `{"orchestrator_name": "blackrod"}` |
| 3     | SpawnManager         | `{"manager_name": "SADC_Director"}` |
| 4     | CreateUOW            | Either `{"sprint_docs_path": ".anomalon/sprints/137"}` or **inline** `objective_key`, `objective_description`, `work_items` (see **payloads_mcp_commands.md**) |
| 5     | AssignWork           | `{"uow_id": "<UOW_UUID>", "target_agent_id": "<AGENT_UUID>", "target_agent_role": "developers_dev"}` |
| 6+    | ExecuteWorkItem      | `{"uow_id": "<UOW_UUID>", "work_item_id": "TASK_01"}` then `"work_item_id": "TASK_02"` (one per task) |
| last  | FinalizeWorkflow     | `{"create_documentation": true}` |

**Notes:**

- **CreateUOW:** You can use **inline** payload: `objective_key`, `objective_description`, and `work_items` (list of `{item_id, title, description}`) for CODEX-1 calculus tasks—no plan file needed. See **payloads_mcp_commands.md** for the exact JSON. Alternatively, use `sprint_docs_path` to parse from `.anomalon/sprints/137` (requires plan file and review gates).
- **AssignWork:** Use `target_agent_id` (UUID from `agents.agents` or any valid UUID) and `target_agent_role` (must match an agent in the kernel index, e.g. `developers_dev`).
- **ExecuteWorkItem:** One command per task (e.g. `work_item_id`: `TASK_01`, `TASK_02`). **AgentExecutor** runs the LLM with the work item title/description.

**Example enqueue (MCP or script):**

```text
enqueue_workflow_command
  instance_id: <from start_workflow>
  command_type: SpawnOrchestrator
  payload: {"orchestrator_name": "blackrod"}
```

Repeat for each row in the table, using the correct state (e.g. only enqueue SpawnOrchestrator after InitializeWorkflow has been processed and state is `initializing`).

---

## Step 4: Execution (math solver)

When the workflow is in **WORK_EXECUTING** and you have enqueued **ExecuteWorkItem** for each task, the worker runs the **ExecuteWorkItem** handler. That handler invokes **AgentExecutor** (using your Anthropic API key) so the assigned agent (e.g. Analyst / developers_dev) receives:

- `work_item_id`, `title`, `description` from the UOW.

The model then performs the calculus (Product Rule for the derivative, Integration by Parts for the integral). Verification is that the system attempts the correct methods; you can inspect outputs in the workflow result or logs.

---

## Step 5: GitHub Actions (sovereign audit)

After work items are completed and you have committed the solver results to your repo:

```powershell
git add .anomalon/sprints/137/
git commit -m "ARCHIVE: Sprint 137 Calculus Solutions"
git push origin sprint-137

# Optional: trigger remote epistemic audit
gh workflow run "Sovereign-Audit" --ref sprint-137
gh run watch
```

---

## Where the system breaks (failure map)

| Gap | What happens | Your action |
|-----|----------------|-------------|
| **Gap 1 (Kickoff)** | After `start_workflow`, the worker has no command to run. | Manually enqueue **InitializeWorkflow** (or use `scripts/kickoff_workflow_mcp.py`). |
| **Gap 2 (State driver)** | After every step, the workflow stops; no next command is enqueued. | You enqueue each next command in sequence (SpawnOrchestrator → SpawnManager → CreateUOW → AssignWork → ExecuteWorkItem × N → FinalizeWorkflow). |
| **Gap 3 (UOW logic)** | CreateUOW expects a **sprint_docs_path** and parses work items from plan files; there is no built-in “Calculus Sprint” definition. | Point `sprint_docs_path` at `.anomalon/sprints/137` and ensure a plan file exists there with task rows (or add one). |
| **Gap 4 (Chaining)** | When planning completes, the system does not start Review or Execution workflows. | Start and drive **sprint_planning_review**, **sprint_execution**, **sprint_retrospective** as separate workflow instances and enqueue their commands yourself. |

---

## Goal: What to build for full IDE-detachment

By running this simulation manually, you are identifying exactly what **post-command hooks** (or a dedicated driver) need to be coded so the worker can run without you as the driver:

1. **After `start_workflow`:** Enqueue **InitializeWorkflow** (or have the DB do it).
2. **After each successful command:** Read the new workflow state, look up the next transition (e.g. from `workflow_state_transitions` or a map), and **enqueue the next command** (SpawnOrchestrator, SpawnManager, CreateUOW, AssignWork, ExecuteWorkItem, FinalizeWorkflow) so the state machine advances automatically.
3. **Workflow-type step definitions (optional):** So CreateUOW (and AssignWork) can be filled from config/DB for known workflow types (e.g. “sprint_planning” or “calculus sprint”) instead of relying only on parsing plan files.
4. **Chain driver (optional):** When a workflow instance reaches **COMPLETED**, start the next workflow type for the same sprint (e.g. planning → review → execution → retrospective) and enqueue its first command.

Implementing (1) and (2) in `worker.py` (or a post-dispatch hook) would remove the need for you to manually enqueue every step and would achieve full MCP-only, IDE-detached execution for a single workflow instance.
