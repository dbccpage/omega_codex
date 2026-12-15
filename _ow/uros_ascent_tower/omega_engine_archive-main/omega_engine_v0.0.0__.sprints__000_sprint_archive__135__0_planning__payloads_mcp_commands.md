# Sprint 137: JSON payloads for MCP workflow commands (CODEX-1 calculus)

Use these payloads with **enqueue_workflow_command** to drive the Anomalon Kernel manually. Replace `YOUR_INSTANCE_ID` with the UUID returned by **start_workflow**, and `YOUR_UOW_UUID` with the **uow_id** returned after **CreateUOW**. The worker must be running (`python -m mcp_servers.agents_mcp.worker`) to process each command.

---

## 1. CreateUOW (Unit of Work) – calculus tasks

Defines the mathematical objectives and work items (CODEX-1 structural reasoning). The kernel now accepts **inline** `work_items` so you do not need a plan file.

**Command:**

```powershell
mcp-call agents_mcp enqueue_workflow_command --instance_id "YOUR_INSTANCE_ID" --command_type "CreateUOW" --payload '{
  "objective_key": "calculus_integration_v1",
  "objective_description": "Execute fundamental calculus operations using CODEX-1 structural logic.",
  "work_items": [
    {
      "item_id": "TASK_01",
      "title": "Derivative Computation",
      "description": "Compute the derivative of f(x) = x^2 * sin(x) using the Product Rule. Map the structural relationship between terms per CODEX-1."
    },
    {
      "item_id": "TASK_02",
      "title": "Integral Evaluation",
      "description": "Evaluate the integral of x * e^x dx using Integration by Parts. Define the u/dv selection as a hypergraph node transition per CODEX-1."
    }
  ]
}'
```

**Alternative (repo script / direct DB):** Same JSON as the `--payload` value. The handler accepts either this inline form or `sprint_docs_path` (parse from plan files).

After the worker processes this command, read the **uow_id** from the command result or from `agents.workflow_unit_of_work` for this instance; use it in AssignWork and ExecuteWorkItem.

---

## 2. AssignWork – assign UOW to Analyst (CODEX-1)

Assigns the unit of work to the agent that will run the calculus tasks. The kernel expects **target_agent_id** (UUID) and **target_agent_role** (string). The role must match an agent name in the agent index (e.g. **developers_dev** or **Analyst** if that agent exists).

**Command:**

```powershell
mcp-call agents_mcp enqueue_workflow_command --instance_id "YOUR_INSTANCE_ID" --command_type "AssignWork" --payload '{
  "uow_id": "YOUR_UOW_UUID",
  "target_agent_id": "YOUR_AGENT_UUID",
  "target_agent_role": "developers_dev"
}'
```

**Notes:**

- **target_agent_id:** Must be a valid UUID. Use the `agent_id` from `agents.agents` for the chosen agent, or any UUID if you only care about **target_agent_role** (ExecuteWorkItem resolves the agent by **assigned_agent_role**, not by UUID).
- **target_agent_role:** Must match an agent in the kernel’s agent index (e.g. `developers_dev`). Use `Analyst` only if you have an agent registered with that name (e.g. in `.anomalon/agents/` or `.claude/agents/`).
- Optional **assignment_metadata** (e.g. primary_kernel, reasoning_mode) is not used by the current handler but can be included for logging.

---

## 3. ExecuteWorkItem – run the math (one per task)

Triggers the worker to call **AgentExecutor** for the given work item. Run once per **item_id** (TASK_01, TASK_02).

**Command (TASK_01):**

```powershell
mcp-call agents_mcp enqueue_workflow_command --instance_id "YOUR_INSTANCE_ID" --command_type "ExecuteWorkItem" --payload '{
  "uow_id": "YOUR_UOW_UUID",
  "work_item_id": "TASK_01",
  "target_agent_id": "YOUR_AGENT_UUID"
}'
```

**Command (TASK_02):**

```powershell
mcp-call agents_mcp enqueue_workflow_command --instance_id "YOUR_INSTANCE_ID" --command_type "ExecuteWorkItem" --payload '{
  "uow_id": "YOUR_UOW_UUID",
  "work_item_id": "TASK_02",
  "target_agent_id": "YOUR_AGENT_UUID"
}'
```

**Notes:**

- **target_agent_id** is optional; if omitted, the handler uses the agent already assigned to the UOW (**assigned_agent_role**).
- The executor loads the agent prompt by **role** (e.g. developers_dev) and calls the Anthropic API with the work item title/description. The model performs the derivative (Product Rule) and integral (Integration by Parts).

---

## Verification and failure points

| Check | What to do |
|-------|------------|
| **State machine** | After each command, the workflow stalls (Gap 2). Check `workflow_instances.current_state` before enqueuing the next command. |
| **Worker** | Keep `python -m mcp_servers.agents_mcp.worker` running in a separate terminal so it can pick up and process commands. |
| **Results** | Execution results are returned in the command result and workflow state. If CODEX-1 mapping fails, inspect result/error metadata. |
| **Agent role** | If you get "Agent not found", ensure **target_agent_role** matches an agent in the kernel index (e.g. use **developers_dev**). |

---

## Command order (reminder)

1. **start_workflow** (sprint_planning, 137) → get **instance_id**
2. **enqueue** InitializeWorkflow → worker runs → state **initializing**
3. **enqueue** SpawnOrchestrator → worker runs → state **orchestrator_activating**
4. **enqueue** SpawnManager → worker runs → state **manager_activating**
5. **enqueue** CreateUOW (payload above) → worker runs → state **work_distributing** → get **uow_id**
6. **enqueue** AssignWork (uow_id, target_agent_id, target_agent_role) → worker runs → state **work_executing**
7. **enqueue** ExecuteWorkItem (TASK_01) → worker runs
8. **enqueue** ExecuteWorkItem (TASK_02) → worker runs
9. **enqueue** FinalizeWorkflow → worker runs → state **completed**

See **simulation_mcp_driver.md** for the full flow and failure map.

**Automation:** For a single script that enqueues the full sequence (with optional psql-based uow_id/agent_id resolution), run **`scripts/run_calculus_sprint.ps1`** (PowerShell). Ensure the worker is running first.
