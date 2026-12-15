# Sprint 131 Ignition: Ears to Press Chain

Plan is locked; Sovereign Driver is primed. Use this runbook to move from plan to active execution.

---

## Meta-6 Supervision Sequence (Sprint 131)

After the Sovereign Driver dispatches workers (e.g. FeedManager, ClaimsJudge) with `primitive_id = ΛMETA5-2`, the pipeline follows:

1. **Identify** — Use ΛMETA5-2 (Stable-Point Identification) to find the truth in the Abstraction Field.
2. **Audit** — Run the generated article/code through the **SymmetryBreakingEngine** (`backend/engines/verification/sbe_audit.py`).
3. **Meta-6 Check** — If ΛMETA6-8 (Verification) reports high entropy, the "Stable Point" was a hallucination.
4. **Action** — Trigger a **Regime Change** via ΛMETA6-2 (different Abstraction Field).
5. **Clean** — Run **LambdaEntropyAuditor** so the 420-Lambda registry stays lean (Diamond-Hard).

Artifacts and resonance logs: bring outputs from `2_artifacts/` (or equivalent artifact dir) after the first press to read the resonance.

---

## Execution Protocol (flow for news-scraping sprint)

**Ignition confirmed.** We are moving from the design phase to direct execution of the **Ears to Press Chain** (Sprint 131). This process bypasses the IDE and runs entirely through the **Anomalon Kernel** (agents_mcp) using the established **Sovereign Driver**.

### Step 1: Dispatch the Workflow

In the first **PowerShell** window, run the driver to latch the implementation stories into the database and enqueue the orchestration chain.

```powershell
python scripts/run_sprint_from_plan.py --plan .anomalon/sprints/131/sprint_131_plan.md --sprint 131
```

### Step 2: Ignite the Worker

In a second **PowerShell** window, start the worker process. It will pick up the enqueued commands and begin the "Diamond Hardening" implementation.

```powershell
python -m mcp_servers.agents_mcp.worker
```

### Implementation Receipts (expected output)

As the worker processes the **Unit of Work (UOW)**, the system will create the following files:

**News Workers**

- `backend/engines/feed_manager.py` (RSS/URL → Queue)
- `backend/engines/scrape_worker.py` (Queue → Raw HTML)
- `backend/engines/text_processor.py` (Raw HTML → Text)
- `backend/engines/claims_judge.py` (Text → **Frankfurtian** Scores)

**Media Bridge**

- `backend/engines/publisher/wp_client.py` (WordPress Drafts + Russian Arbitrage)
- `backend/engines/publisher/media_gen.py` (11 Labs Voice + Manim Video)

### Verification and Sovereign Audit

Once the worker terminal shows all tasks as `completed`, the system will automatically attempt to trigger **Task 4: Automated Sovereign Audit**. That pushes the new files to the repository and runs the remote GitHub Action to verify the epistemic integrity of the scoring logic.

---

## 1. Verification (dry run)

Confirm the four stories (Feeder, Scraper, Extractor, Judge) are parsed into the Unit of Work:

```powershell
python scripts/run_sprint_from_plan.py --plan .anomalon/sprints/131/sprint_131_plan.md --sprint 131 --dry-run
```

Expected: 4 work items — STORY-131-001 (The Feeder), STORY-131-002 (The Scraper), STORY-131-003 (The Extractor), STORY-131-004 (The Judge).

---

## 2. Dispatch (active execution)

Enqueue the full workflow chain (InitializeWorkflow, SpawnOrchestrator, SpawnManager, CreateUOW):

```powershell
python scripts/run_sprint_from_plan.py --plan .anomalon/sprints/131/sprint_131_plan.md --sprint 131
```

Note the printed `instance_id`; you need it for monitoring.

---

## 3. Ignite the worker

In a **separate** PowerShell terminal:

```powershell
python -m mcp_servers.agents_mcp.worker
```

The worker will process the enqueued commands and transition through InitializeWorkflow → SpawnOrchestrator → SpawnManager → CreateUOW. ExecuteWorkItem commands (per story) are enqueued by the state-machine driver when that logic is in place; until then, you may need to enqueue AssignWork and ExecuteWorkItem manually (see GAP: workflow_mcp_only_gap.md).

---

## 4. Monitor progress

**Quick status (Python, real-time):**

```powershell
# Set $instanceId from step 2 output, then:
python scripts/monitor_sprint_workflow.py $instanceId
```

Re-run to refresh. Shows instance state, UOW work_items_completed/count, and command status (including ExecuteWorkItem results).

**Raw SQL (sdlc DB):**

```sql
-- Replace <instance_id> with the UUID from step 2
SELECT wi.instance_id, wi.current_state, wi.state_entered_at,
       uow.objective_key, uow.status AS uow_status,
       uow.work_items_completed, uow.work_items_count,
       ROUND(100.0 * uow.work_items_completed / NULLIF(uow.work_items_count, 0), 1) AS pct_complete
FROM agents.workflow_instances wi
LEFT JOIN agents.workflow_unit_of_work uow ON uow.instance_id = wi.instance_id
WHERE wi.instance_id = '<instance_id>';
```

**Command status (including ExecuteWorkItem results):**

```sql
SELECT command_type, status, scheduled_at, completed_at,
       result::text AS result_preview
FROM agents.workflow_commands
WHERE instance_id = '<instance_id>'
ORDER BY scheduled_at;
```

**One-liner (PowerShell, after setting `$instanceId`):**

```powershell
psql -d sdlc -c "SELECT command_type, status, completed_at FROM agents.workflow_commands WHERE instance_id = '$instanceId' ORDER BY scheduled_at;"
```

---

## 5. Expected engine outputs

As work items complete, the following files should appear under `backend/engines/`:

| Story            | File                  |
|------------------|-----------------------|
| STORY-131-001    | `feed_manager.py`     |
| STORY-131-002    | `scrape_worker.py`    |
| STORY-131-003    | `text_processor.py`  |
| STORY-131-004    | `claims_judge.py`    |

Also: `backend/engines/publisher/wp_client.py`, `backend/engines/publisher/media_gen.py` (if in scope for this sprint).

---

## 6. Sovereign audit (Gap 4)

When the chain is complete, to trigger the next workflow (e.g. devops review or retrospective):

```powershell
python scripts/run_devops_review_sprint.py --sprint 131
# or
python scripts/run_sprint_from_plan.py --sprint-dir .anomalon/sprints/131 --sprint 131 --workflow sprint_retrospective
```

Worker must be running to process enqueued commands.
