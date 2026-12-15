# RUNTIME ERRORS

## ERRORS

## ERR001
**COMMAND**
python scripts/run_sprint_from_plan.py --sprint-dir .anomalon/sprints/135 --sprint 135

**RESULT**
(anomalon) PS C:\Users\a343o\source\repos\anomalon> python scripts/run_sprint_from_plan.py --sprint-dir .anomalon/sprints/135 --sprint 135        
2026-02-09 10:02:32 [info     ] agent_index_built              agent_count=98 keyword_count=1025 roots=['C:\\Users\\a343o\\source\\repos\\anomalon\\.anomalon\\agents', 'C:\\Users\\a343o\\source\\repos\\anomalon\\.claude\\agents']
Sprint dir: C:\Users\a343o\source\repos\anomalon\.anomalon\sprints\135; 2_artifacts + artifacts (ensured)
ERROR: column "wf_id" of relation "workflow_instances" does not exist

**ISSUE**
The error indicates a database schema mismatch. The code is trying to use a column wf_id that doesn't exist in the workflow_instances table. Let me investigate the database schema and the code:

Augment Context Engine
Retrieving from:
Codebase
I can see the issue! There are two different schemas with different table structures:

agents.workflow_instances (migration 026) - Has wf_id column
workflows.workflow_instances (migration 001 in alembic_orchestration) - Does NOT have wf_id column
The script is calling agents.start_workflow_instance() which tries to insert into agents.workflow_instances with a wf_id column, but it seems the actual table in your database doesn't have that column.

Database:
I can see the issue now. The table does NOT have a wf_id column. This means the database was migrated using the newer schema (from alembic_orchestration/versions/001) 
which removed the wf_id column, but the agents.start_workflow_instance() function still references it.

Table: 
agents.workflow_instances - but we want to move these tables to the orchestration database.

**CURRENT FIX**
Summary: Fixed  scripts/run_sprint_from_plan.py Database Error
Problem:
The script failed with error: column "wf_id" of relation "workflow_instances" does not exist

Root Cause:
The agents.workflow_instances table schema was updated in migration 037 to remove the wf_id column, but the agents.start_workflow_instance() database function was never updated to match the new schema. The function was still trying to INSERT into the non-existent wf_id column.

Fix Applied:
Created migration 127_fix_start_workflow_function.py that updates the agents.start_workflow_instance() function to:

Remove wf_id from the INSERT statement
Match the current table schema (which only has wf_typ_id, not wf_id)

***BEFORE***
INSERT INTO agents.workflow_instances (
    wf_id, wf_typ_id, sprint_number,
    idempotency_key, orchestrator_agent_id, current_state
) VALUES (
    NULL, v_wf_typ_id, p_sprint_number,
    v_idempotency_key, p_orchestrator_agent_id, 'pending'
)

***AFTER***
INSERT INTO agents.workflow_instances (
    wf_typ_id, sprint_number,
    idempotency_key, orchestrator_agent_id, current_state
) VALUES (
    v_wf_typ_id, p_sprint_number,
    v_idempotency_key, p_orchestrator_agent_id, 'pending'
)

**RESULT**
esult:
✅ Script now runs successfully
✅ Workflow instance created: 3c1d7992-d768-4d53-97cc-3d61ac7bc38d
✅ Commands enqueued: InitializeWorkflow, SpawnOrchestrator, SpawnManager, CreateUOW
✅ Ready for worker execution

The script is now fully operational and ready to execute Sprint 135! 🎉

**TODOS**
1. scripts\check_workflow_table.py 
	a. Why is the PostgreSQL server hard-coded in the file?
	b. Why is the SQL query a string in the file? Don't we use Clean Architecture and dbContexts and Repository patterns?
	c. Add structlog here so we can use SEQ.
	d. sdlc.agents.workflow_instances must become orchestration.workflow_instances
	e. Find all instances in our codebase where we are using WORKFLOW tables or views from the 'SDLC' database and migrate it all to the 
		orchestration database.
	f. Put structlog everywhere we know we will even slightly need visibility via Seq especially!