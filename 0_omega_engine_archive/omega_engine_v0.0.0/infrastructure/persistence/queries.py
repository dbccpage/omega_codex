"""
--- yaml
title: queries
file_name: queries.py
file_location: ~/anomalon/anomalon_kernel/infrastructure/persistence/
status: Goo
invariance_level: Tier 7
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

from typing import Final

# ---------------------------------------------------------------------------
# Metadata (information_schema)
# ---------------------------------------------------------------------------
SQL_TABLE_STRUCTURE: Final[str] = """
    SELECT column_name, data_type, is_nullable
    FROM information_schema.columns
    WHERE table_schema = :schema AND table_name = :table_name
    ORDER BY ordinal_position
"""

# ---------------------------------------------------------------------------
# Workflow Instances
# ---------------------------------------------------------------------------
SQL_WORKFLOW_GET_BY_ID: Final[str] = """
SELECT
    wi.instance_id, wi.wf_typ_id, wt.wf_name AS wf_type_name,
    wi.sprint_number, wi.current_state, wi.state_entered_at, wi.previous_state,
    wi.orchestrator_agent_id, wi.manager_agent_id, wi.correlation_id,
    wi.created_at, wi.started_at, wi.completed_at,
    (SELECT COALESCE(json_agg(u.*), '[]'::json)
     FROM workflows.workflow_unit_of_work u
     WHERE u.instance_id = wi.instance_id) AS uows,
    (SELECT COALESCE(json_agg(e.*), '[]'::json)
     FROM workflows.workflow_eval_submissions e
     WHERE e.instance_id = wi.instance_id) AS evals,
    (SELECT COALESCE(array_agg(sr.matched_agent_id)
            FILTER (WHERE sr.matched_agent_id IS NOT NULL), ARRAY[]::uuid[])
     FROM workflows.workflow_spawn_requests sr
     WHERE sr.instance_id = wi.instance_id) AS spawned_agents,
    wi.error_count, wi.last_error
FROM workflows.workflow_instances wi
LEFT JOIN workflows.workflow_types wt ON wi.wf_typ_id = wt.wf_typ_id
WHERE wi.instance_id = $1
"""

SQL_WORKFLOW_GET_BY_IDEMPOTENCY_KEY: Final[str] = """
SELECT instance_id FROM workflows.workflow_instances WHERE idempotency_key = $1
"""

SQL_WORKFLOW_INSERT_UPDATE: Final[str] = """
INSERT INTO workflows.workflow_instances (
    instance_id, wf_typ_id, sprint_number, current_state, state_entered_at,
    previous_state, orchestrator_agent_id, manager_agent_id, correlation_id,
    idempotency_key, created_at, started_at, completed_at,
    agents_spawned, commands_issued, evals_collected, error_count, last_error
) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10, $11, $12, $13, $14, $15, $16, $17, $18)
ON CONFLICT (instance_id) DO UPDATE SET
    wf_typ_id = EXCLUDED.wf_typ_id,
    sprint_number = EXCLUDED.sprint_number,
    current_state = EXCLUDED.current_state,
    state_entered_at = EXCLUDED.state_entered_at,
    previous_state = EXCLUDED.previous_state,
    orchestrator_agent_id = EXCLUDED.orchestrator_agent_id,
    manager_agent_id = EXCLUDED.manager_agent_id,
    correlation_id = EXCLUDED.correlation_id,
    idempotency_key = EXCLUDED.idempotency_key,
    created_at = EXCLUDED.created_at,
    started_at = EXCLUDED.started_at,
    completed_at = EXCLUDED.completed_at,
    agents_spawned = EXCLUDED.agents_spawned,
    commands_issued = EXCLUDED.commands_issued,
    evals_collected = EXCLUDED.evals_collected,
    error_count = EXCLUDED.error_count,
    last_error = EXCLUDED.last_error
"""

SQL_WORKFLOW_GET_TYPE_BY_NAME: Final[str] = """
SELECT wf_typ_id FROM workflows.workflow_types WHERE wf_name = $1
"""

# ---------------------------------------------------------------------------
# Workflow Unit of Work
# ---------------------------------------------------------------------------
SQL_WORKFLOW_UOW_UPSERT: Final[str] = """
INSERT INTO workflows.workflow_unit_of_work (
    uow_id, instance_id, objective_key, objective_description,
    work_items, work_items_count, assigned_agent_id,
    assigned_agent_role, status, started_at, completed_at,
    activation_eval_id, deactivation_eval_id
) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10, $11, $12, $13)
ON CONFLICT (instance_id, objective_key) DO UPDATE SET
    assigned_agent_id = EXCLUDED.assigned_agent_id,
    assigned_agent_role = EXCLUDED.assigned_agent_role,
    status = EXCLUDED.status,
    started_at = EXCLUDED.started_at,
    completed_at = EXCLUDED.completed_at,
    activation_eval_id = EXCLUDED.activation_eval_id,
    deactivation_eval_id = EXCLUDED.deactivation_eval_id
"""

# ---------------------------------------------------------------------------
# Workflow Eval Submissions
# ---------------------------------------------------------------------------
SQL_WORKFLOW_EVAL_UPSERT: Final[str] = """
INSERT INTO workflows.workflow_eval_submissions (
    submission_id, instance_id, agent_id, eval_phase,
    template_id, eval_json, is_valid, validation_errors,
    written_at, target_eval_id
) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10)
ON CONFLICT (instance_id, agent_id, eval_phase) DO UPDATE SET
    eval_json = EXCLUDED.eval_json,
    is_valid = EXCLUDED.is_valid,
    validation_errors = EXCLUDED.validation_errors,
    written_at = EXCLUDED.written_at,
    target_eval_id = EXCLUDED.target_eval_id
"""

# ---------------------------------------------------------------------------
# Workflow Commands (workflows.workflow_commands)
# ---------------------------------------------------------------------------
SQL_WORKFLOW_COMMAND_ENQUEUE: Final[str] = """
SELECT workflows.enqueue_command($1, $2, $3, $4, $5) as command_id
"""

SQL_WORKFLOW_COMMAND_GET_PENDING: Final[str] = """
SELECT * FROM workflows.workflow_commands
WHERE status = 'pending'
AND ($1::uuid IS NULL OR instance_id = $1)
ORDER BY scheduled_at ASC
LIMIT $2
"""

SQL_WORKFLOW_COMMAND_GET_BY_KEY: Final[str] = """
SELECT command_id, status, result
FROM workflows.workflow_commands
WHERE idempotency_key = $1
"""

SQL_WORKFLOW_COMMAND_MARK_DISPATCHED: Final[str] = """
UPDATE workflows.workflow_commands
SET status = 'dispatched', dispatched_at = NOW()
WHERE command_id = $1
"""

SQL_WORKFLOW_COMMAND_MARK_COMPLETED: Final[str] = """
UPDATE workflows.workflow_commands
SET status = 'completed', completed_at = NOW(), result = $2
WHERE command_id = $1
"""

SQL_WORKFLOW_COMMAND_MARK_FAILED_RETRY: Final[str] = """
UPDATE workflows.workflow_commands
SET status = 'pending',
    attempt_count = attempt_count + 1,
    error_code = $2,
    error_message = $3,
    scheduled_at = NOW() + INTERVAL '2 seconds' * POWER(2, attempt_count)
WHERE command_id = $1 AND attempt_count < max_attempts
"""

SQL_WORKFLOW_COMMAND_MARK_FAILED_MAX: Final[str] = """
UPDATE workflows.workflow_commands
SET status = 'failed', completed_at = NOW()
WHERE command_id = $1 AND attempt_count >= max_attempts
"""

SQL_WORKFLOW_COMMAND_MARK_FAILED_FINAL: Final[str] = """
UPDATE workflows.workflow_commands
SET status = 'failed',
    completed_at = NOW(),
    error_code = $2,
    error_message = $3
WHERE command_id = $1
"""

# ---------------------------------------------------------------------------
# Workflow Events (workflows.workflow_events)
# ---------------------------------------------------------------------------
SQL_WORKFLOW_EVENT_APPEND: Final[str] = """
SELECT workflows.log_workflow_event($1, $2, $3, $4)
"""

SQL_WORKFLOW_EVENT_GET_BY_INSTANCE: Final[str] = """
SELECT
    event_id, event_type, sequence_num, payload,
    metadata, causation_id, correlation_id, occurred_at
FROM workflows.workflow_events
WHERE instance_id = $1 AND sequence_num > $2
ORDER BY sequence_num
"""

SQL_WORKFLOW_EVENT_GET_BY_TYPE: Final[str] = """
SELECT
    event_id, instance_id, event_type, sequence_num,
    payload, occurred_at
FROM workflows.workflow_events
WHERE event_type = $1
ORDER BY occurred_at DESC
LIMIT $2
"""
