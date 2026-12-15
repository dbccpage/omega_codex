"""SQLite Task DAG Store.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from datetime import datetime, timezone

from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.shared_kernel.value_objects.sequence_number import SequenceNumber
from omega_engine_governance.domain.task_orchestration.task_dag import TaskDag
from omega_engine_governance.domain.task_orchestration.task_priority import TaskPriority
from omega_engine_governance.domain.task_orchestration.task_status import TaskStatus
from omega_engine_governance.domain.task_orchestration.work_node import WorkNode
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import SqliteGovernanceUnitOfWork


class SqliteTaskDagStore:
    """Persists and retrieves TaskDag aggregate roots using SQLite."""

    def __init__(self, uow: SqliteGovernanceUnitOfWork) -> None:
        self._uow = uow

    def save(self, dag: TaskDag) -> None:
        conn = self._uow.connection
        cursor = conn.cursor()
        now_iso = datetime.now(timezone.utc).isoformat()

        nodes_data = {
            k: {
                "type": v.node_type,
                "priority": v.priority.value,
                "status": v.status.value,
            }
            for k, v in dag.nodes.items()
        }
        deps_data = {key: sorted(value) for key, value in dag.dependencies.items()}

        cursor.execute(
            """
            INSERT INTO swarm_tasks
            (task_id, session_id, priority, status, dependencies_json, payload_json, version,
             updated_at)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(task_id) DO UPDATE SET
                session_id = excluded.session_id,
                priority = excluded.priority,
                status = excluded.status,
                dependencies_json = excluded.dependencies_json,
                payload_json = excluded.payload_json,
                version = excluded.version,
                updated_at = excluded.updated_at
            """,
            (
                dag.id.value,
                dag.id.value,
                "NORMAL",
                "ACTIVE",
                json.dumps(deps_data, sort_keys=True),
                json.dumps(nodes_data, sort_keys=True),
                dag.version.value,
                now_iso,
            ),
        )
        self._uow.register_aggregate(dag)

    def get(self, dag_id: str) -> TaskDag | None:
        conn = self._uow.connection
        cursor = conn.cursor()
        cursor.execute(
            """
            SELECT task_id, dependencies_json, payload_json, version
            FROM swarm_tasks
            WHERE task_id = ?
            """,
            (dag_id,),
        )
        row = cursor.fetchone()
        if not row:
            return None

        nodes_dict = json.loads(row["payload_json"])
        deps_dict = json.loads(row["dependencies_json"])

        dag = TaskDag(
            id=Identifier(row["task_id"]), version=SequenceNumber(row["version"])
        )
        for n_id, n_data in nodes_dict.items():
            node = WorkNode(
                node_id=n_id,
                node_type=n_data["type"],
                priority=TaskPriority(n_data["priority"]),
            )
            node.status = TaskStatus(n_data["status"])
            dag.add_node(node)

        for child_id, parent_list in deps_dict.items():
            for parent_id in parent_list:
                if parent_id in dag.nodes and child_id in dag.nodes:
                    dag.dependencies[child_id].add(parent_id)

        return dag
