"""Application Service: Create Task DAG.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_governance.domain.shared_kernel.result import Err, Ok, Result
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import DomainInvariantError
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.task_orchestration.task_dag import TaskDag


def create_empty_task_dag(dag_id: str) -> Result[TaskDag, DomainInvariantError]:
    """Create a new empty task DAG returning Result."""
    try:
        ident = Identifier(dag_id)
        return Ok(TaskDag(id=ident))
    except DomainInvariantError as e:
        return Err(e)
