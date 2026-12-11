"""Task DAG Aggregate Root.

AuthorityEffect: None.
"""

from dataclasses import dataclass, field

from omega_engine_governance.domain.shared_kernel.entities.aggregate_root import AggregateRoot
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import DomainInvariantError
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from .task_status import TaskStatus
from .work_node import WorkNode


@dataclass(slots=True, eq=False)
class TaskDag(AggregateRoot[Identifier]):
    """Aggregate root managing task dependencies and topological execution state."""

    nodes: dict[str, WorkNode] = field(default_factory=dict)
    dependencies: dict[str, set[str]] = field(default_factory=dict)

    def add_node(self, node: WorkNode) -> None:
        self.nodes[node.id.value] = node
        if node.id.value not in self.dependencies:
            self.dependencies[node.id.value] = set()

    def add_dependency(self, parent_id: str, child_id: str) -> None:
        if parent_id not in self.nodes or child_id not in self.nodes:
            raise DomainInvariantError("NODE_NOT_FOUND", f"Dependency references unknown node {parent_id} -> {child_id}")
        self.dependencies[child_id].add(parent_id)

    def transition_node(self, node_id: str, new_status: TaskStatus) -> None:
        if node_id not in self.nodes:
            raise DomainInvariantError("NODE_NOT_FOUND", f"Node {node_id} not in DAG")
        self.nodes[node_id].status = new_status
