"""Infrastructure Adapters for Swarm Control and Runtime."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .oeas_compat import project_outcome_to_agent_result, project_task_to_work_packet
    from .runtime_in_memory import AgentClassBuilder, AllowAllPolicy, CallableTool, DenyOperationsPolicy, InMemoryEventPublisher, InMemoryMemory, InMemoryToolBroker, InMemoryToolBrokerBuilder, StaticModel
    from .swarm_bootstrap_document_control import A001_PENDING_CONTROL, ACTIVE_T0_ENTRYPOINTS, ADDENDUM_PATH, AUTHORITY_EFFECT, CENSUS_PATH, CLAIM_REGISTRY_PATH, CLAIM_REGISTRY_SCHEMA, CONTROL_BUNDLE_DOMAIN, CONTROL_BUNDLE_PATHS, CREATES_EXECUTION_AUTHORITY, EXPECTED_BASE_REF, GATE_SCOPE_A001, GATE_SCOPE_FULL_K0, GATE_SCOPES, IDENTIFIER_REGISTRY_PATH, MANIFEST_DOMAIN, MANIFEST_SELF_RELATIVE, OWNERSHIP_PATH, OWNERSHIP_SCHEMA, PLANNING_MANIFEST_PATH, PLANNING_MANIFEST_SCHEMA, PROVISIONAL_CLAIM_PATH, PROVISIONAL_CLAIM_RELATIVE, PROVISIONAL_CLAIM_SCHEMA, REQUIRED_PROTECTED_PATHS, REVIEW_MODES, SOURCE_SNAPSHOT_SHA256, T0_MARKER, T0_PENDING_STATUS, WORK_UNIT_PATH, DocumentControlError, audit_swarm_k0_a_document_control, compute_k0_a_control_bundle, load_exact_json_object, validate_active_t0_entrypoints, validate_claim_registry, validate_planning_packet_manifest, validate_protected_path_ownership, validate_swarm_identifier_registry
    from .worktree_allocator import AllocatorError, WorktreeRegistry
    from .worktree_teardown import TeardownResult, teardown

__all__ = ['A001_PENDING_CONTROL', 'ACTIVE_T0_ENTRYPOINTS', 'ADDENDUM_PATH', 'AUTHORITY_EFFECT', 'CENSUS_PATH', 'CLAIM_REGISTRY_PATH', 'CLAIM_REGISTRY_SCHEMA', 'CONTROL_BUNDLE_DOMAIN', 'CONTROL_BUNDLE_PATHS', 'CREATES_EXECUTION_AUTHORITY', 'EXPECTED_BASE_REF', 'GATE_SCOPES', 'GATE_SCOPE_A001', 'GATE_SCOPE_FULL_K0', 'IDENTIFIER_REGISTRY_PATH', 'MANIFEST_DOMAIN', 'MANIFEST_SELF_RELATIVE', 'OWNERSHIP_PATH', 'OWNERSHIP_SCHEMA', 'PLANNING_MANIFEST_PATH', 'PLANNING_MANIFEST_SCHEMA', 'PROVISIONAL_CLAIM_PATH', 'PROVISIONAL_CLAIM_RELATIVE', 'PROVISIONAL_CLAIM_SCHEMA', 'REQUIRED_PROTECTED_PATHS', 'REVIEW_MODES', 'SOURCE_SNAPSHOT_SHA256', 'T0_MARKER', 'T0_PENDING_STATUS', 'WORK_UNIT_PATH', 'AgentClassBuilder', 'AllocatorError', 'AllowAllPolicy', 'CallableTool', 'DenyOperationsPolicy', 'DocumentControlError', 'InMemoryEventPublisher', 'InMemoryMemory', 'InMemoryToolBroker', 'InMemoryToolBrokerBuilder', 'StaticModel', 'TeardownResult', 'WorktreeRegistry', 'audit_swarm_k0_a_document_control', 'compute_k0_a_control_bundle', 'load_exact_json_object', 'project_outcome_to_agent_result', 'project_task_to_work_packet', 'teardown', 'validate_active_t0_entrypoints', 'validate_claim_registry', 'validate_planning_packet_manifest', 'validate_protected_path_ownership', 'validate_swarm_identifier_registry']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'project_outcome_to_agent_result': ('.oeas_compat', 'project_outcome_to_agent_result'),
    'project_task_to_work_packet': ('.oeas_compat', 'project_task_to_work_packet'),
    'AgentClassBuilder': ('.runtime_in_memory', 'AgentClassBuilder'),
    'AllowAllPolicy': ('.runtime_in_memory', 'AllowAllPolicy'),
    'CallableTool': ('.runtime_in_memory', 'CallableTool'),
    'DenyOperationsPolicy': ('.runtime_in_memory', 'DenyOperationsPolicy'),
    'InMemoryEventPublisher': ('.runtime_in_memory', 'InMemoryEventPublisher'),
    'InMemoryMemory': ('.runtime_in_memory', 'InMemoryMemory'),
    'InMemoryToolBroker': ('.runtime_in_memory', 'InMemoryToolBroker'),
    'InMemoryToolBrokerBuilder': ('.runtime_in_memory', 'InMemoryToolBrokerBuilder'),
    'StaticModel': ('.runtime_in_memory', 'StaticModel'),
    'A001_PENDING_CONTROL': ('.swarm_bootstrap_document_control', 'A001_PENDING_CONTROL'),
    'ACTIVE_T0_ENTRYPOINTS': ('.swarm_bootstrap_document_control', 'ACTIVE_T0_ENTRYPOINTS'),
    'ADDENDUM_PATH': ('.swarm_bootstrap_document_control', 'ADDENDUM_PATH'),
    'AUTHORITY_EFFECT': ('.swarm_bootstrap_document_control', 'AUTHORITY_EFFECT'),
    'CENSUS_PATH': ('.swarm_bootstrap_document_control', 'CENSUS_PATH'),
    'CLAIM_REGISTRY_PATH': ('.swarm_bootstrap_document_control', 'CLAIM_REGISTRY_PATH'),
    'CLAIM_REGISTRY_SCHEMA': ('.swarm_bootstrap_document_control', 'CLAIM_REGISTRY_SCHEMA'),
    'CONTROL_BUNDLE_DOMAIN': ('.swarm_bootstrap_document_control', 'CONTROL_BUNDLE_DOMAIN'),
    'CONTROL_BUNDLE_PATHS': ('.swarm_bootstrap_document_control', 'CONTROL_BUNDLE_PATHS'),
    'CREATES_EXECUTION_AUTHORITY': ('.swarm_bootstrap_document_control', 'CREATES_EXECUTION_AUTHORITY'),
    'EXPECTED_BASE_REF': ('.swarm_bootstrap_document_control', 'EXPECTED_BASE_REF'),
    'GATE_SCOPE_A001': ('.swarm_bootstrap_document_control', 'GATE_SCOPE_A001'),
    'GATE_SCOPE_FULL_K0': ('.swarm_bootstrap_document_control', 'GATE_SCOPE_FULL_K0'),
    'GATE_SCOPES': ('.swarm_bootstrap_document_control', 'GATE_SCOPES'),
    'IDENTIFIER_REGISTRY_PATH': ('.swarm_bootstrap_document_control', 'IDENTIFIER_REGISTRY_PATH'),
    'MANIFEST_DOMAIN': ('.swarm_bootstrap_document_control', 'MANIFEST_DOMAIN'),
    'MANIFEST_SELF_RELATIVE': ('.swarm_bootstrap_document_control', 'MANIFEST_SELF_RELATIVE'),
    'OWNERSHIP_PATH': ('.swarm_bootstrap_document_control', 'OWNERSHIP_PATH'),
    'OWNERSHIP_SCHEMA': ('.swarm_bootstrap_document_control', 'OWNERSHIP_SCHEMA'),
    'PLANNING_MANIFEST_PATH': ('.swarm_bootstrap_document_control', 'PLANNING_MANIFEST_PATH'),
    'PLANNING_MANIFEST_SCHEMA': ('.swarm_bootstrap_document_control', 'PLANNING_MANIFEST_SCHEMA'),
    'PROVISIONAL_CLAIM_PATH': ('.swarm_bootstrap_document_control', 'PROVISIONAL_CLAIM_PATH'),
    'PROVISIONAL_CLAIM_RELATIVE': ('.swarm_bootstrap_document_control', 'PROVISIONAL_CLAIM_RELATIVE'),
    'PROVISIONAL_CLAIM_SCHEMA': ('.swarm_bootstrap_document_control', 'PROVISIONAL_CLAIM_SCHEMA'),
    'REQUIRED_PROTECTED_PATHS': ('.swarm_bootstrap_document_control', 'REQUIRED_PROTECTED_PATHS'),
    'REVIEW_MODES': ('.swarm_bootstrap_document_control', 'REVIEW_MODES'),
    'SOURCE_SNAPSHOT_SHA256': ('.swarm_bootstrap_document_control', 'SOURCE_SNAPSHOT_SHA256'),
    'T0_MARKER': ('.swarm_bootstrap_document_control', 'T0_MARKER'),
    'T0_PENDING_STATUS': ('.swarm_bootstrap_document_control', 'T0_PENDING_STATUS'),
    'WORK_UNIT_PATH': ('.swarm_bootstrap_document_control', 'WORK_UNIT_PATH'),
    'DocumentControlError': ('.swarm_bootstrap_document_control', 'DocumentControlError'),
    'audit_swarm_k0_a_document_control': ('.swarm_bootstrap_document_control', 'audit_swarm_k0_a_document_control'),
    'compute_k0_a_control_bundle': ('.swarm_bootstrap_document_control', 'compute_k0_a_control_bundle'),
    'load_exact_json_object': ('.swarm_bootstrap_document_control', 'load_exact_json_object'),
    'validate_active_t0_entrypoints': ('.swarm_bootstrap_document_control', 'validate_active_t0_entrypoints'),
    'validate_claim_registry': ('.swarm_bootstrap_document_control', 'validate_claim_registry'),
    'validate_planning_packet_manifest': ('.swarm_bootstrap_document_control', 'validate_planning_packet_manifest'),
    'validate_protected_path_ownership': ('.swarm_bootstrap_document_control', 'validate_protected_path_ownership'),
    'validate_swarm_identifier_registry': ('.swarm_bootstrap_document_control', 'validate_swarm_identifier_registry'),
    'AllocatorError': ('.worktree_allocator', 'AllocatorError'),
    'WorktreeRegistry': ('.worktree_allocator', 'WorktreeRegistry'),
    'TeardownResult': ('.worktree_teardown', 'TeardownResult'),
    'teardown': ('.worktree_teardown', 'teardown'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
