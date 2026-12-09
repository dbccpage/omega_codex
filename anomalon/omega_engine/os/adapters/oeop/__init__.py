"""OEWAS host adapters.

Nothing in this package grants promotion authority.  CAS and signatures bind
bytes and issuers; semantic admission remains verifier-owned.

The estate, workflow, runtime, replay, equivalence and solver-frontier entry
points were built on the Python higher-operad kernel, retired in f4c6fcf3. They
remain importable and fail closed with a typed RUNTIME_RETIRED refusal (see
`..kernel_retirement`). The CAS and executor-capability adapters do not depend
on that kernel and are unchanged.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .cas import CasError, FileSystemCas, StoredBlob, content_digest
    from .equivalence import replay_finite_equivalence, verify_and_admit_finite_equivalence
    from .estate import compile_estate, inspect_estate
    from .executor import CandidateOutput, CapabilityBroker, ExecutionCapability, ExecutorBinding, ExecutorCatalog, ExecutorError
    from .replay import replay_verify
    from .runtime import execute_workflow
    from .solver_frontier import execute_evaluate_and_replay_candidate, residual_evaluator_digest, route_replayed_finite_grammar
    from .task_executor import FixtureOeopTaskExecutor
    from .workflow import compile_workflow

__all__ = ['CandidateOutput', 'CapabilityBroker', 'CasError', 'ExecutionCapability', 'ExecutorBinding', 'ExecutorCatalog', 'ExecutorError', 'FileSystemCas', 'FixtureOeopTaskExecutor', 'StoredBlob', 'compile_estate', 'compile_workflow', 'content_digest', 'execute_evaluate_and_replay_candidate', 'execute_workflow', 'inspect_estate', 'replay_finite_equivalence', 'replay_verify', 'residual_evaluator_digest', 'route_replayed_finite_grammar', 'verify_and_admit_finite_equivalence']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'CasError': ('.cas', 'CasError'),
    'FileSystemCas': ('.cas', 'FileSystemCas'),
    'StoredBlob': ('.cas', 'StoredBlob'),
    'content_digest': ('.cas', 'content_digest'),
    'replay_finite_equivalence': ('.equivalence', 'replay_finite_equivalence'),
    'verify_and_admit_finite_equivalence': ('.equivalence', 'verify_and_admit_finite_equivalence'),
    'compile_estate': ('.estate', 'compile_estate'),
    'inspect_estate': ('.estate', 'inspect_estate'),
    'CandidateOutput': ('.executor', 'CandidateOutput'),
    'CapabilityBroker': ('.executor', 'CapabilityBroker'),
    'ExecutionCapability': ('.executor', 'ExecutionCapability'),
    'ExecutorBinding': ('.executor', 'ExecutorBinding'),
    'ExecutorCatalog': ('.executor', 'ExecutorCatalog'),
    'ExecutorError': ('.executor', 'ExecutorError'),
    'replay_verify': ('.replay', 'replay_verify'),
    'execute_workflow': ('.runtime', 'execute_workflow'),
    'execute_evaluate_and_replay_candidate': ('.solver_frontier', 'execute_evaluate_and_replay_candidate'),
    'residual_evaluator_digest': ('.solver_frontier', 'residual_evaluator_digest'),
    'route_replayed_finite_grammar': ('.solver_frontier', 'route_replayed_finite_grammar'),
    'FixtureOeopTaskExecutor': ('.task_executor', 'FixtureOeopTaskExecutor'),
    'compile_workflow': ('.workflow', 'compile_workflow'),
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
