"""Native/Python c6 evidence through the retired OEWAS CALLABLE_TEST path.

The OEWAS compile, execute and replay path was built on the Python
higher-operad kernel, retired in f4c6fcf3. Each step now refuses with
RUNTIME_RETIRED; the pinned evidence files are left on disk untouched.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_operating_system.adapters.oeop import (
    compile_workflow,
    execute_workflow,
    replay_verify,
)
from omega_engine_operating_system.tests._kernel_retired import (
    KERNEL_SUCCESSOR,
    assert_runtime_retired,
)


def test_workflow_compile_refuses_as_runtime_retired() -> None:
    assert_runtime_retired(
        compile_workflow(None, None, None), "workflow", mentions=KERNEL_SUCCESSOR
    )


def test_workflow_execution_refuses_as_runtime_retired() -> None:
    assert_runtime_retired(
        execute_workflow(None, {}, None), "runtime", mentions=KERNEL_SUCCESSOR
    )


def test_trace_replay_refuses_as_runtime_retired() -> None:
    assert_runtime_retired(
        replay_verify("sha256:" + "0" * 64, None), "replay", mentions=KERNEL_SUCCESSOR
    )
