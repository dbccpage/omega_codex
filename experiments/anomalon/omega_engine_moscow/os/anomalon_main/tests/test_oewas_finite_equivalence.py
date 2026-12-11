"""Finite equivalence replay and admission are retired with the Python kernel.

Both entry points now refuse with RUNTIME_RETIRED; nothing is admitted.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_operating_system.adapters.oeop import (
    replay_finite_equivalence,
    verify_and_admit_finite_equivalence,
)
from omega_engine_operating_system.tests._kernel_retired import (
    KERNEL_SUCCESSOR,
    assert_runtime_retired,
)


def test_equivalence_replay_refuses_as_runtime_retired() -> None:
    result = replay_finite_equivalence(None, None, None, None, None, None, None, None)
    assert_runtime_retired(result, "equivalence", mentions=KERNEL_SUCCESSOR)


def test_equivalence_admission_refuses_and_admits_nothing() -> None:
    result = verify_and_admit_finite_equivalence(
        None,
        None,
        None,
        None,
        relation_id="relation",
        scope_digest="sha256:" + "1" * 64,
        environment_digest="sha256:" + "2" * 64,
        producer_ref="producer",
        verifier=None,
        catalog=None,
        broker=None,
    )
    assert_runtime_retired(result, "equivalence", mentions=KERNEL_SUCCESSOR)
