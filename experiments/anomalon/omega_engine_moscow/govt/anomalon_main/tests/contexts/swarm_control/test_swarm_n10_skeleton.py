from __future__ import annotations

from omega_engine_governance.domain.swarm_control.swarm_n10_skeleton import (
    run_n10_skeleton_harness,
)


def test_n10_skeleton_harness_execution() -> None:
    # Build 10 disjoint candidate specs
    specs = [
        (f"cand_{i}", [f"domain/module_{i}.py"], {f"domain/module_{i}.py": f"blob_{i}"})
        for i in range(10)
    ]
    res = run_n10_skeleton_harness(
        candidate_specs=specs,
        initial_main_head="head_main_init",
        n_ceiling=10,
    )
    assert res.is_successful is True
    assert res.admitted_count == 10
    assert res.landed_count == 10
    assert res.epic_dod_claimed is False  # Explicit DoD honesty
    assert len(res.receipt_digest) == 64
