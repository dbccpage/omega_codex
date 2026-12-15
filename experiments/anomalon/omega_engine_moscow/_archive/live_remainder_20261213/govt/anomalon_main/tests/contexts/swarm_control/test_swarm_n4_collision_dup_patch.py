from __future__ import annotations

from omega_engine_governance.domain.swarm_control.qualification_n4_engine import (
    run_n4_qualification_pipeline,
)


def test_n4_qualification_pipeline_collision_and_dup_patch() -> None:
    res = run_n4_qualification_pipeline(
        packet1_id="packet_1",
        packet1_paths=["domain/file_a.py"],
        packet2_id="packet_2",
        packet2_paths=["domain/file_b.py"],
        packet3_id="packet_3",
        packet3_collision_paths=["domain/file_a.py", "domain/file_c.py"],
        packet4_id="packet_4",
        packet4_dup_paths=["domain/file_b.py"],
        patch_digests={"packet_2": "digest_xyz", "packet_4": "digest_xyz"},
    )
    assert res.admitted_count == 2
    assert res.refused_collision_count == 2
    assert res.duplicate_patch_detected is True
    assert len(res.receipt_digest) == 64
