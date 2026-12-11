from __future__ import annotations

from omega_engine_governance.domain.swarm_control.qualification_n2_engine import (
    run_n2_qualification_pipeline,
)


def test_n2_qualification_pipeline_main_advance_rebind() -> None:
    res = run_n2_qualification_pipeline(
        base_head="head_base_000",
        cand1_id="cand_1",
        cand1_paths=["domain/service_1.py"],
        cand1_blobs={"domain/service_1.py": "blob_1"},
        cand1_landed_head="head_epoch_111",
        cand2_id="cand_2",
        cand2_paths=["domain/service_2.py"],
        cand2_blobs={"domain/service_2.py": "blob_2"},
        cand2_landed_head="head_epoch_222",
    )
    assert res.is_successful is True
    assert res.cand1_landed_head == "head_epoch_111"
    assert res.cand2_stale_assessment_state == "STALE_AFTER_REBASE"
    assert res.cand2_landed_head == "head_epoch_222"
    assert len(res.receipt_digest) == 64
