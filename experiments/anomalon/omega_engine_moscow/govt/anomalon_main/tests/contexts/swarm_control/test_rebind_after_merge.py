from __future__ import annotations

from omega_engine_governance.domain.swarm_control.evidence_freshness_rebind import (
    EvidenceFreshnessState,
)
from omega_engine_governance.domain.swarm_control.rebind_after_merge import (
    rebind_candidate_to_main_epoch,
)


def test_rebind_candidate_to_main_epoch_invalidates_evidence() -> None:
    res = rebind_candidate_to_main_epoch(
        candidate_id="cand_99",
        previous_epoch_head="epoch_1",
        new_epoch_head="epoch_2",
        active_obligation_ids={"suite_unit": "epoch_1", "suite_e2e": "epoch_1"},
    )
    assert res.is_ready_for_land is False
    assert res.previous_epoch_head == "epoch_1"
    assert res.new_epoch_head == "epoch_2"
    assert len(res.invalidated_assessments) == 2
    for assess in res.invalidated_assessments:
        assert assess.state == EvidenceFreshnessState.STALE_AFTER_REBASE
        assert assess.is_usable_for_gate is False
