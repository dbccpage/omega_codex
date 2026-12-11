from __future__ import annotations

import pytest

from omega_engine_governance.domain.swarm_control.evidence_status import (
    EvidenceStatus,
    aggregate_required,
)
from omega_engine_governance.domain.swarm_control.aggregate_error import (
    AggregateError,
)
from omega_engine_governance.domain.swarm_control.authority_effect_v1 import (
    AuthorityEffectV1,
)

def test_skip_blocks_pass():
    with pytest.raises(AggregateError) as e:
        aggregate_required([EvidenceStatus.PASS, EvidenceStatus.SKIP])
    assert "SKIP" in e.value.residual

def test_not_rerun_blocks():
    with pytest.raises(AggregateError) as e:
        aggregate_required([EvidenceStatus.NOT_RERUN_AFTER_RECONCILIATION])
    assert "NOT_RERUN" in e.value.residual

def test_all_pass():
    assert (
        aggregate_required([EvidenceStatus.PASS, EvidenceStatus.PASS])
        is EvidenceStatus.PASS
    )

def test_authority_status_cannot_inflate_evidence():
    with pytest.raises(AggregateError):
        aggregate_required([AuthorityEffectV1.NONE])  # type: ignore[list-item]

def test_empty_or_foreign_iterable_cannot_inflate_to_pass():
    with pytest.raises(AggregateError, match="INVALID_EVIDENCE_STATUS_CONTAINER"):
        aggregate_required(iter(()))  # type: ignore[arg-type]
    with pytest.raises(AggregateError, match="INVALID_EVIDENCE_STATUS_CONTAINER"):
        aggregate_required({EvidenceStatus.PASS})  # type: ignore[arg-type]
    with pytest.raises(AggregateError, match="NO_REQUIRED_ITEMS"):
        aggregate_required(())
