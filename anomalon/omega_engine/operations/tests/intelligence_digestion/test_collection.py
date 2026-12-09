"""Focused tests for the durable intelligence collection ingress."""

from __future__ import annotations

from anomalon.omega_engine.operations.infrastructure.intelligence_digestion import (
    DurableIntelligenceCollector,
)


def test_missing_refusal_bundle_is_still_durably_enqueued(tmp_path) -> None:
    collector = DurableIntelligenceCollector(tmp_path)
    source = tmp_path / "_intelligence" / "_woland" / "runs" / "refused-before-persistence"

    first = collector.collect(
        source,
        outcome="REFUSE",
        origin="woland",
        producer_id="omega_woland",
    )
    replay = collector.collect(
        source,
        outcome="REFUSE",
        origin="woland",
        producer_id="omega_woland",
    )

    assert first.state == "COLLECTED"
    assert first.source_status == "MISSING"
    assert first.created is True
    assert replay.event_id == first.event_id
    assert replay.work_key == first.work_key
    assert replay.created is False
    pending = collector.pending_work()
    assert len(pending) == 1
    assert pending[0]["work_key"] == first.work_key
    assert pending[0]["event_id"] == first.event_id
    assert pending[0]["state"] == "PENDING"
