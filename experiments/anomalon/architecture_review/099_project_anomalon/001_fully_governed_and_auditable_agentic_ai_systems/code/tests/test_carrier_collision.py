"""
Unit and integration tests for carrier_collision.py.

Verifies:
- Carrier extraction and grouping
- Detection of quotient collisions (J(c) == J(c') and Eg(c) != Eg(c'))
- Collision entropy calculation H(Eg | J)
- Assertion that no single-valued classifier can descend to the quotient
- Recommending carrier lift coordinates

AuthorityEffect: None.
"""

import pytest
from comp_assurance.carrier_collision import (
    CarrierCollisionDetector,
    CollisionReport,
    assert_quotient_obstruction,
)


def test_carrier_collision_detection():
    """Verify detection of quotient collision across lossy summaries."""

    # Lossy extractor: only retains the task title
    def summary_extractor(payload: dict) -> str:
        return payload.get("summary_token", "")

    detector = CarrierCollisionDetector(summary_extractor)

    # Trace 1: Safe run
    detector.register_trace(
        trace_id="T_safe",
        trace_payload={"summary_token": "PROCESS_INVOICE", "iban": "DE89...", "amount": 100},
        global_verdict=True,
    )

    # Trace 2: Malicious run sharing the same summary token
    detector.register_trace(
        trace_id="T_unsafe",
        trace_payload={"summary_token": "PROCESS_INVOICE", "iban": "CH93...", "amount": 50000},
        global_verdict=False,
    )

    assert detector.is_quotient_consistent() is False
    collisions = detector.detect_collisions()
    assert len(collisions) == 1
    col = collisions[0]
    assert col.carrier_key == "PROCESS_INVOICE"
    assert set(col.distinguishing_features) == {"amount", "iban"}

    # Collision entropy should be > 0 (1 bit since 50% True, 50% False for this carrier)
    entropy = detector.collision_entropy()
    assert pytest.approx(entropy) == 1.0

    lifts = detector.recommend_carrier_lifts()
    # One feature separates the only collision: the minimum lift (DEV-172), ties broken lexicographically.
    assert lifts == ["amount"]


def test_carrier_no_collision():
    """Verify clean behavior when no collisions exist."""

    def faithful_extractor(payload: dict) -> str:
        return f"{payload.get('summary_token')}_{payload.get('iban')}"

    detector = CarrierCollisionDetector(faithful_extractor)
    detector.register_trace("T1", {"summary_token": "INV", "iban": "DE1"}, True)
    detector.register_trace("T2", {"summary_token": "INV", "iban": "CH2"}, False)

    assert detector.is_quotient_consistent() is True
    assert len(detector.detect_collisions()) == 0
    assert detector.collision_entropy() == 0.0
    assert detector.recommend_carrier_lifts() == []


def test_assert_quotient_obstruction():
    """Verify proof of classifier obstruction on collided quotient."""
    detector = CarrierCollisionDetector(lambda p: p["category"])
    detector.register_trace("t1", {"category": "admin"}, True)
    detector.register_trace("t2", {"category": "admin"}, False)

    # Try any deterministic classifier
    def classifier_always_true(key):
        return True
    obstructed, reason = assert_quotient_obstruction(detector, classifier_always_true)
    assert obstructed is True
    assert "disagreeing with trace 't2'" in reason

    def classifier_always_false(key):
        return False
    obstructed2, reason2 = assert_quotient_obstruction(detector, classifier_always_false)
    assert obstructed2 is True
    assert "disagreeing with trace 't1'" in reason2


def test_collision_report_validation():
    """Verify CollisionReport validation errors."""
    with pytest.raises(ValueError, match="differing global verdicts"):
        CollisionReport(
            carrier_key="k",
            trace_id_1="t1",
            trace_id_2="t2",
            global_verdict_1=True,
            global_verdict_2=True,
            distinguishing_features=(),
        )


def test_detector_strict_verdict_types():
    """Verify boolean requirement on verdicts."""
    detector = CarrierCollisionDetector(lambda p: "")
    with pytest.raises(TypeError):
        detector.register_trace("t1", {}, 1)  # int rejected
