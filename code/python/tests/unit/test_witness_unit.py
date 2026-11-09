"""Unit tests for wdp.witness: registrations, reaccess receipts, and witness verification."""

from __future__ import annotations

import pytest

from wdp.core import Accepted, RefusalCode, Refused
from wdp.witness import (
    ReaccessReceipt,
    Registration,
    WitnessReceipt,
    make_witness,
    payload_digest,
    verify_witness,
)


def test_payload_digest_determinism():
    d1 = payload_digest({"a": 1, "b": [2, 3]})
    d2 = payload_digest({"b": [2, 3], "a": 1})
    assert d1 == d2
    assert len(d1) == 64


def test_registration_creation():
    reg = Registration(carrier_id="carrier_0", mark="token_alpha", occurrence=1)
    assert reg.carrier_id == "carrier_0"
    assert reg.retained is True
    assert reg.occurrence == 1


def test_make_witness_success():
    reg = Registration(carrier_id="carrier_1", mark={"id": "mark_1"}, occurrence=0)
    outcome = make_witness(reg, observed_mark={"id": "mark_1"}, evaluator_id="eval_0")

    assert isinstance(outcome, Accepted)
    receipt = outcome.value
    assert receipt.reaccess.matches is True

    # Verification passes
    v_outcome = verify_witness(receipt)
    assert isinstance(v_outcome, Accepted)
    assert v_outcome.value == receipt


def test_make_witness_not_retained():
    reg = Registration(carrier_id="carrier_2", mark="mark_unretained", occurrence=0, retained=False)
    outcome = make_witness(reg, observed_mark="mark_unretained")

    assert isinstance(outcome, Refused)
    assert outcome.code == RefusalCode.NOT_RETAINED


def test_make_witness_mismatch():
    reg = Registration(carrier_id="carrier_3", mark="expected_mark", occurrence=0)
    outcome = make_witness(reg, observed_mark="different_mark")

    assert isinstance(outcome, Refused)
    assert outcome.code == RefusalCode.CERTIFICATE_MISMATCH


def test_verify_witness_tampered_digest():
    reg = Registration(carrier_id="carrier_4", mark="val", occurrence=0)
    outcome = make_witness(reg, observed_mark="val")
    assert isinstance(outcome, Accepted)

    # Tamper with digest
    tampered = WitnessReceipt(
        registration=outcome.value.registration,
        reaccess=outcome.value.reaccess,
        receipt_digest="0" * 64,
    )
    v_outcome = verify_witness(tampered)
    assert isinstance(v_outcome, Refused)
    assert v_outcome.code == RefusalCode.CERTIFICATE_MISMATCH
