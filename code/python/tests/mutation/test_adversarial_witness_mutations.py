"""Adversarial mutations targeting witness receipts and retained registrations."""

from __future__ import annotations

import pytest

from wdp import (
    RefusalCode,
    Refused,
    Registration,
    WitnessReceipt,
    make_witness,
    verify_witness,
)
from wdp.witness import ReaccessReceipt


@pytest.fixture
def valid_witness_receipt():
    reg = Registration(carrier_id="carrier_alpha", mark={"key": "val_1"}, occurrence=0, retained=True)
    res = make_witness(reg, observed_mark={"key": "val_1"}, evaluator_id="eval_0")
    assert res.is_ok
    return res.value


def test_bit_flip_in_expected_digest_refused(valid_witness_receipt):
    receipt = valid_witness_receipt
    # Flip one character in expected digest
    old_exp = receipt.reaccess.expected_digest
    tampered_exp = ("0" if old_exp[0] != "0" else "1") + old_exp[1:]

    tampered_reaccess = ReaccessReceipt(
        evaluator_id=receipt.reaccess.evaluator_id,
        expected_digest=tampered_exp,
        observed_digest=receipt.reaccess.observed_digest,
        matches=receipt.reaccess.matches,
    )
    tampered_receipt = WitnessReceipt(
        registration=receipt.registration,
        reaccess=tampered_reaccess,
        receipt_digest=receipt.receipt_digest,
    )

    ver = verify_witness(tampered_receipt)
    assert not ver.is_ok
    assert isinstance(ver, Refused)
    assert ver.code == RefusalCode.CERTIFICATE_MISMATCH


def test_bit_flip_in_observed_digest_refused(valid_witness_receipt):
    receipt = valid_witness_receipt
    old_obs = receipt.reaccess.observed_digest
    tampered_obs = ("0" if old_obs[0] != "0" else "1") + old_obs[1:]

    tampered_reaccess = ReaccessReceipt(
        evaluator_id=receipt.reaccess.evaluator_id,
        expected_digest=receipt.reaccess.expected_digest,
        observed_digest=tampered_obs,
        matches=receipt.reaccess.matches,
    )
    tampered_receipt = WitnessReceipt(
        registration=receipt.registration,
        reaccess=tampered_reaccess,
        receipt_digest=receipt.receipt_digest,
    )

    ver = verify_witness(tampered_receipt)
    assert not ver.is_ok
    assert isinstance(ver, Refused)
    assert ver.code == RefusalCode.CERTIFICATE_MISMATCH


def test_carrier_id_tampering_refused(valid_witness_receipt):
    receipt = valid_witness_receipt
    # Change carrier id in registration
    tampered_reg = Registration(
        carrier_id="carrier_mutated",
        mark=receipt.registration.mark,
        occurrence=receipt.registration.occurrence,
        retained=receipt.registration.retained,
    )
    tampered_receipt = WitnessReceipt(
        registration=tampered_reg,
        reaccess=receipt.reaccess,
        receipt_digest=receipt.receipt_digest,
    )

    ver = verify_witness(tampered_receipt)
    assert not ver.is_ok
    assert isinstance(ver, Refused)
    assert ver.code == RefusalCode.CERTIFICATE_MISMATCH


def test_occurrence_counter_tampering_refused(valid_witness_receipt):
    receipt = valid_witness_receipt
    tampered_reg = Registration(
        carrier_id=receipt.registration.carrier_id,
        mark=receipt.registration.mark,
        occurrence=receipt.registration.occurrence + 1,
        retained=receipt.registration.retained,
    )
    tampered_receipt = WitnessReceipt(
        registration=tampered_reg,
        reaccess=receipt.reaccess,
        receipt_digest=receipt.receipt_digest,
    )

    ver = verify_witness(tampered_receipt)
    assert not ver.is_ok
    assert isinstance(ver, Refused)
    assert ver.code == RefusalCode.CERTIFICATE_MISMATCH


def test_unretained_registration_mutation():
    reg = Registration(carrier_id="c_unretained", mark="m", occurrence=0, retained=False)
    # Creation fails
    res = make_witness(reg, observed_mark="m")
    assert not res.is_ok
    assert isinstance(res, Refused)
    assert res.code == RefusalCode.NOT_RETAINED
