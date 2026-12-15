"""SCALE-004 S1 — operator factory interface + AuthorizationReceipt adapter.

Invariants:
- agents cannot self-authorize
- applied always False
- authority_effect None; no GlobalGreen
- host adapter issues AuthorizationReceipt without merge_apply
"""

from __future__ import annotations

import pytest

from omega_factory_interfaces.adapters.oears_operator import OearsOperatorAdapter
from omega_factory_interfaces.operator import (
    OperatorCommand,
    StaticOperator,
)
from omega_factory_interfaces.types import AUTHORITY_EFFECT, FactoryInterfaceError

_HASH_A = "a" * 64
_HASH_B = "b" * 64


def _cmd(
    *,
    operator_id: str = "human-operator-1",
    decision: str = "ACCEPT",
) -> OperatorCommand:
    return OperatorCommand(
        job_id="job-s1",
        operator_id=operator_id,
        decision=decision,
        proposal_hash=_HASH_A,
        pre_tree_hash=_HASH_B,
        note="s1 test",
    )


def test_operator_command_rejects_agent_sentinel() -> None:
    with pytest.raises(FactoryInterfaceError, match="agent/sentinel"):
        _cmd(operator_id="agent")


def test_operator_command_rejects_bad_decision() -> None:
    with pytest.raises(FactoryInterfaceError, match="decision"):
        OperatorCommand(
            job_id="j",
            operator_id="human",
            decision="PROMOTE",
            proposal_hash=_HASH_A,
            pre_tree_hash=_HASH_B,
        )


def test_operator_command_rejects_short_hash() -> None:
    with pytest.raises(FactoryInterfaceError, match="proposal_hash"):
        OperatorCommand(
            job_id="j",
            operator_id="human",
            decision="HOLD",
            proposal_hash="deadbeef",
            pre_tree_hash=_HASH_B,
        )


def test_static_operator_records_without_apply() -> None:
    op = StaticOperator()
    rec = op.issue(_cmd(decision="HOLD"))
    assert rec.applied is False
    assert rec.authority_effect == AUTHORITY_EFFECT
    assert rec.claims_global_green is False
    assert rec.result_token == "AWAITING_HUMAN_PROMOTION"
    assert rec.status == "RECORDED"
    assert rec.host_receipt is None


def test_static_operator_accept_token() -> None:
    rec = StaticOperator().issue(_cmd(decision="ACCEPT"))
    assert rec.result_token == "HUMAN_PROMOTION_GRANTED"
    assert rec.applied is False


def test_operator_decision_record_forbids_applied_true() -> None:
    from omega_factory_interfaces.operator import OperatorDecisionRecord

    with pytest.raises(FactoryInterfaceError, match="apply"):
        OperatorDecisionRecord(
            command=_cmd(),
            status="X",
            result_token="T",
            residual_open_ids=(),
            applied=True,
        )


def test_oears_operator_adapter_issues_host_receipt() -> None:
    adapter = OearsOperatorAdapter()
    rec = adapter.issue(_cmd(decision="ACCEPT", operator_id="jeremy-human"))
    assert rec.status == "HOST_RECEIPT_ISSUED"
    assert rec.applied is False
    assert rec.authority_effect == AUTHORITY_EFFECT
    assert rec.host_receipt is not None
    assert rec.host_receipt["authority_effect"] == "None"
    assert rec.host_receipt["claims_global_green"] is False
    assert rec.host_receipt["decision"] == "ACCEPT"
    assert rec.host_receipt["operator_id"] == "jeremy-human"
    assert rec.result_token == "HUMAN_PROMOTION_GRANTED"


def test_oears_operator_adapter_refuses_agent_before_host() -> None:
    adapter = OearsOperatorAdapter()
    with pytest.raises(FactoryInterfaceError):
        adapter.issue(_cmd(operator_id="auto"))


def test_oears_operator_describe() -> None:
    desc = OearsOperatorAdapter().describe()
    assert desc.interface_id == "operator"
    assert desc.authority_effect == AUTHORITY_EFFECT
    assert "AuthorizationReceipt" in str(desc.payload.get("bind", ""))
