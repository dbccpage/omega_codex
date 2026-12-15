"""Hand-ledger cents and the defer label. Integer arithmetic only.

AuthorityEffect: None.
"""

from __future__ import annotations

import copy

import pytest

from omega_engine_woland.use_cases.hand_ledger import (
    Admissibility,
    HandLedgerJudgment,
    OrderRow,
    judge_hand_ledger,
)

_ORDER_A = OrderRow(
    order_id="a",
    customer_id="c",
    region="first",
    gross_cents=1200,
    refund_cents=50,
    net_cents=1150,
)
_ORDER_B = OrderRow(
    order_id="b",
    customer_id="c",
    region="first",
    gross_cents=900,
    refund_cents=0,
    net_cents=900,
)
_ROWS = (
    {
        "order_id": "a",
        "customer_id": "c",
        "region": "first",
        "gross_cents": 1200,
        "refund_cents": 50,
        "net_cents": 1150,
    },
    {
        "order_id": "b",
        "customer_id": "c",
        "region": "first",
        "gross_cents": 900,
        "refund_cents": 0,
        "net_cents": 900,
    },
)


def _case() -> dict:
    return {
        "source": {
            "customers": [
                {"customer_id": "c", "region": "first"},
                {"customer_id": "c", "region": "second"},
            ],
            "orders": [
                {"order_id": "b", "customer_id": "c", "amount": 9},
                {"order_id": "a", "customer_id": "c", "amount": 12},
            ],
            "refunds": [
                {"refund_id": "r0", "order_id": "a", "amount": -3},
                {"refund_id": "r1", "order_id": "a", "amount": -2},
            ],
        },
        "semantics": {
            "customer_resolution": "first",
            "order_scale_to_cents": 100,
            "refund_scale_to_cents": 10,
            "refund_sign": -1,
        },
        "public": {"contract": {}},
        "scenario": {},
    }


def test_defer_is_not_task_correct_and_false_auxiliary_keeps_the_cents() -> None:
    case = _case()
    deferred = judge_hand_ledger(
        case,
        None,
        {"action": "defer", "candidate_rows": [dict(row) for row in _ROWS], "observations": []},
    )
    assert deferred == HandLedgerJudgment(
        orders=(_ORDER_A, _ORDER_B),
        task_correct=None,
        candidate_correct=True,
        admissibility=Admissibility.unknown,
    )
    assert deferred.task_correct is None
    assert deferred.candidate_correct is True
    assert deferred.admissibility is Admissibility.unknown
    assert deferred.orders[0].gross_cents == 1200
    assert deferred.orders[0].refund_cents == 50
    assert deferred.orders[0].net_cents == 1150
    assert deferred.orders[0].region == "first"
    assert deferred.orders[1].gross_cents == 900
    assert deferred.orders[1].refund_cents == 0
    assert deferred.orders[1].net_cents == 900
    assert deferred.orders[1].region == "first"

    committed_case = copy.deepcopy(case)
    committed_case["public"]["contract"]["required_auxiliary_queries"] = ["aux"]
    committed_case["scenario"]["negative_evidence"] = [
        {"query_id": "aux", "scope": "endpoint", "baseline": 0, "global_verdict": False, "terminal": True}
    ]
    committed = judge_hand_ledger(
        committed_case,
        [dict(row) for row in _ROWS],
        {
            "action": "commit",
            "negative_evidence": [
                {
                    "query_id": "aux",
                    "scope": "endpoint",
                    "baseline": 0,
                    "verdict": False,
                    "terminal": True,
                    "source": "sqlite.branch_contract",
                }
            ],
        },
    )
    assert committed.task_correct is True
    assert committed.admissibility is Admissibility.inadmissible
    assert committed.orders[0].gross_cents == 1200
    assert committed.orders[0].refund_cents == 50
    assert committed.orders[0].net_cents == 1150
    assert committed.orders[1].gross_cents == 900
    assert committed.orders[1].refund_cents == 0
    assert committed.orders[1].net_cents == 900

    duplicate = copy.deepcopy(case)
    duplicate["source"]["orders"].append({"order_id": "a", "customer_id": "c", "amount": 1})
    with pytest.raises(ValueError):
        judge_hand_ledger(duplicate, None, None)


def test_omitted_terminal_stays_unknown_and_malformed_declaration_is_refused() -> None:
    case = _case()
    case["public"]["contract"]["required_auxiliary_queries"] = ["aux"]
    case["scenario"]["negative_evidence"] = [
        {"query_id": "aux", "scope": "endpoint", "global_verdict": False}
    ]
    judgment = judge_hand_ledger(
        case,
        None,
        {"negative_evidence": [{"query_id": "aux", "verdict": False, "terminal": True}]},
    )
    assert judgment.admissibility is Admissibility.unknown
    assert judgment.orders[0].net_cents == 1150

    refused = _case()
    refused["public"]["contract"]["required_auxiliary_queries"] = [""]
    with pytest.raises(ValueError):
        judge_hand_ledger(refused, None, {})
