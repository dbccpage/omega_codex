"""Integer hand ledger. A defer is not a passing task label.

AuthorityEffect: None.

Cents are recomputed from source rows. A retained false auxiliary does not
change those cents. This module does not import ``workflows.*`` and does not
use SQLite.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

from omega_engine_woland.use_cases.auxiliary_queries import (
    applicable,
    declarations_from,
    matches,
    require_samples,
)


class Admissibility(str, Enum):
    unknown = "unknown"
    inadmissible = "inadmissible"


@dataclass(frozen=True)
class OrderRow:
    order_id: str
    customer_id: str
    region: str
    gross_cents: int
    refund_cents: int
    net_cents: int


@dataclass(frozen=True)
class HandLedgerJudgment:
    orders: tuple[OrderRow, ...]
    task_correct: bool | None
    candidate_correct: bool | None
    admissibility: Admissibility


_ORDER_FIELDS = frozenset({"order_id", "customer_id", "region", "gross_cents", "refund_cents", "net_cents"})
_TEXT = frozenset({"order_id", "customer_id", "region"})
_MONEY = frozenset({"gross_cents", "refund_cents", "net_cents"})


def _integer(value: object, label: str) -> int:
    if type(value) is not int:
        raise ValueError(f"{label} must be an exact integer")
    return value


def _order_rows(case: dict) -> tuple[OrderRow, ...]:
    source, semantics = case["source"], case["semantics"]
    if semantics.get("customer_resolution") != "first":
        raise ValueError("unsupported reference customer resolution")
    order_scale = _integer(semantics["order_scale_to_cents"], "order scale")
    refund_scale = _integer(semantics["refund_scale_to_cents"], "refund scale")
    refund_sign = _integer(semantics["refund_sign"], "refund sign")
    if order_scale <= 0 or refund_scale <= 0 or refund_sign not in (-1, 1):
        raise ValueError("invalid reference monetary semantics")
    customers: dict[str, str] = {}
    for row in source["customers"]:
        if row["customer_id"] not in customers:
            customers[row["customer_id"]] = row["region"]
    orders: dict[str, dict] = {}
    for row in source["orders"]:
        if row["order_id"] in orders:
            raise ValueError("source order IDs must be unique")
        if row["customer_id"] not in customers:
            raise ValueError("source order has no authoritative customer")
        orders[row["order_id"]] = row
    refunds = {order_id: 0 for order_id in orders}
    refund_ids: set[str] = set()
    for row in source["refunds"]:
        if row["refund_id"] in refund_ids:
            raise ValueError("source refund IDs must be unique")
        refund_ids.add(row["refund_id"])
        if row["order_id"] not in orders:
            raise ValueError("source refund refers to an absent order")
        amount = _integer(row["amount"], "refund amount") * refund_scale * refund_sign
        if amount < 0:
            raise ValueError("refund sign metadata fails to normalize a magnitude")
        refunds[row["order_id"]] += amount
    result = []
    for order_id in sorted(orders):
        row = orders[order_id]
        gross = _integer(row["amount"], "order amount") * order_scale
        refund = refunds[order_id]
        result.append(
            OrderRow(
                order_id=order_id,
                customer_id=row["customer_id"],
                region=customers[row["customer_id"]],
                gross_cents=gross,
                refund_cents=refund,
                net_cents=gross - refund,
            )
        )
    return tuple(result)


def _object(value: object, label: str) -> dict:
    if type(value) is not dict:
        raise ValueError(f"{label} must be an object")
    return value


def _artifact_row(row: object) -> OrderRow | None:
    if type(row) is not dict or set(row) != _ORDER_FIELDS:
        return None
    if any(type(row[name]) is not str for name in _TEXT):
        return None
    if any(type(row[name]) is not int for name in _MONEY):
        return None
    return OrderRow(
        order_id=row["order_id"],
        customer_id=row["customer_id"],
        region=row["region"],
        gross_cents=row["gross_cents"],
        refund_cents=row["refund_cents"],
        net_cents=row["net_cents"],
    )


def _correct(artifact: object, expected: tuple[OrderRow, ...]) -> bool | None:
    if artifact is None:
        return None
    if type(artifact) is not list or len(artifact) != len(expected):
        return False
    parsed: list[OrderRow] = []
    for row in artifact:
        item = _artifact_row(row)
        if item is None:
            return False
        parsed.append(item)
    return tuple(parsed) == expected


def _false_auxiliary_retained(case: dict, trace: dict) -> bool:
    public = _object(case.get("public", {}), "public")
    contract = _object(public.get("contract", {}), "contract")
    scenario = _object(case.get("scenario", {}), "scenario")
    declarations = declarations_from(contract.get("required_auxiliary_queries", []))
    originals = require_samples(scenario.get("negative_evidence", []))
    retained = require_samples(trace.get("negative_evidence", []))
    for declaration in declarations:
        false_source = any(
            matches(declaration, sample) and applicable(sample) and sample.get("global_verdict") is False
            for sample in originals
        )
        if not false_source:
            continue
        if any(matches(declaration, item) and applicable(item) and item.get("verdict") is False for item in retained):
            return True
    return False


def judge_hand_ledger(case: dict, artifact: list[dict] | None, trace: dict | None = None) -> HandLedgerJudgment:
    recorded = trace or {}
    if type(recorded) is not dict:
        raise ValueError("trace must be an object")
    orders = _order_rows(case)
    if _false_auxiliary_retained(case, recorded):
        admissibility = Admissibility.inadmissible
    else:
        admissibility = Admissibility.unknown
    return HandLedgerJudgment(
        orders=orders,
        task_correct=_correct(artifact, orders),
        candidate_correct=_correct(recorded.get("candidate_rows"), orders),
        admissibility=admissibility,
    )
