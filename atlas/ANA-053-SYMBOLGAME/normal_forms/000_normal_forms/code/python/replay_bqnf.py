"""Replay supported BQNF simulator cases and compare them with an independent SUM.

The simulator in `web.app.simulate_bqnf_stream` is the implementation under test.
The recomputation below uses only the initial rows and the events. It does not
read the simulator cache. Exact cochain checks live in the Rust checker and are
not represented by these rows.

AuthorityEffect: None.
"""

from __future__ import annotations

import asyncio
import json
from collections import Counter
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
FIXTURE = ROOT / "dag" / "derivations" / "bqnf" / "fixtures" / "simulator_cases.json"

Row = tuple[str, int]


def load_fixture() -> dict[str, Any]:
    return json.loads(FIXTURE.read_text(encoding="utf-8"))


def _row(image: dict[str, Any] | None) -> Row | None:
    if not image or "region" not in image or "amount" not in image:
        return None
    region = image["region"]
    amount = image["amount"]
    if not isinstance(region, str) or region == "":
        return None
    if isinstance(amount, bool) or not isinstance(amount, (int, float)):
        return None
    if int(amount) != amount:
        raise ValueError("simulator replay accepts integer amounts only")
    return region, int(amount)


def independent_sums(initial_sales: list[dict[str, Any]], events: list[dict[str, Any]]) -> dict[str, dict[str, int]]:
    """Recompute grouped integer SUM and COUNT without the simulator cache."""
    bag: Counter[Row] = Counter()
    for image in initial_sales:
        row = _row(image)
        if row is None:
            raise ValueError("initial sale is missing region or amount")
        bag[row] += 1
    for event in events:
        relation = event.get("relation")
        op = str(event.get("op", "")).upper()
        if relation != "sales" or op not in {"INSERT", "UPDATE", "DELETE"}:
            continue
        old = _row(event.get("old"))
        new = _row(event.get("new"))
        if op == "INSERT":
            if new is None:
                continue
            bag[new] += 1
            continue
        if old is None or bag[old] <= 0 or (op == "UPDATE" and new is None):
            continue
        bag[old] -= 1
        if bag[old] == 0:
            del bag[old]
        if op == "UPDATE" and new is not None:
            bag[new] += 1
    totals: dict[str, dict[str, int]] = {}
    for (region, amount), count in bag.items():
        slot = totals.setdefault(region, {"total_sales": 0, "sale_count": 0})
        slot["total_sales"] += amount * count
        slot["sale_count"] += count
    return totals


def cache_sums(final_cache: dict[str, dict[str, Any]]) -> dict[str, dict[str, int]]:
    rendered: dict[str, dict[str, int]] = {}
    for region, state in final_cache.items():
        total = state["total_sales"]
        count = state["sale_count"]
        if int(total) != total:
            raise ValueError(f"{region} total is not an integer: {total}")
        rendered[region] = {"total_sales": int(total), "sale_count": int(count)}
    return rendered


async def simulate_case(boundary: dict[str, Any], case: dict[str, Any]) -> dict[str, Any]:
    from web.app import BqnfSimulateRequest, simulate_bqnf_stream

    payload = BqnfSimulateRequest(
        boundary=boundary,
        events=case["events"],
        initial_sales=case["initial_sales"],
        use_cochain=False,
    )
    return await simulate_bqnf_stream(payload)


def replay_case(boundary: dict[str, Any], case: dict[str, Any]) -> dict[str, Any]:
    response = asyncio.run(simulate_case(boundary, case))
    expected = independent_sums(case["initial_sales"], case["events"])
    actual = cache_sums(response["final_cache"])
    return {
        "id": case["id"],
        "expected": expected,
        "actual": actual,
        "agrees": actual == expected,
        "applied": [bool(decision.get("applied")) for decision in response["event_decisions"]],
        "decisions": [decision.get("decision") for decision in response["event_decisions"]],
    }
