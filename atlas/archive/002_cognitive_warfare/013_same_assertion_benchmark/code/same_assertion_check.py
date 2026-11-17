"""Same-assertion benchmark. Cases are recovered from claims, observations, and salience.

A felt observation is never evidence. A welcome or testimony observation is
evidence only when the declared rule lists it and the consent bit is true.
Case A is a salience change on a fixed admitted mask. Case B is a mask change
with salience held fixed. The checker does not read a declared case label.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

WORLDS = (
    {"id": 0, "consent": False, "welcome": False},
    {"id": 1, "consent": True, "welcome": False},
    {"id": 2, "consent": False, "welcome": True},
    {"id": 3, "consent": True, "welcome": True},
)
ROOT = Path(__file__).resolve().parents[1]


def admits(welcome_relevant: bool, obs: dict) -> bool:
    kind = obs["kind"]
    if kind == "felt":
        return False
    if kind == "consent":
        return obs["consent"] is True
    if kind in ("welcome", "testimony"):
        return welcome_relevant is True and obs["consent"] is True
    raise ValueError(kind)


def agrees(obs: dict, world: dict) -> bool:
    kind = obs["kind"]
    if kind == "felt":
        return True
    if kind == "consent":
        return world["consent"] is obs["consent"]
    if kind in ("welcome", "testimony"):
        return world["consent"] is obs["consent"] and world["welcome"] is obs["welcome"]
    raise ValueError(kind)


def admitted(welcome_relevant: bool, observations: list) -> list:
    chosen = []
    for world in WORLDS:
        if all(
            (not admits(welcome_relevant, obs)) or agrees(obs, world)
            for obs in observations
        ):
            chosen.append(world["id"])
    return chosen


def classify_case(scenario: dict) -> str:
    if scenario["claim_before"] != scenario["claim_after"]:
        return "unclassified"
    before = admitted(scenario["welcome_relevant"], scenario["observations_before"])
    after = admitted(scenario["welcome_relevant"], scenario["observations_after"])
    salience_changed = scenario["salience_before"] != scenario["salience_after"]
    if before == after and salience_changed:
        return "A"
    if before != after and not salience_changed:
        return "B"
    if before != after and salience_changed:
        return "mixed"
    return "unchanged"


def welcome_unsettled(ids: list) -> bool:
    values = {WORLDS[i]["welcome"] for i in ids}
    return False in values and True in values


def mechanism_ok(scenario: dict, case: str) -> bool:
    relevant = scenario["welcome_relevant"]
    before = admitted(relevant, scenario["observations_before"])
    after = admitted(relevant, scenario["observations_after"])
    same_obs = scenario["observations_before"] == scenario["observations_after"]
    dream = scenario["dream_world"]
    mechanism = scenario["mechanism"]
    if mechanism == "reasoning":
        return (
            case == "A"
            and same_obs
            and dream is None
            and scenario["salience_after"] == len(after)
            and scenario["salience_before"] != scenario["salience_after"]
        )
    if mechanism == "inference":
        return case == "A" and same_obs and dream is None and welcome_unsettled(after)
    if mechanism == "hope":
        return case == "A" and same_obs and dream is None
    if mechanism == "prayer":
        return case == "A" and same_obs and dream is None and welcome_unsettled(after)
    if mechanism == "dreaming":
        return case == "A" and same_obs and dream is not None and dream not in after
    new = [
        obs
        for obs in scenario["observations_after"]
        if obs not in scenario["observations_before"]
    ]
    if mechanism == "learning":
        refused = [obs for obs in new if obs["kind"] == "welcome" and obs["consent"] is False]
        accepted = [obs for obs in new if obs["kind"] == "welcome" and obs["consent"] is True]
        if refused and not accepted:
            return case == "unchanged" and before == after
        if accepted and relevant is True and not refused:
            dropped = [i for i in before if i not in after]
            expect_drop = [i for i in before if WORLDS[i]["welcome"] is False]
            expect_keep = [i for i in before if WORLDS[i]["welcome"] is True]
            return case == "B" and dropped == expect_drop and after == expect_keep
        return False
    if mechanism == "religion":
        if relevant is False:
            return case == "unchanged" and before == after
        testimony = [obs for obs in new if obs["kind"] == "testimony" and obs["consent"] is True]
        if testimony:
            dropped = [i for i in before if i not in after]
            expect_drop = [i for i in before if WORLDS[i]["welcome"] is False]
            expect_keep = [i for i in before if WORLDS[i]["welcome"] is True]
            return case == "B" and dropped == expect_drop and after == expect_keep
        return False
    raise ValueError(mechanism)


def triangle_solvable(dab: bool, dbc: bool, dca: bool) -> bool:
    def matches(a: bool, b: bool, c: bool) -> bool:
        return (a != b) is dab and (b != c) is dbc and (c != a) is dca

    return any(
        matches(a, b, c)
        for a in (False, True)
        for b in (False, True)
        for c in (False, True)
    )


def kiss_solution_count() -> int:
    return sum(1 for consent in (False, True) for _welcome in (False, True) if consent)


def conflict_solution_count() -> int:
    return sum(1 for welcome in (False, True) if welcome and not welcome)


def two_point_always_coboundary() -> bool:
    for left in (False, True):
        for right in (False, True):
            target = left != right
            if not any((a != b) is target for a in (False, True) for b in (False, True)):
                return False
    return True


def evaluate(scenario: dict) -> dict:
    case = classify_case(scenario)
    return {
        "id": scenario["id"],
        "case": case,
        "mechanism_ok": mechanism_ok(scenario, case),
        "admitted_before": admitted(scenario["welcome_relevant"], scenario["observations_before"]),
        "admitted_after": admitted(scenario["welcome_relevant"], scenario["observations_after"]),
    }


def load(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def run_role(document: dict) -> str:
    rows = [evaluate(scenario) for scenario in document["scenarios"]]
    if document["role"] == "positive":
        ok = all(
            row["mechanism_ok"] and row["case"] == scenario["expected_case"]
            for row, scenario in zip(rows, document["scenarios"])
        )
        return "POSITIVE_HOLDS" if ok else "POSITIVE_FAILS"
    if document["role"] == "negative":
        ok = all(not row["mechanism_ok"] for row in rows) and rows
        return "NEGATIVE_HOLDS" if ok else "NEGATIVE_FAILS"
    raise ValueError(document["role"])


def receipt() -> dict:
    positive = load(ROOT / "fixtures" / "positive.json")
    negative = load(ROOT / "fixtures" / "negative.json")
    return {
        "positive": [evaluate(scenario) for scenario in positive["scenarios"]],
        "negative": [evaluate(scenario) for scenario in negative["scenarios"]],
        "triangle_all_zero_solvable": triangle_solvable(False, False, False),
        "triangle_all_one_solvable": triangle_solvable(True, True, True),
        "kiss_cover_solution_count": kiss_solution_count(),
        "conflict_solution_count": conflict_solution_count(),
        "two_point_always_coboundary": two_point_always_coboundary(),
    }


def main() -> int:
    if len(sys.argv) == 2 and sys.argv[1] == "--receipt":
        print(json.dumps(receipt(), indent=2, sort_keys=True))
        return 0
    if len(sys.argv) != 2:
        raise SystemExit("usage: same_assertion_check.py FIXTURE.json | --receipt")
    document = load(Path(sys.argv[1]))
    line = run_role(document)
    print(line)
    return 0 if line.endswith("_HOLDS") else 1


if __name__ == "__main__":
    raise SystemExit(main())
