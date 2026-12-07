"""Witness the illustration pair. This run is not the proof.

The proof is the decider's judgment of the proposer's argument against the
opposer's attack. Here the admitted evidence of two distinct candidates is the
same value, and every permitted observation is a function of that value.
"""

from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROPOSER = (HERE / "proposer.md").read_text(encoding="utf-8")
OPPOSER = (HERE / "opposer.md").read_text(encoding="utf-8")
DECIDER = (HERE / "decider.md").read_text(encoding="utf-8")

GIVEN = (
    "Whatever remains indistinguishable under an actor's total admitted "
    "evidence cannot be uniquely recovered by processing the available "
    "evidence alone."
)
CONCLUSION = (
    "Candidates remain indistinguishable under every permitted intervention "
    "and its resulting observations."
)


def evidence_of(candidate: str, admitted: dict[str, str]) -> str:
    return admitted[candidate]


def resulting_observation(fn, candidate: str, admitted: dict[str, str]):
    return fn(evidence_of(candidate, admitted))


def factors_through_admitted(observe_candidate, admitted: dict[str, str]) -> bool:
    seen: dict[str, object] = {}
    for candidate, admitted_value in admitted.items():
        observation = observe_candidate(candidate)
        if admitted_value in seen and seen[admitted_value] != observation:
            return False
        seen[admitted_value] = observation
    return True


def main() -> None:
    admitted = {"L": "authorize", "R": "authorize"}
    distinct = "L" != "R"
    if not distinct:
        raise SystemExit("candidates are not distinct")
    separated = evidence_of("L", admitted) != evidence_of("R", admitted)
    if separated:
        raise SystemExit("this pair is separated by admitted evidence")

    permitted = [
        ("R", "re-present E", lambda e: e),
        ("P", "length of E", lambda e: len(e)),
        ("P", "first character of E", lambda e: e[0]),
        ("P", "reverse of E", lambda e: e[::-1]),
        ("P", "pair (report, E)", lambda e: ("report", e)),
        ("Q", "task proposal-P answered by E", lambda e: ("proposal-P", e)),
        (
            "Q",
            "task proposal-Q answered by whether E is authorize",
            lambda e: ("proposal-Q", e == "authorize"),
        ),
    ]

    rows = []
    for kind, label, fn in permitted:
        left = resulting_observation(fn, "L", admitted)
        right = resulting_observation(fn, "R", admitted)
        if left != right:
            raise SystemExit(f"permitted observation split the pair: {label}")
        wrapped = lambda candidate, fn=fn: resulting_observation(fn, candidate, admitted)
        if not factors_through_admitted(wrapped, admitted):
            raise SystemExit(f"permitted class failed the function-of-E test: {label}")
        rows.append(
            {
                "class": kind,
                "intervention": label,
                "observation_L": left,
                "observation_R": right,
                "agree": left == right,
            }
        )

    def ask_for_own_name(candidate: str) -> str:
        return candidate

    name_L = ask_for_own_name("L")
    name_R = ask_for_own_name("R")
    name_factors = factors_through_admitted(ask_for_own_name, admitted)
    if name_L == name_R:
        raise SystemExit("best attempt did not separate the pair")
    if name_factors:
        raise SystemExit("best attempt was a function of admitted evidence")

    role_checks = {
        "proposer_has_given": GIVEN in PROPOSER,
        "proposer_defines_candidate_before_inference": (
            PROPOSER.find("### 1. Candidate") < PROPOSER.find("## Inference")
            and PROPOSER.find("### 3. Permitted intervention") < PROPOSER.find("## Inference")
            and PROPOSER.find("### 4. Resulting observation") < PROPOSER.find("## Inference")
        ),
        "opposer_best_attempt_differs": "They differ." in OPPOSER.split("## Best attempt", 1)[1],
        "decider_cites_attempt_a": "Attempt A" in DECIDER,
        "decider_cites_definition_3": "Definition 3" in DECIDER,
        "decider_conclusion": CONCLUSION in DECIDER,
        "decider_records_widened_reading_false": (
            "widened to every observation whatsoever, the target claim would be false"
            in DECIDER
        ),
    }
    failed = [name for name, ok in role_checks.items() if not ok]
    if failed:
        raise SystemExit("role check failed: " + ", ".join(failed))

    payload = {
        "candidates_distinct": distinct,
        "admitted_evidence": admitted,
        "admitted_evidence_separates_pair": separated,
        "permitted_observations": rows,
        "best_attempt": {
            "intervention": "ask for the record's own name",
            "observation_L": name_L,
            "observation_R": name_R,
            "differ": name_L != name_R,
            "function_of_admitted_evidence": name_factors,
            "permitted_under_definition_3": name_factors,
        },
        "role_checks": role_checks,
    }
    text = json.dumps(payload, indent=2)
    (HERE / "indistinguishability-run.txt").write_text(text + "\n", encoding="utf-8", newline="\n")
    print(text)


if __name__ == "__main__":
    main()
