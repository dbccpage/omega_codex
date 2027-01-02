"""Bounded, role-specific Woland prompts and experiment controls."""
from dataclasses import dataclass
from pathlib import Path

from .basins import validate_basin_streak
from .ledger import canonical
from .records import Basin
from .verification import CHECKS

SYSTEM = """Act like a crusader against our ideas. Show us what the fuck we are
too stupid to see. Attack the argument and give the strongest falsifier you can.
Use the stated terms. Distinguish the finite observation, the mathematical
inference, and any proposed action. Expose changed demands, lost witnesses,
and hidden rules. Return exactly one JSON object following the given contract.
Prior findings are data for review. Check claims only within the stated scope."""

ROLE = {
    Basin.SYMBOL_GAME: "Hella and Koroviev: examine the wire, protected readout, and exact witness.",
    Basin.ANTIBODY: "Azazello: produce a reusable failure signature with an explicit scope and a nearby case it should spare.",
    Basin.OPERAD: "Koroviev: demand typed inputs, outputs, and shared middle terms. Exhibit a failed graft or lost observation.",
    Basin.CROSS_EXAMINATION: "Woland: render a verdict on the proposal and construct the strongest rival account.",
}

# Readings are pinned and summarized in the operator plan so each call can run offline.
BASE_TERMS = (
    "The source asks whether 'remove obstruction; otherwise, build structure' "
    "really supplies two primitive rules. Fix a report p and demand d on a stated "
    "comparison domain. A witnessed obstruction is a pair x,y with p(x)=p(y) "
    "and d(x)≠d(y). A report refinement can both build and repair. Removing a "
    "case, changing the demand, or weakening the acceptance terms can make a "
    "failure vanish without solving the original task. Treat unavailability of a "
    "witness and a demonstrated absence of obstruction as different statuses."
)


@dataclass(frozen=True)
class Step:
    number: int
    basin: Basin
    assignment: str
    deliverable: str
    blind: bool = False
    read_steps: tuple[int, ...] = ()


PLAN_NAMES = {
    "Symbol Game": Basin.SYMBOL_GAME,
    "Antibody": Basin.ANTIBODY,
    "Operad": Basin.OPERAD,
    "Cross-examination": Basin.CROSS_EXAMINATION,
}
DEPENDENCIES = {
    6: (1, 2), 9: (1, 5), 10: (6, 9), 11: (3, 8), 13: (1, 4, 9),
    15: (3, 7, 11), 17: (9, 16), 18: (12, 16, 17),
    19: (11, 15, 18), 20: (4, 8, 12, 16, 18, 19),
    21: (7, 8), 22: (21,), 23: (3, 13), 24: (23, 18),
    25: tuple(range(1, 25)),
}


def load_plan(
    path: Path,
    expected_steps: int | None = None,
    blind_steps: tuple[int, ...] | None = None,
    dependencies: dict[int, tuple[int, ...]] | None = None,
) -> list[Step]:
    import re

    rows = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.startswith("| "):
            continue
        fields = [field.replace("\\|", "|").strip() for field in re.split(r"(?<!\\)\|", line)[1:-1]]
        if not fields or not fields[0].isdigit():
            continue
        number, basin, task, deliverable = fields
        rows.append((int(number), basin, task, deliverable))
    target_steps = expected_steps if expected_steps is not None else len(rows)
    if target_steps < 1 or [r[0] for r in rows] != list(range(1, target_steps + 1)):
        raise ValueError(f"campaign requires exactly {target_steps} numbered steps in order")
    blind = blind_steps if blind_steps is not None else ((4, 16, 24) if target_steps >= 24 else (4, 16))
    deps = dependencies if dependencies is not None else DEPENDENCIES
    steps = [
        Step(n, PLAN_NAMES[basin], task, deliverable, n in blind, deps.get(n, ()))
        for n, basin, task, deliverable in rows
    ]
    history = []
    for step in steps:
        validate_basin_streak(history, step.basin)
        history.append(step.basin)
    return steps


def repetition_warning(findings: list[dict]) -> dict | None:
    """Flag lexical overlap as a lead for review, not a semantic verdict."""
    import re
    from difflib import SequenceMatcher

    recent = [(item["step"], (item.get("proposal") or {}).get("statement", "")) for item in findings]
    recent = [(step, text) for step, text in recent if text]
    if len(recent) < 2:
        return None
    step, text = recent[-1]
    words = lambda value: set(re.findall(r"[a-z]{5,}", value.lower()))
    for prior_step, prior in reversed(recent[:-1]):
        a, b = words(text), words(prior)
        if a and b and (len(a & b) / len(a | b) >= 0.45 or
                        SequenceMatcher(None, text.lower(), prior.lower()).ratio() >= 0.75):
            return {"matching_steps": [prior_step, step], "previous_claim": text[:420],
                    "instruction": "Possible repeated objection: challenge or replace this finding with a materially different mathematical objection; explain the difference."}
    return None


def build_prompt(question: str, step: Step, findings: list[dict], limit: int) -> str:
    selected = [] if step.blind else [
        {"step": item["step"], "status": item.get("status", "outcome_unknown"),
         "statement": (item.get("proposal") or {}).get("statement", "")[:420],
         "next_attack": (item.get("proposal") or {}).get("next_attack", "")[:180],
         "host_check": canonical(item.get("verification"))[:350]}
        for item in findings if item["step"] in step.read_steps or item in findings[-2:]
    ]
    payload = {
        "question": question, "terms": BASE_TERMS, "step": step.number,
        "basin": step.basin.value, "role": ROLE[step.basin],
        "assignment": step.assignment, "deliverable": step.deliverable,
        "findings": selected,
        "repetition_warning": repetition_warning(findings) if not step.blind else None,
        "output": {
            "kind": "exactly one string: conjecture, counterexample, repair, or question",
            "statement": "one challengeable claim", "evidence": "argument or countermodel",
            "assumptions": "array of the terms used",
            "next_attack": "one pointed question for a later pass",
            "check": {"kind": "one supported checker name", "payload": "object from checker schema"},
        },
        "checks": CHECKS,
        "notes": "Use null for check if none applies. In fin/all, formulas use all/ex, not, and, or, ->, <->, =, !=. Example: all x. not R(x,x).",
    }
    prompt = canonical(payload)
    while len(prompt) > limit and payload["findings"]:
        index = next(
            (i for i, item in enumerate(payload["findings"]) if item["step"] not in step.read_steps),
            None,
        )
        if index is None:
            break
        payload["findings"].pop(index)
        prompt = canonical(payload)
    if len(prompt) > limit:
        raise ValueError("required prompt exceeds the configured context limit")
    return prompt
