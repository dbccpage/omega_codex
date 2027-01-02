"""Bounded, role-specific Woland prompts and experiment controls."""
from __future__ import annotations

import json
import re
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


@dataclass(frozen=True)
class PromptPackage:
    prompt: str
    required_steps: tuple[int, ...]
    included_steps: tuple[int, ...]
    omitted_optional_steps: tuple[int, ...]
    omitted_required_steps: tuple[int, ...]
    blind: bool


PLAN_NAMES = {
    "Symbol Game": Basin.SYMBOL_GAME,
    "Antibody": Basin.ANTIBODY,
    "Operad": Basin.OPERAD,
    "Cross-examination": Basin.CROSS_EXAMINATION,
}
# Legacy 20-step Two Rules dependencies only. New experiments must declare
# dependencies and blind flags in a declarative JSON manifest (nano.plan/v1).
LEGACY_TWO_RULES_DEPENDENCIES = {
    6: (1, 2), 9: (1, 5), 10: (6, 9), 11: (3, 8), 13: (1, 4, 9),
    15: (3, 7, 11), 17: (9, 16), 18: (12, 16, 17),
    19: (11, 15, 18), 20: (4, 8, 12, 16, 18, 19),
}
DEPENDENCIES = LEGACY_TWO_RULES_DEPENDENCIES


def _resolve_basin(name: object) -> Basin:
    if isinstance(name, str) and name in PLAN_NAMES:
        return PLAN_NAMES[name]
    if isinstance(name, str):
        for basin in Basin:
            if basin.value == name:
                return basin
    raise ValueError(f"invalid basin name: {name!r}")


def validate_steps(steps: list[Step], *, expected_steps: int | None = None) -> list[Step]:
    """Validate step numbering, basin streak, and acyclic backward dependencies."""
    if not steps:
        raise ValueError("plan requires at least one step")
    numbers = [step.number for step in steps]
    if len(numbers) != len(set(numbers)):
        raise ValueError("plan contains duplicate step numbers")
    target = expected_steps if expected_steps is not None else len(steps)
    if target < 1 or numbers != list(range(1, target + 1)):
        raise ValueError(f"campaign requires exactly {target} numbered steps in order")
    known = set(numbers)
    history: list[Basin] = []
    for step in steps:
        if len(step.read_steps) != len(set(step.read_steps)):
            raise ValueError(f"step {step.number} contains duplicate dependencies")
        for dep in step.read_steps:
            if type(dep) is not int or dep not in known:
                raise ValueError(f"step {step.number} references unknown dependency {dep!r}")
            if dep >= step.number:
                raise ValueError(
                    f"step {step.number} has forward or cyclic dependency {dep}"
                )
        validate_basin_streak(history, step.basin)
        history.append(step.basin)
    return steps


def load_plan_manifest(path: Path) -> tuple[list[Step], dict]:
    """Load a declarative nano.plan/v1 JSON manifest owning steps, blind flags, and deps."""
    raw = json.loads(path.read_text(encoding="utf-8"))
    if not isinstance(raw, dict) or raw.get("schema") != "nano.plan/v1":
        raise ValueError("expected nano.plan/v1 manifest object")
    items = raw.get("steps")
    if not isinstance(items, list) or not items:
        raise ValueError("plan manifest requires a non-empty steps list")
    steps: list[Step] = []
    for idx, item in enumerate(items, start=1):
        if not isinstance(item, dict):
            raise ValueError(f"malformed step entry at index {idx}")
        number = item.get("number")
        if type(number) is not int or number < 1:
            raise ValueError(f"invalid step number at index {idx}: {number!r}")
        basin = _resolve_basin(item.get("basin"))
        assignment = item.get("assignment")
        deliverable = item.get("deliverable")
        if not isinstance(assignment, str) or not assignment.strip():
            raise ValueError(f"step {number} requires a non-empty assignment")
        if not isinstance(deliverable, str) or not deliverable.strip():
            raise ValueError(f"step {number} requires a non-empty deliverable")
        blind = item.get("blind", False)
        if type(blind) is not bool:
            raise ValueError(f"step {number} blind flag must be boolean")
        deps = item.get("dependencies", [])
        if not isinstance(deps, list) or not all(type(d) is int for d in deps):
            raise ValueError(f"step {number} dependencies must be a list of integers")
        steps.append(Step(number, basin, assignment.strip(), deliverable.strip(), blind, tuple(deps)))
    validate_steps(steps)
    return steps, raw


def load_plan_metadata(path: Path) -> dict:
    """Return optional manifest metadata (empty dict for legacy Markdown plans)."""
    if path.suffix.lower() == ".json":
        _, raw = load_plan_manifest(path)
        return raw
    return {}


def load_plan(
    path: Path,
    expected_steps: int | None = None,
    blind_steps: tuple[int, ...] | None = None,
    dependencies: dict[int, tuple[int, ...]] | None = None,
) -> list[Step]:
    """Load a declarative JSON manifest or a legacy 20-step Markdown plan table."""
    if path.suffix.lower() == ".json":
        steps, _ = load_plan_manifest(path)
        if expected_steps is not None:
            validate_steps(steps, expected_steps=expected_steps)
        return steps
    rows = []
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.startswith("| "):
            continue
        fields = [field.replace("\\|", "|").strip() for field in re.split(r"(?<!\\)\|", line)[1:-1]]
        if not fields:
            continue
        if not fields[0].isdigit():
            if fields[0].lower() in {"number", "step"} or set(fields[0]) <= {"-", ":", " "}:
                continue
            continue
        if len(fields) != 4:
            raise ValueError(f"malformed plan row for step {fields[0]}: expected 4 columns, got {len(fields)}")
        number, basin, task, deliverable = fields
        rows.append((int(number), basin, task, deliverable))
    if expected_steps is None and blind_steps is None and dependencies is None:
        if len(rows) != 20:
            raise ValueError(
                "legacy Markdown plans without a nano.plan/v1 manifest are restricted to the "
                "20-step Two Rules campaign; supply a JSON manifest or explicit overrides"
            )
    target_steps = expected_steps if expected_steps is not None else len(rows)
    blind = blind_steps if blind_steps is not None else (4, 16)
    deps = dependencies if dependencies is not None else LEGACY_TWO_RULES_DEPENDENCIES
    steps = [
        Step(n, _resolve_basin(basin), task, deliverable, n in blind, deps.get(n, ()))
        for n, basin, task, deliverable in rows
    ]
    return validate_steps(steps, expected_steps=target_steps)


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


def build_prompt_package(
    question: str,
    step: Step,
    findings: list[dict],
    limit: int,
    *,
    allow_omitted_deps: bool = False,
) -> PromptPackage:
    """Build a prompt separating mandatory dependency evidence from optional context.

    Blind-step rule: when ``step.blind`` is True, declared ``step.read_steps``
    are retained on ``PromptPackage.required_steps`` for provenance, but no prior
    findings or repetition warnings are injected into the prompt.
    """
    if re.match(r"^\s*\[(?:AA|AC)-\d+", step.assignment):
        raise ValueError("Apeiron requires walks/aperion_aleph_walks/walk1/restart.py. Legacy prompt disabled.")
    if step.blind:
        selected = []
        omitted_optional: list[int] = []
        omitted_required: list[int] = []
    else:
        recent_tail = findings[-2:]
        selected = [
            {"step": item["step"], "status": item.get("status", "outcome_unknown"),
             "statement": (item.get("proposal") or {}).get("statement", "")[:420],
             "next_attack": (item.get("proposal") or {}).get("next_attack", "")[:180],
             "host_check": canonical(item.get("verification"))[:350]}
            for item in findings if item["step"] in step.read_steps or item in recent_tail
        ]
        omitted_optional = []
        omitted_required = []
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
        removed = payload["findings"].pop(index)
        omitted_optional.append(removed["step"])
        prompt = canonical(payload)
    if len(prompt) > limit:
        if not allow_omitted_deps:
            raise ValueError(
                f"required prompt for step {step.number} exceeds context limit {limit} "
                f"(len={len(prompt)}); mandatory dependencies cannot be silently dropped"
            )
        while len(prompt) > limit and payload["findings"]:
            removed = payload["findings"].pop(0)
            omitted_required.append(removed["step"])
            prompt = canonical(payload)
        if len(prompt) > limit:
            raise ValueError(
                f"base prompt for step {step.number} exceeds context limit {limit} (len={len(prompt)})"
            )
    included = tuple(item["step"] for item in payload["findings"])
    return PromptPackage(
        prompt=prompt,
        required_steps=step.read_steps,
        included_steps=included,
        omitted_optional_steps=tuple(omitted_optional),
        omitted_required_steps=tuple(omitted_required),
        blind=step.blind,
    )


def build_prompt(question: str, step: Step, findings: list[dict], limit: int) -> str:
    return build_prompt_package(question, step, findings, limit).prompt
