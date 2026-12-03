"""RH continuum work program — status engine.

AuthorityEffect: None. This module reports. It runs no experiment, writes no
receipt, and cannot authorize anything.

WHY THIS EXISTS
---------------
The estate's failure mode was never a shortage of plans. It was plans whose
`status` column was maintained by hand, so a step could read done while its
evidence had been deleted, renamed, or never written. `rh_work_program.yaml` has
no status field for exactly that reason: a step's status is computed here, from
artifacts on disk, every time it is asked for.

TWO REFUSALS
------------
1. **Cannot mint authority.** Each step names a packet; authority comes only from
   `check_rh_derivation_allowed`, which reads operator_authority.yaml, rh_stop and
   rh_night_state from the package root. Editing the program file grants nothing.
   A step whose packet is unauthorized reports BLOCKED_BY_AUTHORITY and stays
   there until a human edits the authority file.

2. **Cannot mark done.** There is no API to set a status. `DONE` is returned only
   when every acceptance predicate evaluates true against the tree as it is now.

The runner keeps no history, so "not started" and "regressed" have to be readable
from a single snapshot. They are, because a failing predicate carries which kind of
failure it was: a **missing** artifact or field means the work has not been done
(READY), while an artifact that is present and holds the wrong value means the
evidence contradicts what was required (FAILED_ACCEPTANCE). A contradiction
anywhere in a step earns the louder state even alongside absences, because a
committed artifact asserting something false deserves more attention than work
nobody has started.

Malformed program files fail closed via the Ω4 loader rather than degrading to an
empty program, because an empty program is all-green.
"""

from __future__ import annotations

import fnmatch
import json
from dataclasses import dataclass, field
from enum import Enum
from pathlib import Path
from typing import Any, Callable, Iterable, Sequence

from .authority_gate import Terminal, check_rh_derivation_allowed
from .claim_state_compiler import ClaimStateCompileError, _load_yaml_strict
from .review_assessments import EXPECTED_REVIEW_STEPS, ReviewAssessmentError, check_review_step

PROGRAM_FILENAME = "rh_work_program.yaml"


class Status(str, Enum):
    DONE = "DONE"
    READY = "READY"
    BLOCKED_BY_DEPS = "BLOCKED_BY_DEPS"
    BLOCKED_BY_AUTHORITY = "BLOCKED_BY_AUTHORITY"
    FAILED_ACCEPTANCE = "FAILED_ACCEPTANCE"


class WorkProgramError(Exception):
    """Typed terminal for program load/shape failures."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}")


def _one_of(actual: Any, allowed: Any) -> bool:
    if not isinstance(allowed, list) or not allowed:
        raise TypeError("one_of requires a non-empty YAML list")
    return actual in allowed


OPS: dict[str, Callable[[Any, Any], bool]] = {
    "eq": lambda a, b: a == b,
    "ne": lambda a, b: a != b,
    "lt": lambda a, b: a < b,
    "lte": lambda a, b: a <= b,
    "gt": lambda a, b: a > b,
    "gte": lambda a, b: a >= b,
    "contains": lambda a, b: b in a,
    "one_of": _one_of,
}

PREDICATE_KINDS = {
    "receipt_exists",
    "receipt_field",
    "receipt_rows_all",
    "file_contains",
    "test_guard",
    "count_glob_field",
    "review_assessment",
}


@dataclass(frozen=True)
class Check:
    """One acceptance predicate's verdict.

    `missing` separates "the artifact or field is not there yet" from "it is there
    and says the wrong thing". That distinction is what lets the runner tell a step
    that has not been started from one whose evidence has regressed, without
    keeping any history and without a hand-maintained status.
    """

    kind: str
    ok: bool
    detail: str
    missing: bool = False


@dataclass
class StepState:
    id: str
    title: str
    packet: str
    needs: tuple[str, ...]
    unblocks: tuple[str, ...]
    effort: str
    decisive: bool
    claim_type_on_discharge: str
    status: Status = Status.READY
    authority: str = ""
    checks: list[Check] = field(default_factory=list)

    @property
    def failing(self) -> list[Check]:
        return [c for c in self.checks if not c.ok]


# --- predicate evaluation --------------------------------------------------


def _dotted(blob: Any, pointer: str) -> Any:
    node = blob
    for part in pointer.split("."):
        if not isinstance(node, dict) or part not in node:
            raise KeyError(pointer)
        node = node[part]
    return node


def _load_json(root: Path, rel: str) -> Any:
    path = root / rel
    if not path.is_file():
        raise FileNotFoundError(rel)
    return json.loads(path.read_text(encoding="utf-8"))


def _check(root: Path, pred: dict[str, Any]) -> Check:
    kind = pred["kind"]  # validated at load time
    try:
        return _CHECKERS[kind](root, pred)
    except FileNotFoundError as exc:
        return Check(kind, False, f"missing artifact: {exc}", missing=True)
    except KeyError as exc:
        return Check(kind, False, f"missing field: {exc}", missing=True)
    except json.JSONDecodeError as exc:
        return Check(kind, False, f"unparseable JSON: {exc}")
    except TypeError as exc:
        return Check(kind, False, f"type error comparing values: {exc}")
    except ReviewAssessmentError as exc:
        return Check(kind, False, str(exc))


def _c_receipt_exists(root: Path, p: dict[str, Any]) -> Check:
    _load_json(root, p["path"])
    return Check("receipt_exists", True, p["path"])


def _c_receipt_field(root: Path, p: dict[str, Any]) -> Check:
    blob = _load_json(root, p["path"])
    got = _dotted(blob, p["pointer"])
    op = OPS[p["op"]]
    ok = bool(op(got, p["value"]))
    return Check(
        "receipt_field",
        ok,
        f"{p['path']}:{p['pointer']} = {got!r} {p['op']} {p['value']!r}",
    )


def _c_receipt_rows_all(root: Path, p: dict[str, Any]) -> Check:
    blob = _load_json(root, p["path"])
    rows = _dotted(blob, p["rows"])
    if not isinstance(rows, list) or not rows:
        return Check(
            "receipt_rows_all", False, f"{p['rows']} is not a non-empty list", missing=True
        )
    op = OPS[p["op"]]
    bad = []
    for i, row in enumerate(rows):
        if not isinstance(row, dict) or p["field"] not in row:
            bad.append(f"row {i}: no field {p['field']!r}")
            continue
        if not op(row[p["field"]], p["value"]):
            bad.append(f"row {i}: {row[p['field']]!r}")
    ok = not bad
    detail = f"{len(rows)} rows of {p['rows']}.{p['field']} {p['op']} {p['value']!r}"
    if bad:
        detail += " -- failing: " + "; ".join(bad[:4])
    return Check("receipt_rows_all", ok, detail)


def _c_file_contains(root: Path, p: dict[str, Any]) -> Check:
    path = root / p["path"]
    if not path.is_file():
        raise FileNotFoundError(p["path"])
    ok = p["text"] in path.read_text(encoding="utf-8")
    # Absent text is prose not yet written, not evidence that contradicts.
    return Check("file_contains", ok, f"{p['path']} contains {p['text']!r}", missing=not ok)


def _c_test_guard(root: Path, p: dict[str, Any]) -> Check:
    """The named test function must exist.

    Existence only. Whether it passes is the suite's job, and the suite must be
    green to commit. Running pytest here would recurse -- this module is itself
    under test -- and would let a slow check quietly become an unrun one.
    """
    path = root / p["path"]
    if not path.is_file():
        raise FileNotFoundError(p["path"])
    text = path.read_text(encoding="utf-8")
    ok = f"def {p['name']}(" in text
    # An unwritten guard is absence, not contradiction.
    return Check("test_guard", ok, f"{p['path']}::{p['name']}", missing=not ok)


def _c_count_glob_field(root: Path, p: dict[str, Any]) -> Check:
    pattern = p["glob"]
    parent, _, leaf = pattern.rpartition("/")
    base = root / parent if parent else root
    actual = len([q for q in base.iterdir() if fnmatch.fnmatch(q.name, leaf)]) if base.is_dir() else 0
    recorded = _dotted(_load_yaml_strict(root / p["path"]), p["pointer"])
    ok = actual == recorded
    return Check(
        "count_glob_field",
        ok,
        f"{pattern}: tree has {actual}, {p['path']}:{p['pointer']} records {recorded}",
    )


def _c_review_assessment(root: Path, p: dict[str, Any]) -> Check:
    ok, detail = check_review_step(root, p["step"])
    return Check("review_assessment", ok, detail)


_CHECKERS: dict[str, Callable[[Path, dict[str, Any]], Check]] = {
    "review_assessment": _c_review_assessment,
    "receipt_exists": _c_receipt_exists,
    "receipt_field": _c_receipt_field,
    "receipt_rows_all": _c_receipt_rows_all,
    "file_contains": _c_file_contains,
    "test_guard": _c_test_guard,
    "count_glob_field": _c_count_glob_field,
}


# --- program ---------------------------------------------------------------


def load_program(root: Path) -> list[dict[str, Any]]:
    """Load and shape-check the program. Fails closed."""
    try:
        data = _load_yaml_strict(root / PROGRAM_FILENAME)
    except ClaimStateCompileError as exc:
        raise WorkProgramError(exc.code, exc.detail) from exc

    steps = data.get("steps")
    if not isinstance(steps, list) or not steps:
        raise WorkProgramError("NO_STEPS", "program declares no steps")

    seen: set[str] = set()
    for step in steps:
        if not isinstance(step, dict):
            raise WorkProgramError("STEP_NOT_MAPPING", repr(step)[:80])
        for required in ("id", "title", "packet", "acceptance"):
            if required not in step:
                raise WorkProgramError(
                    "STEP_MISSING_FIELD", f"{step.get('id', '?')} lacks {required!r}"
                )
        if step["id"] in seen:
            raise WorkProgramError("DUPLICATE_STEP_ID", step["id"])
        seen.add(step["id"])
        if not step["acceptance"]:
            # A step with no acceptance predicate would be vacuously DONE.
            raise WorkProgramError("EMPTY_ACCEPTANCE", step["id"])
        for pred in step["acceptance"]:
            if not isinstance(pred, dict) or pred.get("kind") not in PREDICATE_KINDS:
                # A typo'd kind must stop the whole program, not quietly drop out of
                # one step's conjunction and leave it a predicate short.
                raise WorkProgramError(
                    "UNKNOWN_PREDICATE_KIND",
                    f"{step['id']}: {pred.get('kind') if isinstance(pred, dict) else pred!r}",
                )

    if data.get("program_id") == "RH-CONTINUUM-LEDGER-1":
        missing_reviewed = EXPECTED_REVIEW_STEPS - seen
        if missing_reviewed:
            raise WorkProgramError("MISSING_REVIEWED_STEPS", ", ".join(sorted(missing_reviewed)))
        for step in steps:
            reviews = [p for p in step["acceptance"] if p["kind"] == "review_assessment"]
            if step["id"] in EXPECTED_REVIEW_STEPS:
                if len(reviews) != 1 or reviews[0].get("step") != step["id"]:
                    raise WorkProgramError("REQUIRED_REVIEW_PREDICATE", step["id"])
                if len(step["acceptance"]) == 1:
                    raise WorkProgramError("REVIEW_REPLACES_ACCEPTANCE", step["id"])
            elif reviews:
                raise WorkProgramError("UNEXPECTED_REVIEW_PREDICATE", step["id"])

    for step in steps:
        for dep in step.get("needs", []) or []:
            if dep not in seen:
                raise WorkProgramError(
                    "UNKNOWN_DEPENDENCY", f"{step['id']} needs {dep!r}, which is not a step"
                )
    _assert_acyclic(steps)
    return steps


def _assert_acyclic(steps: Sequence[dict[str, Any]]) -> None:
    needs = {s["id"]: list(s.get("needs", []) or []) for s in steps}
    colour: dict[str, int] = {}

    def visit(node: str, trail: list[str]) -> None:
        state = colour.get(node, 0)
        if state == 1:
            cycle = trail[trail.index(node):] + [node]
            raise WorkProgramError("DEPENDENCY_CYCLE", " -> ".join(cycle))
        if state == 2:
            return
        colour[node] = 1
        for dep in needs[node]:
            visit(dep, trail + [node])
        colour[node] = 2

    for step_id in needs:
        visit(step_id, [])


def evaluate(root: Path, *, consult_authority: bool = True) -> list[StepState]:
    """Compute every step's status from the tree and the authority gate."""
    steps = load_program(root)
    by_id: dict[str, StepState] = {}
    order: list[StepState] = []

    for raw in steps:
        st = StepState(
            id=raw["id"],
            title=raw["title"],
            packet=raw["packet"],
            needs=tuple(raw.get("needs", []) or []),
            unblocks=tuple(raw.get("unblocks", []) or []),
            effort=str(raw.get("effort", "")),
            decisive=bool(raw.get("decisive", False)),
            claim_type_on_discharge=str(raw.get("claim_type_on_discharge", "")),
        )
        st.checks = [_check(root, pred) for pred in raw["acceptance"]]
        by_id[st.id] = st
        order.append(st)

    # Evaluate dependencies recursively, not in YAML order. Old receipt flags
    # cannot keep a dependent DONE after a prerequisite has been withdrawn.
    evaluated: set[str] = set()

    def resolve(step_id: str) -> None:
        if step_id in evaluated:
            return
        st = by_id[step_id]
        for dep in st.needs:
            resolve(dep)
        if consult_authority:
            result = check_rh_derivation_allowed(root, packet_id=st.packet)
            st.authority = result.reason
            if result.terminal is not Terminal.AUTHORIZED:
                st.status = Status.BLOCKED_BY_AUTHORITY
                evaluated.add(step_id)
                return
        unmet = [d for d in st.needs if by_id[d].status is not Status.DONE]
        if unmet:
            st.status = Status.BLOCKED_BY_DEPS
            st.authority = "needs: " + ", ".join(unmet)
        elif all(c.ok for c in st.checks):
            st.status = Status.DONE
        elif any(not c.ok and not c.missing for c in st.checks):
            st.status = Status.FAILED_ACCEPTANCE
        else:
            st.status = Status.READY
        evaluated.add(step_id)

    for st in order:
        resolve(st.id)

    return order


def ready_steps(states: Iterable[StepState]) -> list[StepState]:
    """Runnable new work and repairs whose dependencies/authority are satisfied."""
    return [s for s in states if s.status in {Status.READY, Status.FAILED_ACCEPTANCE}]


def critical_path(states: Sequence[StepState]) -> list[str]:
    """Longest chain of not-yet-done steps, by dependency depth."""
    by_id = {s.id: s for s in states}
    memo: dict[str, list[str]] = {}

    def chain(node: str) -> list[str]:
        if node in memo:
            return memo[node]
        st = by_id[node]
        if st.status is Status.DONE:
            memo[node] = []
            return memo[node]
        best: list[str] = []
        for dep in st.needs:
            cand = chain(dep)
            if len(cand) > len(best):
                best = cand
        memo[node] = best + [node]
        return memo[node]

    longest: list[str] = []
    for st in states:
        cand = chain(st.id)
        if len(cand) > len(longest):
            longest = cand
    return longest
