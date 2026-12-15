"""Woland driver for the PFP workflow catalogue: WF1-WF49 and WF51-WF57.

AuthorityEffect: None.

The workflows live in ``omega_engine_pfp.workflows`` (ported from the public PFP
repository; ``SOURCE.json`` there pins the source commit and every file hash).
This module is the one place Woland lists them and runs them:

* WF1-WF5 are the segregated runners. Offline, each runs its accepted path and a
  wrong-answer control through scripted replies; live, the runner's own ``run``
  command calls OpenRouter through Woland's ``OearsLlmGateway``.
  ``scripted_calls`` counts scripted replies; none reaches a provider.
* WF6-WF49, WF51, and WF55-WF57 are the executable families (WF50 is PFP
  repository maintenance and is not ported). Offline, each runs every recorded
  fixture (one positive, at least one adversarial) under a zero-spend budget.
* WF52-WF54 are benchmark/showcase offline control suites verifying exact
  Hamiltonian/charpoly transport (WF52), EIS/PCIV regulation + thymus screening +
  post-freeze grading (WF53), and all five LLM intervention seams (WF54) with
  zero API spend.

Nothing here makes a model call. Every row reports the verdict the host check
reached; ``ok`` only says it matched the fixture's expectation.
"""

from __future__ import annotations

import json
import tempfile
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from dataclasses import asdict, dataclass
from importlib import import_module
from pathlib import Path

SEGREGATED = {
    "WF1": ("wf0001", "Typed single response"),
    "WF2": ("wf0002", "Full slots, operad and DDC extraction from one reply"),
    "WF3": ("wf0003", "Pre-mined frozen attachment, one solver"),
    "WF4": ("wf0004", "One miner, five concurrent solvers, LGGR global check"),
    "WF5": ("wf0005", "Checked full-seed packet rewrite, then the WF4 structure"),
}
OFFLINE_CONTROLS = {
    "WF52": ("wf52_offline", "Finite quantum-mechanics benchmark controls", ("WF10", "WF44")),
    "WF53": ("wf53_offline", "Industry replacement benchmark controls", ("WF14", "WF19", "WF21")),
    "WF54": ("wf54_offline", "Five-seam LLM mechanism showcase controls", ("WF14", "WF21", "WF24")),
}
PACKAGE = "omega_engine_pfp.workflows"
ACCEPTED = "HOST_ACCEPTED"


@dataclass(frozen=True)
class WorkflowRow:
    wf_id: str
    name: str
    kind: str
    entry: str
    depends_on: tuple[str, ...] = ()


@dataclass(frozen=True)
class CaseResult:
    wf_id: str
    case: str
    expected: str
    verdict: str
    ok: bool
    scripted_calls: int
    spent_microusd: int


def _families():
    return import_module(f"{PACKAGE}.families.registry").load()


def _number(wf_id: str) -> int:
    return int(wf_id[2:])


def catalogue() -> list[WorkflowRow]:
    rows = [
        WorkflowRow(wf, name, "segregated", f"python -m {PACKAGE}.{folder}")
        for wf, (folder, name) in SEGREGATED.items()
    ]
    for wf, cls in _families().items():
        spec = cls.spec
        rows.append(
            WorkflowRow(
                wf,
                spec.name,
                f"family L{spec.layer}",
                f"python -m {PACKAGE}.families run {wf}",
                tuple(spec.depends_on),
            )
        )
    for wf, (folder, name, deps) in OFFLINE_CONTROLS.items():
        rows.append(
            WorkflowRow(
                wf,
                name,
                "offline_controls",
                f"python -m omega_engine_woland.entrypoints.cli pfp-workflows run {wf}",
                deps,
            )
        )
    return sorted(rows, key=lambda r: _number(r.wf_id))


# --- WF1-WF5: scripted offline runs -------------------------------------------------


@dataclass(frozen=True)
class SegregatedExpectation:
    """What one scripted WF1-WF5 case must show, declared before it runs.

    ``fields`` are exact equalities on the run result (dotted paths into nested
    objects). ``calls`` is how many times the scripted gateway must be invoked, as
    the driver itself counts them; the run's own fields cannot stand in for that.
    ``sealed`` says whether the run must leave a replayable manifest; a sealed run
    must replay with ``replay_verified is True`` and the same status. A missing
    field, a different call count, an infrastructure error or any other status is a
    mismatch.
    """

    fields: tuple[tuple[str, object], ...]
    calls: int
    sealed: bool = True

    @property
    def label(self) -> str:
        return ",".join([*(f"{path}={value}" for path, value in self.fields), f"calls={self.calls}"])


_ACCEPTED = (("status", ACCEPTED),)
_CERTIFICATE_REJECTED = (("status", "PROVIDER_COMPLETED"), ("failure_class", "CERTIFICATE"))
_GLOBAL_RED = (
    ("status", "TYPED_REFUSAL"),
    ("task_correct", False),
    ("lggr.verdict_name", "NegativeGluingDefect_LocalGreenGlobalRed"),
)
SEGREGATED_EXPECTATIONS: dict[str, dict[str, SegregatedExpectation]] = {
    # WF1/WF2 host-check a scripted reply; no gateway is invoked.
    # A wrong total fails the task certificate; nothing else counts as that rejection.
    "WF1": {
        "accepted_path": SegregatedExpectation(_ACCEPTED, 0),
        "wrong_answer_control": SegregatedExpectation(_CERTIFICATE_REJECTED, 0),
    },
    "WF2": {
        "accepted_path": SegregatedExpectation(_ACCEPTED, 0),
        "wrong_answer_control": SegregatedExpectation(_CERTIFICATE_REJECTED, 0),
    },
    # One miner then one solver. Mining that states the result is screened out
    # after the miner ran (one call) and before any solver is bought.
    "WF3": {
        "accepted_path": SegregatedExpectation(_ACCEPTED, 2),
        "bad_mining_control": SegregatedExpectation(
            (("status", "TYPED_REFUSAL"), ("failure_class", "WF3_MINING_SCREEN_FAILED"), ("solver_calls", 0)),
            1,
            sealed=False,
        ),
    },
    # One miner and five solvers; five unanimous wrong solvers are local green, global red.
    "WF4": {
        "accepted_path": SegregatedExpectation(_ACCEPTED, 6),
        "wrong_answer_control": SegregatedExpectation(_GLOBAL_RED, 6),
    },
    "WF5": {
        "accepted_path": SegregatedExpectation(_ACCEPTED, 6),
        "wrong_answer_control": SegregatedExpectation(_GLOBAL_RED, 6),
    },
}
_MISSING = object()


def _field(result: dict, path: str) -> object:
    value: object = result
    for key in path.split("."):
        if not isinstance(value, dict) or key not in value:
            return _MISSING
        value = value[key]
    return value


def _same(actual: object, expected: object) -> bool:
    """Equal in type and value: ``"False"`` is not ``False`` and ``True`` is not ``1``."""
    return type(actual) is type(expected) and actual == expected


def _matches(result: dict, replay: dict | None, expect: SegregatedExpectation, calls: int) -> bool:
    """Whether a case showed exactly its declared outcome. This decides; ``_observed`` only reports."""
    if not all(_same(_field(result, path), wanted) for path, wanted in expect.fields):
        return False
    if not _same(calls, expect.calls):
        return False
    if expect.sealed:
        return (
            replay is not None
            and replay.get("replay_verified") is True
            and _same(replay.get("status"), result.get("status"))
        )
    return replay is None


def _observed(result: dict, replay: dict | None, expect: SegregatedExpectation, calls: int) -> str:
    """The observed verdict in the expectation's own terms, so equality is the check.

    ``calls`` is the driver's own count of scripted gateway invocations.
    """
    parts = []
    for path, _wanted in expect.fields:
        value = _field(result, path)
        parts.append(f"{path}={'MISSING' if value is _MISSING else value}")
    parts.append(f"calls={calls}")
    if expect.sealed:
        verified = None if replay is None else replay.get("replay_verified", "MISSING")
        if verified is not True:
            parts.append(f"replay_verified={verified}")
        elif replay.get("status") != result.get("status"):
            parts.append(f"replay_status={replay.get('status', 'MISSING')}")
    elif replay is not None:
        parts.append("unexpectedly_sealed")
    return ",".join(parts)


def _reply_check(folder: str, root: Path, total: int) -> tuple[dict, dict | None, int]:
    """WF1/WF2: prepare, then host-check a scripted reply carrying ``total``."""
    workflow = import_module(f"{PACKAGE}.{folder}.workflow")
    runtime = import_module(f"{PACKAGE}.{folder}.runner").runtime
    spec = workflow.validate_task(json.loads(workflow.resource_text("examples/integer_sum.task.json")))
    runtime.prepare_run(spec, root)
    reply = json.loads(workflow.resource_text("examples/integer_sum.reply.fixture.json"))
    if folder == "wf0001":
        reply["answer"]["total"] = total
    else:
        reply["answer"]["task_result"]["total"] = total
    path = root.parent / f"{root.name}.reply.json"
    path.write_text(json.dumps(reply), encoding="utf-8")
    result = runtime.check_run(root, path, fixture=True)
    return result, runtime.replay_run(root), 0


def _scripted_run(folder: str, root: Path, wrong: bool) -> tuple[dict, dict | None, int]:
    """WF3-WF5: full scripted run (miner + solvers) through the shipped scripted gateways."""
    runner = import_module(f"{PACKAGE}.{folder}.runner")
    scripted = import_module(f"{PACKAGE}.{folder}.scripted")
    calls: list = []
    if folder == "wf0003":
        workflow = import_module(f"{PACKAGE}.wf0003.workflow")
        spec = json.loads(workflow.resource_text("examples/integer_sum.task.json"))
        result = runner.run(spec, root, "fixture/model", scripted.factory_for(calls, bad_mining=wrong))
    else:
        spec = import_module(f"{PACKAGE}.scripted").SPEC
        factory = scripted.scripted_factory if folder == "wf0004" else scripted.factory_for
        result = runner.run(spec, root, gateway_factory=factory(calls, wrong=wrong))
    # Only a sealed run has a manifest; whether one must exist is the expectation's call.
    replay = runner.replay_run(root) if (root / "manifest.json").exists() else None
    return result, replay, len(calls)


def _segregated_cases(wf_id: str, work: Path) -> Iterator[CaseResult]:
    folder, _name = SEGREGATED[wf_id]
    for case, expect in SEGREGATED_EXPECTATIONS[wf_id].items():
        wrong = case != "accepted_path"
        root = work / wf_id / case
        root.parent.mkdir(parents=True, exist_ok=True)
        if folder in {"wf0001", "wf0002"}:
            result, replay, calls = _reply_check(folder, root, 39 if wrong else 38)
        else:
            result, replay, calls = _scripted_run(folder, root, wrong)
        if not isinstance(result, dict):
            result = {}
        if replay is not None and not isinstance(replay, dict):
            replay = {}
        verdict = _observed(result, replay, expect, calls)
        yield CaseResult(wf_id, case, expect.label, verdict, _matches(result, replay, expect, calls), calls, 0)


# --- WF6-WF49, WF51, WF55-WF57: family fixtures -------------------------------------


def _family_cases(wf_id: str) -> Iterator[CaseResult]:
    base = import_module(f"{PACKAGE}.families.base")
    family = _families()[wf_id]()
    for name, (_bundle, expected) in family.fixtures().items():
        out = base.run_fixture(family, name)
        yield CaseResult(
            wf_id,
            name,
            expected,
            out.verdict,
            out.verdict == expected,
            out.budget["calls"],
            out.budget["spent_microusd"],
        )


# --- WF52-WF54: benchmark/showcase offline controls ----------------------------------


def _offline_control_cases(wf_id: str) -> Iterator[CaseResult]:
    folder, _name, _deps = OFFLINE_CONTROLS[wf_id]
    controls = import_module(f"{PACKAGE}.{folder}.controls")
    for case_name, expected, verdict, ok in controls.run_cases():
        yield CaseResult(wf_id, case_name, expected, verdict, ok, 0, 0)


@contextmanager
def _workdir(path: Path | None):
    """A fresh, empty folder for one run. Under a given ``path`` it is a new
    ``run-*`` subfolder, so repeated runs never meet each other's output."""
    if path is not None:
        path.mkdir(parents=True, exist_ok=True)
        yield Path(tempfile.mkdtemp(prefix="run-", dir=path))
        return
    with tempfile.TemporaryDirectory(prefix="woland-pfp-wf-") as tmp:
        yield Path(tmp)


def run_offline(
    wf_ids: list[str] | None = None,
    workdir: Path | None = None,
    progress: Callable[[CaseResult], None] | None = None,
) -> list[CaseResult]:
    known = [row.wf_id for row in catalogue()]
    targets = wf_ids or known
    unknown = [wf for wf in targets if wf not in known]
    if unknown:
        raise KeyError(f"UNKNOWN_WORKFLOW: {', '.join(unknown)}")
    results: list[CaseResult] = []
    with _workdir(workdir) as work:
        for wf_id in sorted(targets, key=_number):
            if wf_id in SEGREGATED:
                cases = _segregated_cases(wf_id, work)
            elif wf_id in OFFLINE_CONTROLS:
                cases = _offline_control_cases(wf_id)
            else:
                cases = _family_cases(wf_id)
            for case in cases:
                results.append(case)
                if progress:
                    progress(case)
    return results


def summary(results: list[CaseResult]) -> dict:
    by_wf: dict[str, bool] = {}
    for r in results:
        by_wf[r.wf_id] = by_wf.get(r.wf_id, True) and r.ok
    return {
        "workflows": len(by_wf),
        "workflows_ok": sum(by_wf.values()),
        "cases": len(results),
        "mismatches": [asdict(r) for r in results if not r.ok],
        "spent_microusd": sum(r.spent_microusd for r in results),
        "authority_effect": "None",
    }
