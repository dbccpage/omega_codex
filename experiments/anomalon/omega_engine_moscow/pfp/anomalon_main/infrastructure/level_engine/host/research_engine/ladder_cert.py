# Research-grade adapter; AuthorityEffect: None; not a production verifier.
"""The lift certifier for a reading ladder, through the native engine.

A proposal names a step from rung j to rung j + 1. The sixteen step
conditions, the chain condition and the certified depth are computed by the
Rust host action ``level_engine`` (``omega_lifts::level_engine::ladder_cert``)
from the carrier's pinned evidence. This module only reads the pinned files,
sends them with the proposal, and rebuilds the answer as value objects. A
refusal keeps the engine's code; a missing host is
``LEVEL_ENGINE_NATIVE_UNAVAILABLE``, never a Python fallback.

AuthorityEffect: None
"""

from __future__ import annotations

from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Literal

from omega_engine_pfp.domain.lean_bridge.models import STANDARD_LEAN_AXIOMS

from omega_engine_pfp.infrastructure.level_engine.host import native_port as native
from omega_engine_pfp.infrastructure.level_engine.host.context import (
    current_context,
)

from .canon import load_path
from .errors import Refusal
from .sealed import vendored

ROOT = current_context().runtime_root
Variant = Literal["carrier", "harness"]
POLICY = frozenset(STANDARD_LEAN_AXIOMS)


@dataclass(frozen=True)
class Condition:
    name: str
    section: str
    criterion: str
    passed: bool
    code: str
    detail: str

    def to_json(self) -> dict[str, object]:
        return {"code": "OK" if self.passed else self.code, "criterion": self.criterion, "detail": self.detail,
                "name": self.name, "passed": self.passed, "section": self.section}


@dataclass(frozen=True)
class StepResult:
    step: str
    variant: Variant
    conditions: tuple[Condition, ...]
    facts: Mapping[str, object]

    @property
    def licensed(self) -> bool:
        return all(c.passed for c in self.conditions)

    def failed(self) -> tuple[str, ...]:
        return tuple(c.code for c in self.conditions if not c.passed)


@dataclass(frozen=True)
class LadderResult:
    steps: tuple[StepResult, ...]
    diagnostics: tuple[StepResult, ...]
    chain: Condition
    depth: int
    report: tuple[str, ...] = ()


@dataclass(frozen=True)
class Pinned:
    """The carrier's pinned inputs, as read; the engine derives the rest."""

    evidence: Mapping[str, object]
    lean: Mapping[str, object]
    class_doc: Mapping[str, object]
    class_text: str
    frozen: Mapping[str, object]
    class_sha256: str
    preregistered_sha256: str | None
    setting: Mapping[str, object]


def _call(op: str, props: Mapping[str, object], pinned: Pinned | None, **extra: Any) -> Any:
    inputs = {"evidence": pinned.evidence, "lean": pinned.lean, "class_doc": pinned.class_doc,
              "class_text": pinned.class_text, "frozen": pinned.frozen} if pinned is not None else {}
    try:
        return native.evaluate("ladder", op, proposals=props, policy=sorted(POLICY), **inputs, **extra)
    except native.NativeRefusal as error:
        raise Refusal(error.code, error.detail) from error


def _dict(doc: object, what: str) -> dict[str, object]:
    if not isinstance(doc, dict):
        raise Refusal("NOT_A_DICT", f"{what} is not a JSON object")
    return doc


def load_pinned(props: Mapping[str, object], root: Path = ROOT) -> Pinned:
    carrier = _dict(props["carrier"], "the carrier")
    evidence = _dict(load_path(vendored(str(carrier["evidence"]))), "the carrier evidence")
    lean = _dict(load_path(vendored(str(carrier["lean_evidence"]))), "the Lean evidence")
    class_path = root / str(props["class"])
    class_text = class_path.read_bytes().decode("utf-8")
    class_doc = _dict(load_path(class_path), "the extension class")
    frozen = _dict(load_path(current_context().historical_path(str(props["pre_registration"]))), "the pre-registration")
    partial = Pinned(evidence, lean, class_doc, class_text, frozen, "", None, {})
    summary = _call("pin", props, partial)
    return Pinned(evidence, lean, class_doc, class_text, frozen, str(summary["class_sha256"]),
                  summary["preregistered_sha256"], summary["setting"])


def _condition(wire: Mapping[str, Any]) -> Condition:
    return Condition(str(wire["name"]), str(wire["section"]), str(wire["criterion"]), wire["passed"] is True,
                     str(wire["code"]), str(wire["detail"]))


def _step(wire: Mapping[str, Any]) -> StepResult:
    return StepResult(str(wire["step"]), wire["variant"], tuple(_condition(c) for c in wire["conditions"]),
                      dict(wire["facts"]))


def certify_step(props: Mapping[str, object], index: int, pinned: Pinned, variant: Variant = "carrier") -> StepResult:
    return _step(_call("step", props, pinned, index=index, variant=variant))


def census_agrees(pinned: Pinned, props: Mapping[str, object]) -> bool:
    """The mirror against the carrier's committed ladder census."""
    return _call("census", props, pinned) is True


def chain(props: Mapping[str, object], pinned: Pinned) -> Condition:
    return _condition(_call("chain", props, pinned))


def _ladder(wire: Mapping[str, Any]) -> LadderResult:
    return LadderResult(tuple(_step(s) for s in wire["steps"]), tuple(_step(s) for s in wire["diagnostics"]),
                        _condition(wire["chain"]), int(wire["depth"]), tuple(wire["report"]))


def certify_ladder(props: Mapping[str, object], root: Path = ROOT) -> LadderResult:
    return _ladder(_call("certify", props, load_pinned(props, root)))


def certify_against(props: Mapping[str, object], expected: Mapping[str, object],
                    root: Path = ROOT) -> tuple[LadderResult, tuple[str, ...]]:
    """The ladder and every difference from the frozen expectations, in one call."""
    wire = _call("certify", props, load_pinned(props, root), expected=expected)
    return _ladder(wire), tuple(wire["drift"])


def load_proposals(rel: str = "lifts/record_reading/proposals.json", root: Path = ROOT) -> dict[str, object]:
    return _dict(load_path(root / rel), "the proposals")


def verdicts(result: LadderResult) -> dict[str, object]:
    """The per-condition outcomes, in the shape the frozen expectations use."""
    def one(r: StepResult) -> dict[str, str]:
        return {c.name: ("PASS" if c.passed else c.code) for c in r.conditions}

    return {
        "chain": "PASS" if result.chain.passed else result.chain.code,
        "depth": result.depth,
        "diagnostic": {r.step: one(r) for r in result.diagnostics},
        "steps": {r.step: one(r) for r in result.steps},
    }
