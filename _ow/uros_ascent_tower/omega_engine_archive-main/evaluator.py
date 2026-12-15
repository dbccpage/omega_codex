"""
--- yaml
title: omega_factory_interfaces_evaluator
file_name: evaluator.py
file_location: omega_engine_py/omega_factory_interfaces
status: Goo
invariance_level: Tier 3
logic_system: EPIC-ORT-OEARS-SCALE-004 / S1 evaluator interface
substrate: Python
---

Evaluator factory interface: host judge (tests / lake / hash) — not LLM promotion.

AuthorityEffect: None. Pass/fail is diagnostic; never auto-promotes.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Callable, Mapping, Protocol, Sequence, runtime_checkable

from omega_factory_interfaces.types import (
    AUTHORITY_EFFECT,
    S1_RESIDUAL_OPEN_IDS,
    FactoryInterfaceError,
    InterfaceReceipt,
    assert_authority_none,
    merge_residual_ids,
)

INTERFACE_ID = "evaluator"

EvaluatorVerdict = str  # PASS | FAIL | SKIP | BLOCKED


@dataclass(frozen=True)
class EvaluatorRequest:
    """What the host judge should measure."""

    target_id: str
    gate_id: str
    evidence_kind: str = "host_test"
    payload: Mapping[str, Any] = field(default_factory=dict)
    residual_open_ids: tuple[str, ...] = field(default_factory=tuple)

    def __post_init__(self) -> None:
        if not self.target_id.strip():
            raise FactoryInterfaceError("target_id required")
        if not self.gate_id.strip():
            raise FactoryInterfaceError("gate_id required")
        # LLM promotion is forbidden as evaluator evidence_kind.
        forbidden = {"llm_promotion", "auto_promote", "global_green"}
        if self.evidence_kind.strip().lower() in forbidden:
            raise FactoryInterfaceError(
                f"evidence_kind {self.evidence_kind!r} refused "
                "(evaluator is host judge, not LLM promotion)"
            )

    def to_dict(self) -> dict[str, Any]:
        return {
            "target_id": self.target_id,
            "gate_id": self.gate_id,
            "evidence_kind": self.evidence_kind,
            "payload": dict(self.payload),
            "residual_open_ids": list(self.residual_open_ids),
        }


@dataclass(frozen=True)
class EvaluatorReport:
    """Host-judge report; never claims AuthorityEffect or GlobalGreen."""

    request: EvaluatorRequest
    verdict: str
    detail: str = ""
    residual_open_ids: tuple[str, ...] = field(default_factory=tuple)
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    promotes: bool = False
    measurements: Mapping[str, Any] = field(default_factory=dict)

    def __post_init__(self) -> None:
        assert_authority_none(
            self.authority_effect,
            claims_global_green=self.claims_global_green,
        )
        allowed = {"PASS", "FAIL", "SKIP", "BLOCKED"}
        if self.verdict not in allowed:
            raise FactoryInterfaceError(
                f"verdict must be one of {sorted(allowed)}; got {self.verdict!r}"
            )
        if self.promotes:
            raise FactoryInterfaceError(
                "evaluator must not promote (promotes=False required)"
            )
        if self.verdict == "PASS" and self.claims_global_green:
            raise FactoryInterfaceError("PASS must not claim GlobalGreen")

    def to_dict(self) -> dict[str, Any]:
        return {
            "request": self.request.to_dict(),
            "verdict": self.verdict,
            "detail": self.detail,
            "residual_open_ids": list(self.residual_open_ids),
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "promotes": self.promotes,
            "measurements": dict(self.measurements),
        }


@runtime_checkable
class FactoryEvaluator(Protocol):
    """Protocol for host-owned evaluators (tests/lake/hash)."""

    def evaluate(self, request: EvaluatorRequest) -> EvaluatorReport: ...

    def describe(self) -> InterfaceReceipt: ...


# Host judge callable: returns (verdict, detail, measurements)
HostJudgeFn = Callable[[EvaluatorRequest], tuple[str, str, Mapping[str, Any]]]


class CallableEvaluator:
    """PROTO evaluator driven by a pure host-judge callable (no LLM)."""

    def __init__(
        self,
        judge: HostJudgeFn,
        *,
        surface: str = "CallableEvaluator",
        extra_residuals: Sequence[str] = (),
    ) -> None:
        self._judge = judge
        self._surface = surface
        self._extra_residuals = tuple(extra_residuals)

    def evaluate(self, request: EvaluatorRequest) -> EvaluatorReport:
        verdict, detail, measurements = self._judge(request)
        residuals = merge_residual_ids(
            S1_RESIDUAL_OPEN_IDS,
            request.residual_open_ids,
            self._extra_residuals,
        )
        return EvaluatorReport(
            request=request,
            verdict=str(verdict).upper(),
            detail=detail,
            residual_open_ids=residuals,
            measurements=dict(measurements or {}),
            promotes=False,
        )

    def describe(self) -> InterfaceReceipt:
        return InterfaceReceipt(
            interface_id=INTERFACE_ID,
            surface=self._surface,
            status="STUB_READY",
            residual_open_ids=merge_residual_ids(
                S1_RESIDUAL_OPEN_IDS, self._extra_residuals
            ),
            notes=(
                "CallableEvaluator is host-judge only",
                "Not LLM promotion",
                "promotes always False",
            ),
        )


def always_pass_judge(request: EvaluatorRequest) -> tuple[str, str, Mapping[str, Any]]:
    """Fixture judge for tests — still never promotes."""
    return (
        "PASS",
        f"fixture pass for gate={request.gate_id}",
        {"fixture": True, "target_id": request.target_id},
    )


def always_fail_judge(request: EvaluatorRequest) -> tuple[str, str, Mapping[str, Any]]:
    """Fixture judge that fails — residual honesty preserved."""
    return (
        "FAIL",
        f"fixture fail for gate={request.gate_id}",
        {"fixture": True, "target_id": request.target_id},
    )
