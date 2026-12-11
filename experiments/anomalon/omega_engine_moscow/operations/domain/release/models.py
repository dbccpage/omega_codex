"""Release bounded context domain models and value objects.

Part of release gate G1-G5 measurement and OEv1.0.0-rc.1 release policy.
AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from typing import Any


class GateStatus(str, Enum):
    PASS = "PASS"
    FAIL = "FAIL"
    NOT_MEASURED = "NOT_MEASURED"
    REFUSED = "REFUSED"


@dataclass(frozen=True)
class GateResult:
    gate_id: str
    status: GateStatus
    detail: str
    command: str | None = None
    evidence_path: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "gate_id": self.gate_id,
            "status": self.status.value,
            "detail": self.detail,
            "command": self.command,
            "evidence_path": self.evidence_path,
        }


@dataclass(frozen=True)
class SurfaceReport:
    surface_key: str
    name: str
    root_path: str
    is_policy_surface: bool
    g1_owning_doc: GateResult
    g2_fixture: GateResult
    g3_trace_harness: GateResult
    g4_runbook: GateResult
    g5_no_blind_gates: GateResult
    notes: str = ""

    def gate_results(self) -> dict[str, GateResult]:
        return {
            "G1": self.g1_owning_doc,
            "G2": self.g2_fixture,
            "G3": self.g3_trace_harness,
            "G4": self.g4_runbook,
            "G5": self.g5_no_blind_gates,
        }

    @property
    def is_surface_ready(self) -> bool:
        return all(gate.status == GateStatus.PASS for gate in self.gate_results().values())

    def to_dict(self) -> dict[str, Any]:
        return {
            "surface_key": self.surface_key,
            "name": self.name,
            "root_path": self.root_path,
            "is_policy_surface": self.is_policy_surface,
            "ready": self.is_surface_ready,
            "gates": {gate_id: gate.to_dict() for gate_id, gate in self.gate_results().items()},
            "notes": self.notes,
        }


@dataclass(frozen=True)
class ToolchainInfo:
    python_version: str
    cargo_version: str | None = None
    lake_version: str | None = None
    pdflatex_version: str | None = None
    pandoc_version: str | None = None
    lake_build_ddc: str | None = None
    lake_build_algos: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "python_version": self.python_version,
            "cargo_version": self.cargo_version,
            "lake_version": self.lake_version,
            "pdflatex_version": self.pdflatex_version,
            "pandoc_version": self.pandoc_version,
            "lake_build_ddc": self.lake_build_ddc,
            "lake_build_algos": self.lake_build_algos,
        }


@dataclass(frozen=True)
class LggrAuditReport:
    d1_failure_modes_covered: bool
    lggr1_evaluator_defect: dict[str, Any]
    lggr5_soundness: dict[str, str]
    audit_passed: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "d1_failure_modes_covered": self.d1_failure_modes_covered,
            "lggr1_evaluator_defect": self.lggr1_evaluator_defect,
            "lggr5_soundness": self.lggr5_soundness,
            "audit_passed": self.audit_passed,
        }


@dataclass(frozen=True)
class DeferredLists:
    d2: list[dict[str, str]] = field(default_factory=list)
    d3: list[dict[str, str]] = field(default_factory=list)
    d5: list[dict[str, str]] = field(default_factory=list)
    d6: list[dict[str, str]] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "D2": self.d2,
            "D3": self.d3,
            "D5": self.d5,
            "D6": self.d6,
        }


@dataclass(frozen=True)
class RcGateReceipt:
    schema_version: str
    operator_acceptance: str
    rc_ready: bool
    target_version: str
    head_commit: str
    commit_timestamp: str
    toolchain: ToolchainInfo
    policy_surfaces: dict[str, SurfaceReport]
    informational_surfaces: dict[str, SurfaceReport]
    lggr_audit: LggrAuditReport
    deferred: DeferredLists
    blockers: list[dict[str, Any]]
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("authority_effect must be 'None'")

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "authority_effect": self.authority_effect,
            "operator_acceptance": self.operator_acceptance,
            "rc_ready": self.rc_ready,
            "target_version": self.target_version,
            "head_commit": self.head_commit,
            "commit_timestamp": self.commit_timestamp,
            "toolchain": self.toolchain.to_dict(),
            "policy_surfaces": {
                k: s.to_dict() for k, s in sorted(self.policy_surfaces.items())
            },
            "informational_surfaces": {
                k: s.to_dict() for k, s in sorted(self.informational_surfaces.items())
            },
            "lggr_audit": self.lggr_audit.to_dict(),
            "deferred": self.deferred.to_dict(),
            "blockers": self.blockers,
        }
