"""
--- yaml
title: omega_engine_pipeline_skeleton
file_name: skeleton.py
file_location: omega_engine_py/omega_engine_pipeline
status: Goo
logic_system: EPIC-ORT-OEARS-SCALE-004 / S4 Prompt→Diagnosis→Repair skeleton
substrate: Python
---

Working skeleton: Prompt Ingestion → Diagnosis → Repair over factory interfaces.

Does not rewrite oears_host. Does not mint AuthorityEffect. Does not auto-apply.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, List, Mapping, Optional

from omega_factory_interfaces.evaluator import (
    CallableEvaluator,
    EvaluatorRequest,
    always_pass_judge,
)
from omega_factory_interfaces.pipeline import PipelineStage, StaticPipeline
from omega_factory_interfaces.proposal import StaticProposal
from omega_factory_interfaces.terminalizer import StaticTerminalizer
from omega_factory_interfaces.types import (
    AUTHORITY_EFFECT,
    FactoryInterfaceError,
    assert_authority_none,
)

SCHEMA_VERSION = "omega.engine_pipeline.skeleton.v0"
SPRINT = "sprint_ort_oears_scale_004_s4"

SKELETON_STAGE_IDS: tuple[str, ...] = (
    "prompt_ingestion",
    "diagnosis",
    "repair",
)

# Honest residual: full composite host remains open (PIPELINE-001).
RESIDUAL_FULL_HOST_OPEN = "OEARS-SCALE-004-FULL-COMPOSITE-HOST-OPEN"


@dataclass(frozen=True)
class SkeletonRunReceipt:
    carrier_id: str
    stage_ids: tuple[str, ...]
    stage_results: tuple[Mapping[str, Any], ...]
    terminal_status: str
    residual_open_ids: tuple[str, ...]
    proposal_applied: bool = False
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    schema_version: str = SCHEMA_VERSION
    sprint: str = SPRINT

    def __post_init__(self) -> None:
        assert_authority_none(
            self.authority_effect, claims_global_green=self.claims_global_green
        )
        if self.proposal_applied:
            raise FactoryInterfaceError(
                "skeleton must not apply proposals (proposal_applied=False)"
            )
        if self.authority_effect != AUTHORITY_EFFECT:
            raise FactoryInterfaceError("authority_effect must be None")

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "sprint": self.sprint,
            "carrier_id": self.carrier_id,
            "stage_ids": list(self.stage_ids),
            "stage_results": [dict(r) for r in self.stage_results],
            "terminal_status": self.terminal_status,
            "residual_open_ids": list(self.residual_open_ids),
            "proposal_applied": self.proposal_applied,
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "law": (
                "Skeleton is diagnostic PROTO only; AuthorityEffect None; "
                "no auto-apply; not full PIPELINE-001 host"
            ),
        }


class SkeletonPipeline:
    """Prompt → Diagnosis → Repair using factory interface stubs."""

    def __init__(self) -> None:
        stages = (
            PipelineStage(
                stage_id="prompt_ingestion",
                order=0,
                title="Prompt Ingestion",
                description="Freeze carrier / ingest prompt shape",
            ),
            PipelineStage(
                stage_id="diagnosis",
                order=1,
                title="Diagnosis",
                description="Host-judge diagnosis (not LLM promotion)",
            ),
            PipelineStage(
                stage_id="repair",
                order=2,
                title="Repair",
                description="Candidate repair proposal only (not applied)",
            ),
        )
        self._pipeline = StaticPipeline(
            stages,
            extra_residuals=(RESIDUAL_FULL_HOST_OPEN,),
            notes=("SCALE-004 S4 skeleton",),
        )
        self._evaluator = CallableEvaluator(always_pass_judge)
        self._proposal = StaticProposal()
        self._terminalizer = StaticTerminalizer()

    def plan(self, carrier_id: str = "") -> dict[str, Any]:
        plan = self._pipeline.plan(carrier_id=carrier_id)
        return plan.to_dict()

    def run(
        self,
        carrier_id: str,
        *,
        prompt_digest: str = "",
        body_digest: Optional[str] = None,
    ) -> SkeletonRunReceipt:
        if not carrier_id.strip():
            raise FactoryInterfaceError("carrier_id required")
        plan = self._pipeline.plan(carrier_id=carrier_id)
        results: List[dict[str, Any]] = []

        # Stage 0: prompt ingestion (record only)
        digest = prompt_digest or ("0" * 64)
        if len(digest) != 64:
            raise FactoryInterfaceError(
                "prompt_digest must be 64-char hex when provided"
            )
        results.append(
            {
                "stage_id": "prompt_ingestion",
                "status": "RECORDED",
                "prompt_digest": digest,
                "authority_effect": AUTHORITY_EFFECT,
            }
        )

        # Stage 1: diagnosis via host-judge evaluator
        report = self._evaluator.evaluate(
            EvaluatorRequest(
                target_id=carrier_id,
                gate_id="skeleton_diagnosis",
                evidence_kind="host_test",
            )
        )
        results.append(
            {
                "stage_id": "diagnosis",
                "status": report.verdict,
                "detail": report.detail,
                "promotes": report.promotes,
                "authority_effect": report.authority_effect,
            }
        )

        # Stage 2: repair proposal (not applied)
        bdig = body_digest or digest
        prop = self._proposal.draft(
            proposal_id=f"skel-{carrier_id}",
            proposal_hash=digest,
            body_digest=bdig,
            residual_open_ids=(RESIDUAL_FULL_HOST_OPEN,),
        )
        results.append(
            {
                "stage_id": "repair",
                "status": prop.status,
                "proposal_id": prop.proposal_id,
                "applied": prop.applied,
                "authority_effect": prop.authority_effect,
            }
        )

        residuals = tuple(
            dict.fromkeys(
                list(plan.residual_open_ids)
                + [RESIDUAL_FULL_HOST_OPEN]
                + list(prop.residual_open_ids)
            )
        )
        term = self._terminalizer.terminalize(
            run_id=f"skel-run-{carrier_id}",
            residual_open_ids=residuals,
            notes=("skeleton run complete", "proposal not applied"),
        )

        return SkeletonRunReceipt(
            carrier_id=carrier_id,
            stage_ids=SKELETON_STAGE_IDS,
            stage_results=tuple(results),
            terminal_status=term.status,
            residual_open_ids=term.residual_open_ids,
            proposal_applied=False,
        )


def run_skeleton(carrier_id: str, **kwargs: Any) -> SkeletonRunReceipt:
    """Convenience entry for the Prompt→Diagnosis→Repair skeleton."""
    return SkeletonPipeline().run(carrier_id, **kwargs)
