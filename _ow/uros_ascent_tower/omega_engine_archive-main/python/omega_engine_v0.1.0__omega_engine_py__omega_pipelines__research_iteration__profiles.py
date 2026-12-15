"""Paper-specific profiles. Pilot logic stays here — not in the generic coordinator."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any, Optional

from omega_contract_core.kinds import AuthorityEffect
from omega_pipelines.paper_sweep_coordinator import (
    PaperSweepCoordinator,
    TEST_PAPER_SHA256,
)
from omega_research_engine.paper_obstruction_trace import (
    TEST_PAPER_SHA256 as _TRACE_SHA,
)

from .types import (
    AgentIdentity,
    AgentRole,
    IterationOutcome,
    IterationState,
    OutcomeKind,
    PaperCandidateSummary,
    PaperTarget,
    RefusalCode,
    refused,
    sha256_bytes,
)


def _bundle_summary_from_coordinator(
    bundle: Any, paper_name: str
) -> PaperCandidateSummary:
    return PaperCandidateSummary(
        run_id=bundle.run_id,
        source_sha256=bundle.source_sha256,
        candidate_sha256=bundle.candidate_sha256,
        workflow_state=bundle.workflow_state,
        workflow_terminal=bundle.workflow_terminal,
        mathematical_terminal=bundle.mathematical_terminal,
        bundle_dir=bundle.bundle_dir,
        authority_effect=AuthorityEffect.None_,
        unbound_log_count=bundle.unbound_log_count,
        selected_finding_id=bundle.selected_finding_id,
        provider_calls=bundle.provider_calls,
        artifact_count=bundle.artifact_count,
        paper_name=paper_name,
        compatibility_status=bundle.workflow_state,
    )


class ConstitutiveSuccessionProfile:
    """Explicit adapter for the 001_gtoc_time Constitutive Succession pilot."""

    name = "constitutive_succession"

    def __init__(
        self,
        *,
        producer: AgentIdentity | None = None,
        adversary: AgentIdentity | None = None,
        max_repairs: int = 3,
        expected_sha256: str | None = TEST_PAPER_SHA256,
    ) -> None:
        self.producer = producer or AgentIdentity(
            provider_id="local",
            model_id="local-structural-producer",
            agent_id="paper-sweep-producer",
            role=AgentRole.PRODUCER,
        )
        self.adversary = adversary or AgentIdentity(
            provider_id="required-external",
            model_id="adversary-model-required",
            agent_id="paper-sweep-adversary-required",
            role=AgentRole.ADVERSARY,
        )
        self.max_repairs = max_repairs
        self.expected_sha256 = expected_sha256

    def run(
        self,
        target: PaperTarget,
        *,
        output_root: Optional[str] = None,
        run_id: Optional[str] = None,
    ) -> IterationOutcome:
        conflict = self.producer.conflicts_with_strict_reviewer(self.adversary)
        # Adversary may be open; only refuse when an adversary model is claimed equal.
        if (
            self.adversary.model_id
            and self.adversary.model_id != "adversary-model-required"
            and conflict
            in (
                RefusalCode.SAME_MODEL_REVIEW,
                RefusalCode.SAME_PROVIDER_REVIEW,
                RefusalCode.SELF_REVIEW,
            )
            and conflict is not None
        ):
            # Pilot default adversary is deliberately non-closing; only hard-refuse
            # when both identities are fully specified and collide.
            if self.adversary.provider_id != "required-external":
                return refused(
                    kind=OutcomeKind.PAPER,
                    job_id=target.source_sha256,
                    code=conflict,
                    message="strict self-review refused for paper adversary",
                )

        paper = Path(target.absolute_path)
        source_before = paper.read_bytes()
        coordinator = PaperSweepCoordinator(
            producer_id=self.producer.agent_id,
            adversary_id=self.adversary.agent_id,
            producer_model_id=self.producer.model_id,
            adversary_model_id=(
                None
                if self.adversary.model_id == "adversary-model-required"
                else self.adversary.model_id
            ),
            max_repairs=self.max_repairs,
            output_root=Path(output_root) if output_root else None,
            expected_sha256=self.expected_sha256,
        )
        try:
            bundle = coordinator.run(paper, run_id=run_id)
        except Exception as error:  # noqa: BLE001
            return refused(
                kind=OutcomeKind.PAPER,
                job_id=target.source_sha256,
                code=RefusalCode.UNSUPPORTED,
                message=str(error),
            )
        if paper.read_bytes() != source_before:
            raise RuntimeError("source paper was mutated; this is forbidden")
        summary = _bundle_summary_from_coordinator(bundle, paper.name)
        state = IterationState.BLOCKED
        if "BLOCKED" in bundle.workflow_state or "Oracle" in bundle.workflow_terminal:
            state = IterationState.BLOCKED
        else:
            state = IterationState.CANDIDATE
        return IterationOutcome(
            kind=OutcomeKind.PAPER,
            state=state,
            job_id=target.source_sha256,
            paper=summary,
        )


class StructuralPaperProfile:
    """Generic paper path: freeze, copy candidate, emit typed summary.

    Does not encode Constitutive Succession detectors. Used for multi-paper
    programmes and non-pilot papers under full-protocol orchestration tests.
    """

    name = "structural"

    def __init__(
        self,
        *,
        producer: AgentIdentity | None = None,
        adversary: AgentIdentity | None = None,
        fail_names: frozenset[str] | None = None,
    ) -> None:
        self.producer = producer or AgentIdentity(
            provider_id="local",
            model_id="structural-producer",
            agent_id="structural-producer",
            role=AgentRole.PRODUCER,
        )
        self.adversary = adversary or AgentIdentity(
            provider_id="local-adversary",
            model_id="structural-adversary",
            agent_id="structural-adversary",
            role=AgentRole.ADVERSARY,
        )
        self.fail_names = fail_names or frozenset()

    def run(
        self,
        target: PaperTarget,
        *,
        output_root: Optional[str] = None,
        run_id: Optional[str] = None,
    ) -> IterationOutcome:
        conflict = self.producer.conflicts_with_strict_reviewer(self.adversary)
        if conflict is not None:
            return refused(
                kind=OutcomeKind.PAPER,
                job_id=target.source_sha256,
                code=conflict,
                message=(
                    f"strict self-review refused: {conflict.value} "
                    f"(provider/model/agent must all differ)"
                ),
            )

        paper = Path(target.absolute_path)
        raw = paper.read_bytes()
        if sha256_bytes(raw) != target.source_sha256:
            return refused(
                kind=OutcomeKind.PAPER,
                job_id=target.source_sha256,
                code=RefusalCode.HASH_COLLISION,
                message="paper bytes no longer match bound source_sha256",
            )
        if paper.name in self.fail_names:
            return refused(
                kind=OutcomeKind.PAPER,
                job_id=target.source_sha256,
                code=RefusalCode.UNSUPPORTED,
                message=f"injected failure for {paper.name}",
            )

        rid = run_id or f"structural_{target.source_sha256[:12]}"
        root = (
            Path(output_root)
            if output_root
            else Path(paper.parent) / "runs" / "structural"
        )
        bundle = root / rid
        bundle.mkdir(parents=True, exist_ok=True)
        (bundle / "input").mkdir(exist_ok=True)
        (bundle / "output").mkdir(exist_ok=True)
        (bundle / "input" / "paper.md").write_bytes(raw)
        candidate = raw + b"\n\n<!-- structural candidate; AuthorityEffect None -->\n"
        (bundle / "output" / "candidate_paper.md").write_bytes(candidate)
        candidate_sha = sha256_bytes(candidate)
        receipt = {
            "schema_version": "omega.structural_paper_receipt.v1",
            "source_sha256": target.source_sha256,
            "candidate_sha256": candidate_sha,
            "producer": self.producer.canonical_payload(),
            "adversary": self.adversary.canonical_payload(),
            "authority_effect": "None",
        }
        receipt_bytes = (
            json.dumps(receipt, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
        ).encode("utf-8")
        (bundle / "output" / "receipt.json").write_bytes(receipt_bytes)
        if paper.read_bytes() != raw:
            raise RuntimeError("source paper was mutated; this is forbidden")

        summary = PaperCandidateSummary(
            run_id=rid,
            source_sha256=target.source_sha256,
            candidate_sha256=candidate_sha,
            workflow_state="CANDIDATE",
            workflow_terminal="ReadyForHumanReview",
            mathematical_terminal="OpenObstruction",
            bundle_dir=str(bundle.resolve()),
            authority_effect=AuthorityEffect.None_,
            artifact_count=3,
            paper_name=paper.name,
            compatibility_status="CANDIDATE",
        )
        return IterationOutcome(
            kind=OutcomeKind.PAPER,
            state=IterationState.CANDIDATE,
            job_id=target.source_sha256,
            paper=summary,
        )


def select_profile(
    target: PaperTarget,
    *,
    prefer_pilot: bool = True,
    producer: AgentIdentity | None = None,
    adversary: AgentIdentity | None = None,
) -> ConstitutiveSuccessionProfile | StructuralPaperProfile:
    if prefer_pilot and (
        target.source_sha256 == TEST_PAPER_SHA256
        or target.source_sha256 == _TRACE_SHA
        or target.expected_sha256 == TEST_PAPER_SHA256
    ):
        return ConstitutiveSuccessionProfile(
            producer=producer,
            adversary=adversary,
            expected_sha256=target.expected_sha256 or TEST_PAPER_SHA256,
        )
    return StructuralPaperProfile(producer=producer, adversary=adversary)


__all__ = [
    "ConstitutiveSuccessionProfile",
    "StructuralPaperProfile",
    "select_profile",
]
