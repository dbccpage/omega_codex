"""Pipeline-layer prompt diagnosis/improvement with optional full-text receipts.

The safe PromptPacketCore never carries raw text. Full text appears only in
PromptImprovementReceipt when disclosure_policy is EXPLICIT_LOCAL_FULL_TEXT.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any

from omega_engines.prompt_diagnosis_engine import (
    DiagnosisTerminal,
    PromptDiagnosis,
    PromptDiagnosisEngine,
)
from omega_prompt_packets import sha256_text
from omega_prompt_packets.canonical import digest_payload
from omega_prompt_packets.receipts import PromptImprovementReceiptV1
from omega_pipelines.symbol_game_solve_pipeline import improve_prompt_candidate


class DisclosurePolicy(str, Enum):
    HASH_ONLY = "HASH_ONLY"
    EXPLICIT_LOCAL_FULL_TEXT = "EXPLICIT_LOCAL_FULL_TEXT"


@dataclass(frozen=True, slots=True)
class PromptImprovementReceipt:
    """Local pipeline artifact — may contain raw text when explicitly requested.

    Immutable after construction: digest is BLAKE3 (receipt_blake3). The
    ``receipt_sha256`` property is a deprecated alias returning the same hex.
    """

    schema_version: str
    receipt_sha256: str
    authority_effect: str
    evidence_class: str
    disclosure_policy: DisclosurePolicy
    contains_raw_text: bool
    exportable: bool
    payload: dict[str, Any]

    @property
    def receipt_blake3(self) -> str:
        return self.receipt_sha256

    def to_yaml_dict(self) -> dict[str, Any]:
        # Projection for YAML; hash computed over canonical payload without digest fields
        return dict(self.payload)


def _canonical_receipt_payload(payload: dict[str, Any]) -> dict[str, Any]:
    clean = {k: v for k, v in payload.items() if k != "receipt_sha256"}
    return clean


def structural_improve(
    text: str, diagnosis: PromptDiagnosis
) -> tuple[str, dict[str, Any]]:
    """Bounded structural improvement without persisting CoT."""
    obs = []
    for i, (u, v, kind) in enumerate(diagnosis.cohomology.edges):
        if kind == "contradiction_witness":
            obs.append(
                {
                    "kind": kind,
                    "edge_index": i,
                    "repair": "Resolve conflicting MUST / MUST NOT constraints explicitly.",
                    "source_span": {
                        "u": diagnosis.cohomology.vertices[u],
                        "v": diagnosis.cohomology.vertices[v],
                    },
                }
            )
    review = {"obstruction": {"obstructions": obs}}
    improved = improve_prompt_candidate(text, "", review)
    meta = {
        "method": "symbol_game",
        "rules_applied": [o["kind"] for o in obs] or ["clarify_task_wrapper"],
        "preserved_requirements": [
            sha256_text(m)[:16]
            for m in list(diagnosis.must_constraints)
            + list(diagnosis.must_not_constraints)
        ],
        "changed_requirements": [],
        "introduced_assumptions": [
            "symbol_game_structural_wrapper_is_diagnostic_candidate_only"
        ],
        "transformation_rationale": (
            "Fold detected obstruction repairs into an explicit clarified prompt; "
            "no chain-of-thought is retained."
        ),
        "obstructions": [
            {
                "kind": o["kind"],
                "edge_index": o["edge_index"],
                "repair": o["repair"],
                # Hash spans — raw span text only available under full-text receipt
                "source_span_sha256": sha256_text(
                    f"{o['source_span']['u']}|{o['source_span']['v']}"
                ),
            }
            for o in obs
        ],
    }
    return improved, meta


class PromptImprovementPipeline:
    def __init__(self, engine: PromptDiagnosisEngine | None = None) -> None:
        self.engine = engine or PromptDiagnosisEngine()

    def diagnose(self, text: str) -> PromptDiagnosis:
        return self.engine.diagnose(text)

    def improve(
        self,
        text: str,
        *,
        include_text: bool = False,
        provider_id: str = "local",
        model_id: str = "structural-symbol-game",
    ) -> PromptImprovementReceipt:
        # Always compute a text-retaining diagnosis in-process for improvement
        # logic; strip clause text from the emitted receipt when include_text=False.
        original_full = self.engine.diagnose(text, retain_clause_text=True)
        improved_text, meta = structural_improve(text, original_full)
        improved_full = self.engine.diagnose(improved_text, retain_clause_text=True)
        comparison = self.engine.compare(original_full, improved_full)
        original = (
            original_full
            if include_text
            else self.engine.diagnose(text, retain_clause_text=False)
        )
        improved = (
            improved_full
            if include_text
            else self.engine.diagnose(improved_text, retain_clause_text=False)
        )

        # Terminal selection
        if improved_text.strip() == text.strip():
            terminal = DiagnosisTerminal.NO_CHANGE
        elif original_full.density.budget_status == "BUDGET_EXCEEDED" or (
            improved_full.density.budget_status == "BUDGET_EXCEEDED"
        ):
            terminal = DiagnosisTerminal.BUDGET_EXCEEDED
        elif not comparison["criteria_passed"]:
            terminal = DiagnosisTerminal.NEEDS_REPAIR
        elif any(
            k == "contradiction_witness" for *_, k in improved_full.cohomology.edges
        ) and not any(
            k == "contradiction_witness" for *_, k in original_full.cohomology.edges
        ):
            terminal = DiagnosisTerminal.NEEDS_REPAIR
        else:
            terminal = DiagnosisTerminal.IMPROVED_CANDIDATE

        disclosure = (
            DisclosurePolicy.EXPLICIT_LOCAL_FULL_TEXT
            if include_text
            else DisclosurePolicy.HASH_ONLY
        )
        original_block: dict[str, Any] = {
            "local_content_blake3": original.packet.content_blake3,
            "local_content_sha256": original.packet.content_blake3,  # legacy alias
            "packet": {
                "schema_version": original.packet.schema_version,
                "shape_id": original.packet.shape_id.hex_digest,
                "packet_id": original.packet.packet_id.hex_digest,
            },
            "cohomology": original.cohomology.to_dict(),
            "density": original.density.to_dict(),
            "original_prompt_bytes_retained": include_text,
        }
        improved_block: dict[str, Any] = {
            "local_content_blake3": improved.packet.content_blake3,
            "local_content_sha256": improved.packet.content_blake3,
            "packet": {
                "schema_version": improved.packet.schema_version,
                "shape_id": improved.packet.shape_id.hex_digest,
                "packet_id": improved.packet.packet_id.hex_digest,
            },
            "cohomology": improved.cohomology.to_dict(),
            "density": improved.density.to_dict(),
            **meta,
        }
        if include_text:
            # Preserve original prompt byte-for-byte when disclosure allows.
            original_block["text"] = text
            improved_block["text"] = improved_text

        payload: dict[str, Any] = {
            "schema_version": "omega.prompt_improvement_receipt.v2",
            "authority_effect": "None",
            "evidence_class": "DiagnosticOnly",
            "hash_algorithm": "blake3",
            "disclosure": {
                "policy": disclosure.value,
                "contains_raw_text": include_text,
                "exportable": False,
            },
            "original": original_block,
            "improvement": improved_block,
            "comparison": comparison,
            "symbol_game_trace": meta.get("rules_applied", []),
            "terminal": {
                "status": terminal.value,
                "residuals": list(original.residual_notes)
                + list(improved.residual_notes),
                "complex_status": improved.cohomology.complex_status,
            },
            "provenance": {
                "pipeline_version": "omega.prompt_improvement.v2",
                "configuration_blake3": digest_payload(
                    {
                        "density_budget": self.engine.density_budget,
                        "mapping": original.cohomology.mapping_version,
                    }
                ),
                "provider_id": provider_id,
                "model_id": model_id,
                # Deterministic for identical packet/policy/version: omit wall clock
                "created_at": "deterministic",
            },
        }
        # Finalize digest only after every field is set (immutable receipt).
        sealed = PromptImprovementReceiptV1.build(
            payload,
            disclosure_policy=disclosure.value,
            contains_raw_text=include_text,
            schema_version="omega.prompt_improvement_receipt.v2",
        )
        return PromptImprovementReceipt(
            schema_version=sealed.schema_version,
            receipt_sha256=sealed.receipt_blake3,
            authority_effect="None",
            evidence_class="DiagnosticOnly",
            disclosure_policy=disclosure,
            contains_raw_text=include_text,
            exportable=False,
            payload=sealed.payload,
        )


__all__ = [
    "DisclosurePolicy",
    "PromptImprovementPipeline",
    "PromptImprovementReceipt",
    "structural_improve",
]
