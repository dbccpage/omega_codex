"""P1 — Prompt Ingestion → Diagnosis → Repair (spine only).

AuthorityEffect: None throughout.
Not a redesign of the estate. Not Clean Architecture / CQRS re-platforming.
Stay in omega_engine_spine until architectures are compared deliberately.

Prime-algo face (lightweight, not full 000 stack):
  000 declare carrier = PromptRepresentation
  001 adapter = each IOperator.apply
  002 continue-until-unauthorized = pipeline stops at effect None (no Promote)
"""

from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass, field, replace  # replace used in diagnose/repair
from typing import Any, Mapping, Sequence

from .interfaces import IOperator, IRepresentation
from .kinds import AuthorityKind, TransitionEffect
from .pipeline import OmegaEnginePipeline
from .transition import RoleIds, TransitionRecord


@dataclass
class PromptRepresentation:
    """Carrier for a raw or repaired prompt packet."""

    rep_id: str
    raw_text: str
    level: str = "OMEGA_HOST"
    # Diagnostic fields only (not AuthStanding)
    normalized_text: str = ""
    residual_tags: tuple[str, ...] = ()
    claims: tuple[str, ...] = ()
    meta: Mapping[str, Any] = field(default_factory=dict)

    def representation_id(self) -> str:
        return self.rep_id

    def level_id(self) -> str:
        return self.level

    def text_for_work(self) -> str:
        return self.normalized_text or self.raw_text


IRepresentation.register(PromptRepresentation)  # type: ignore[attr-defined]


def _digest(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()[:16]


def _split_claim_like_lines(text: str) -> tuple[str, ...]:
    """Heuristic claim extraction — diagnostic only, not proof."""
    lines = []
    for line in text.splitlines():
        s = line.strip()
        if not s:
            continue
        # bullet / numbered / claim-ish
        if re.match(r"^(\d+[\).]|[-*•]|\[[A-Z0-9_-]+\])\s+", s) or s.endswith("."):
            lines.append(s)
    if not lines and text.strip():
        # single blob as one claim candidate
        blob = " ".join(text.split())
        if len(blob) > 0:
            lines.append(blob[:500])
    return tuple(lines[:32])


@dataclass
class IngestOperator:
    """Declare carrier: raw prompt → PromptRepresentation."""

    op_name: str = "prompt_ingest"

    def name(self) -> str:
        return self.op_name

    def kind(self) -> AuthorityKind:
        return AuthorityKind.EVALUATE

    def apply(
        self,
        source: IRepresentation,
        *,
        system_id: str,
        scope: str,
    ) -> tuple[IRepresentation, TransitionRecord]:
        if isinstance(source, PromptRepresentation):
            prompt = source
        else:
            # duck: payload or str
            raw = (
                getattr(source, "payload", None)
                or getattr(source, "raw_text", "")
                or str(source)
            )
            prompt = PromptRepresentation(
                rep_id=source.representation_id(),
                raw_text=str(raw),
                level=source.level_id(),
            )
        rec = TransitionRecord.none(
            level_id=prompt.level_id(),
            system_id=system_id,
            kind=self.kind(),
            scope=scope,
            witness_ids=(f"ingest:{prompt.representation_id()}",),
            residual_digest=_digest(prompt.raw_text),
            role_ids=RoleIds(proposer="prompt_user", evaluator="ingest_op"),
        )
        rec.check_level_kind()
        return prompt, rec


IOperator.register(IngestOperator)  # type: ignore[attr-defined]


@dataclass
class DiagnoseOperator:
    """Observer-side residual tags. Never mints Promoted."""

    op_name: str = "prompt_diagnose"

    def name(self) -> str:
        return self.op_name

    def kind(self) -> AuthorityKind:
        return AuthorityKind.EVALUATE

    def apply(
        self,
        source: IRepresentation,
        *,
        system_id: str,
        scope: str,
    ) -> tuple[IRepresentation, TransitionRecord]:
        if not isinstance(source, PromptRepresentation):
            raise TypeError("DiagnoseOperator requires PromptRepresentation")
        tags: list[str] = []
        text = source.raw_text
        if not text.strip():
            tags.append("empty_prompt")
        if len(text) > 50_000:
            tags.append("oversized_prompt")
        if re.search(
            r"\b(AuthorityEffect\s*[:=]\s*Promot|self[- ]?promot|GlobalGreen)\b",
            text,
            re.I,
        ):
            tags.append("authority_smuggle_language")
        if re.search(
            r"\b(import\s+the\s+answer|cheat|toggle\s+the\s+theorem)\b", text, re.I
        ):
            tags.append("cheat_language")
        if "```" in text and "lean" in text.lower():
            tags.append("contains_lean_fence")
        if re.search(r"\b(CHSH|Tsirelson|MUB|Born|Bell)\b", text):
            tags.append("qm_keyword_surface")

        updated = replace(
            source,
            residual_tags=tuple(tags),
            meta={**dict(source.meta), "diagnosis_tag_count": len(tags)},
        )
        residual = ",".join(tags) if tags else "exact_empty_residual"
        rec = TransitionRecord.none(
            level_id=updated.level_id(),
            system_id=system_id,
            kind=self.kind(),
            scope=scope,
            witness_ids=(f"diag:{updated.representation_id()}",),
            residual_digest=_digest(residual),
            obligations_out=tuple(f"tag:{t}" for t in tags),
            role_ids=RoleIds(proposer="prompt_user", evaluator="diagnose_op"),
        )
        # effect remains None even if tags non-empty — residual ≠ Auth
        assert rec.effect is TransitionEffect.NONE
        rec.check_level_kind()
        return updated, rec


IOperator.register(DiagnoseOperator)  # type: ignore[attr-defined]


@dataclass
class RepairOperator:
    """Licensed structural repair of the prompt carrier only (normalize + claim list).

    Does not solve the user's math problem. Does not Promote.
    """

    op_name: str = "prompt_repair"

    def name(self) -> str:
        return self.op_name

    def kind(self) -> AuthorityKind:
        return AuthorityKind.EVALUATE

    def apply(
        self,
        source: IRepresentation,
        *,
        system_id: str,
        scope: str,
    ) -> tuple[IRepresentation, TransitionRecord]:
        if not isinstance(source, PromptRepresentation):
            raise TypeError("RepairOperator requires PromptRepresentation")
        # normalize whitespace; drop zero-width junk
        norm = source.raw_text.replace("\r\n", "\n").replace("\r", "\n")
        norm = re.sub(r"[\u200b\u200c\u200d\ufeff]", "", norm)
        norm = re.sub(r"[ \t]+\n", "\n", norm)
        norm = re.sub(r"\n{3,}", "\n\n", norm).strip() + (
            "\n" if source.raw_text.strip() else ""
        )
        claims = _split_claim_like_lines(norm)
        # repair does not erase diagnosis tags — residual ledger stays
        updated = replace(
            source,
            normalized_text=norm,
            claims=claims,
            meta={**dict(source.meta), "claim_count": len(claims)},
        )
        rec = TransitionRecord.none(
            level_id=updated.level_id(),
            system_id=system_id,
            kind=self.kind(),
            scope=scope,
            witness_ids=(f"repair:{updated.representation_id()}",),
            residual_digest=_digest(norm),
            obligations_in=tuple(f"tag:{t}" for t in source.residual_tags),
            obligations_out=tuple(f"tag:{t}" for t in source.residual_tags),
            role_ids=RoleIds(proposer="prompt_user", evaluator="repair_op"),
        )
        rec.check_level_kind()
        return updated, rec


IOperator.register(RepairOperator)  # type: ignore[attr-defined]


def build_prompt_pipeline() -> OmegaEnginePipeline:
    """P1 fixed order: ingest → diagnose → repair."""
    return OmegaEnginePipeline(
        operators=[IngestOperator(), DiagnoseOperator(), RepairOperator()]
    )


def run_prompt_p1(
    raw_text: str,
    *,
    rep_id: str = "prompt-0",
    system_id: str = "S_omega_spine_demo",
    scope: str = "prompt-p1",
) -> tuple[PromptRepresentation, Sequence[TransitionRecord]]:
    """Convenience entry: raw string → repaired PromptRepresentation + records."""
    src = PromptRepresentation(rep_id=rep_id, raw_text=raw_text)
    pipe = build_prompt_pipeline()
    out, recs = pipe.run(src, system_id=system_id, scope=scope)
    assert isinstance(out, PromptRepresentation)
    return out, recs
