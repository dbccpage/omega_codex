"""Use case: Ground a multi-turn user query against the pinned snapshot and stream SSE events."""

from __future__ import annotations

from typing import Iterator

from ..domain.models import (
    ChatEventKind,
    ChatRequest,
    ChatStreamEvent,
    GroundedPacket,
)
from ..domain.ports import LlmProviderPort, SnapshotRetrieverPort

SYSTEM_PROMPT_TEMPLATE = """You are the Omega Codex Reader assistant operating strictly on pinned Git snapshot {revision}.
Follow these claim-hygiene and epistemic rules without exception:
1. Answer ONLY from the provided snapshot claims, terms, obligations, and atlas excerpts below.
2. Cite exact claim identifiers (e.g. `DER-52`, `OWE-05`, `OWE-203`) whenever referencing a result.
3. Preserve each claim's exact `bucket` and `status_detail`. Never upgrade an `OPEN_PROOF_OBLIGATION`, `PRICED_PROOF_OBLIGATION`, or `ARCHIVED_UNREPLAYED_PAPER` into a proved result.
4. Do not use hype words (`proves`, `guarantees`, `universal`, `impossible`, `obviously`, `simply`, `merely`). Prefer `shows in this model`, `records under stated terms`, or `remains open`.
5. If the retrieved snapshot context does not contain an answer, say so explicitly and name which ID or search query the user should inspect next.
6. Format your final answer cleanly in GitHub-flavored Markdown with concise bullet points or tables where helpful.

Snapshot summary: {total_claims} claims, {total_open} non-discharged OWED obligations.
"""


def format_grounded_context(packet: GroundedPacket) -> str:
    lines: list[str] = [f"### Retrieved Claims (Snapshot {packet.snapshot_revision[:12]})"]
    if not packet.claims:
        lines.append("- No direct claim card matches were retrieved for this query.")
    for c in packet.claims:
        terms = ", ".join(c.holds_on[:8]) if c.holds_on else "none listed"
        stmt = c.statement.replace("\n", " ")[:480]
        lines.append(
            f"- **{c.id}** (`{c.bucket}` / `{c.status_detail}` / place `{c.place}`): {c.title}\n"
            f"  - Holds on: {terms}\n"
            f"  - Statement: {stmt}"
        )
    if packet.atlas_excerpts:
        lines.append("\n### Retrieved Atlas Sections")
        for heading, excerpt in packet.atlas_excerpts:
            lines.append(f"- **{heading}**: {excerpt[:360]}")
    return "\n".join(lines)


class StreamGroundedChatUseCase:
    """Orchestrates retrieval, provider selection, and SSE thought/response segregation."""

    def __init__(
        self,
        retriever: SnapshotRetrieverPort,
        providers: dict[str, LlmProviderPort],
        default_priority: tuple[str, ...] = (
            "openrouter",
            "openai",
            "anthropic",
            "nvidia",
            "local_index",
        ),
    ) -> None:
        self._retriever = retriever
        self._providers = providers
        self._priority = default_priority

    def select_provider(self, requested: str) -> LlmProviderPort:
        req = (requested or "auto").strip().lower()
        if req != "auto" and req in self._providers and self._providers[req].descriptor.available:
            return self._providers[req]
        for pid in self._priority:
            prov = self._providers.get(pid)
            if prov is not None and prov.descriptor.available:
                return prov
        return self._providers["local_index"]

    def execute(self, request: ChatRequest) -> Iterator[ChatStreamEvent]:
        query = request.query.strip()
        if not query:
            yield ChatStreamEvent(
                kind=ChatEventKind.ERROR,
                payload={"message": "Query cannot be empty."},
            )
            yield ChatStreamEvent(kind=ChatEventKind.DONE, payload={})
            return

        yield ChatStreamEvent(
            kind=ChatEventKind.THOUGHT,
            payload={"text": f"Querying pinned snapshot index for: {query[:120]}"},
        )

        packet = self._retriever.retrieve_packet(
            query=query, active_claim_id=request.active_claim_id
        )
        provider = self.select_provider(request.provider)
        desc = provider.descriptor

        yield ChatStreamEvent(
            kind=ChatEventKind.META,
            payload={
                "snapshot_revision": packet.snapshot_revision,
                "provider": desc.id,
                "provider_label": desc.label,
                "model": request.model or desc.default_model,
                "provider_kind": desc.kind,
            },
        )

        yield ChatStreamEvent(
            kind=ChatEventKind.THOUGHT,
            payload={
                "text": (
                    f"Retrieved {len(packet.claims)} claim cards and "
                    f"{len(packet.atlas_excerpts)} atlas sections from snapshot "
                    f"{packet.snapshot_revision[:12]}. Streaming answer via {desc.label}."
                )
            },
        )

        for snippet in packet.claims:
            yield ChatStreamEvent(
                kind=ChatEventKind.CITATION,
                payload={
                    "id": snippet.id,
                    "title": snippet.title,
                    "bucket": snippet.bucket,
                    "status_detail": snippet.status_detail,
                    "place": snippet.place,
                },
            )

        system_prompt = (
            SYSTEM_PROMPT_TEMPLATE.format(
                revision=packet.snapshot_revision,
                total_claims=packet.total_claims,
                total_open=packet.total_open_obligations,
            )
            + "\n"
            + format_grounded_context(packet)
        )

        emitted_final = False
        try:
            for ev in provider.stream_answer(request, packet, system_prompt):
                if ev.kind == ChatEventKind.FINAL_RESPONSE:
                    emitted_final = True
                yield ev
        except Exception as exc:
            # Explicit fail-visible fallback: tell user the external provider failed and never fabricate LLM output
            yield ChatStreamEvent(
                kind=ChatEventKind.THOUGHT,
                payload={
                    "text": f"Provider {desc.label} returned an error ({exc}). Falling back to deterministic local snapshot index."
                },
            )
            if not emitted_final and desc.id != "local_index" and "local_index" in self._providers:
                fallback = self._providers["local_index"]
                for ev in fallback.stream_answer(request, packet, system_prompt):
                    yield ev
            else:
                yield ChatStreamEvent(
                    kind=ChatEventKind.ERROR,
                    payload={"message": f"Chat provider error: {exc}"},
                )

        for suggestion in packet.suggested_followups:
            yield ChatStreamEvent(
                kind=ChatEventKind.SUGGESTION,
                payload={"text": suggestion},
            )

        yield ChatStreamEvent(kind=ChatEventKind.DONE, payload={})
