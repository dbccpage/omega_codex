"""Tests for provider-agnostic SSE grounded chat use case and multi-turn history."""

from __future__ import annotations

from typing import Iterator

from chat_api.domain.models import (
    ChatEventKind,
    ChatRequest,
    ChatStreamEvent,
    ChatTurn,
    ClaimSnippet,
    GroundedPacket,
    ProviderDescriptor,
)
from chat_api.infrastructure.providers import DeterministicSnapshotProviderAdapter
from chat_api.use_cases.answer_query import StreamGroundedChatUseCase


class _StubRetriever:
    def retrieve_packet(
        self, query: str, active_claim_id: str | None = None
    ) -> GroundedPacket:
        return GroundedPacket(
            snapshot_revision="e742ac52d0a478788805d49b0b3acea889173d3c",
            total_claims=4070,
            total_open_obligations=2204,
            claims=(
                ClaimSnippet(
                    id="DER-52",
                    title="Local compatibility and overlap frustration",
                    bucket="DERIVED",
                    status_detail="LEAN4_AND_RUST_VERIFIED",
                    place="R4",
                    statement="Finite Z/2 context covers satisfy glues_iff_class_zero.",
                    holds_on=("U0_free_single_orbit",),
                ),
            ),
            atlas_excerpts=(("Rung R4 Information", "Context covers and parity checks."),),
            suggested_followups=("What terms does DER-52 hold on?",),
        )


class _FailingExternalProvider:
    @property
    def descriptor(self) -> ProviderDescriptor:
        return ProviderDescriptor(
            id="openai",
            label="OpenAI",
            available=True,
            default_model="gpt-4o-mini",
            kind="external_llm",
        )

    def stream_answer(
        self, request: ChatRequest, packet: GroundedPacket, system_prompt: str
    ) -> Iterator[ChatStreamEvent]:
        raise RuntimeError("Simulated HTTP 429 rate limit")


def test_chat_segregates_thoughts_citations_response_and_suggestions() -> None:
    uc = StreamGroundedChatUseCase(
        retriever=_StubRetriever(),
        providers={"local_index": DeterministicSnapshotProviderAdapter()},
    )
    events = list(
        uc.execute(
            ChatRequest(
                query="Explain DER-52",
                history=(
                    ChatTurn(role="user", content="Hello"),
                    ChatTurn(role="assistant", content="Hi"),
                ),
                provider="local_index",
            )
        )
    )
    kinds = [e.kind for e in events]
    assert ChatEventKind.THOUGHT in kinds
    assert ChatEventKind.CITATION in kinds
    assert ChatEventKind.FINAL_RESPONSE in kinds
    assert ChatEventKind.SUGGESTION in kinds
    assert kinds[-1] == ChatEventKind.DONE

    first_thought = kinds.index(ChatEventKind.THOUGHT)
    first_final = kinds.index(ChatEventKind.FINAL_RESPONSE)
    assert first_thought < first_final
    final_md = "".join(
        str(e.payload.get("text", ""))
        for e in events
        if e.kind == ChatEventKind.FINAL_RESPONSE
    )
    assert "DER-52" in final_md
    assert "Follow-up turn #2" in final_md


def test_external_provider_failure_falls_back_visibly_to_local_index() -> None:
    uc = StreamGroundedChatUseCase(
        retriever=_StubRetriever(),
        providers={
            "openai": _FailingExternalProvider(),
            "local_index": DeterministicSnapshotProviderAdapter(),
        },
    )
    events = list(uc.execute(ChatRequest(query="DER-52", history=(), provider="openai")))
    thoughts = " ".join(
        str(e.payload.get("text", ""))
        for e in events
        if e.kind == ChatEventKind.THOUGHT
    )
    assert "Simulated HTTP 429" in thoughts
    assert any(e.kind == ChatEventKind.FINAL_RESPONSE for e in events)
