"""Pure domain ports for provider-agnostic chat and snapshot retrieval."""

from __future__ import annotations

from typing import Iterator, Protocol

from .models import (
    ChatRequest,
    ChatStreamEvent,
    GroundedPacket,
    ProviderDescriptor,
)


class SnapshotRetrieverPort(Protocol):
    def retrieve_packet(
        self, query: str, active_claim_id: str | None = None
    ) -> GroundedPacket: ...


class LlmProviderPort(Protocol):
    @property
    def descriptor(self) -> ProviderDescriptor: ...

    def stream_answer(
        self,
        request: ChatRequest,
        packet: GroundedPacket,
        system_prompt: str,
    ) -> Iterator[ChatStreamEvent]: ...
