"""Pure domain models for provider-agnostic SSE grounded chat."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class ChatEventKind(str, Enum):
    META = "META"
    THOUGHT = "THOUGHT"
    CITATION = "CITATION"
    FINAL_RESPONSE = "FINAL_RESPONSE"
    SUGGESTION = "SUGGESTION"
    ERROR = "ERROR"
    DONE = "DONE"


@dataclass(frozen=True)
class ChatTurn:
    role: str  # "user" | "assistant"
    content: str


@dataclass(frozen=True)
class ChatRequest:
    query: str
    history: tuple[ChatTurn, ...]
    provider: str = "auto"
    model: str | None = None
    active_claim_id: str | None = None


@dataclass(frozen=True)
class ClaimSnippet:
    id: str
    title: str
    bucket: str
    status_detail: str
    place: str
    statement: str
    holds_on: tuple[str, ...]


@dataclass(frozen=True)
class GroundedPacket:
    snapshot_revision: str
    total_claims: int
    total_open_obligations: int
    claims: tuple[ClaimSnippet, ...]
    atlas_excerpts: tuple[tuple[str, str], ...]
    suggested_followups: tuple[str, ...]


@dataclass(frozen=True)
class ProviderDescriptor:
    id: str
    label: str
    available: bool
    default_model: str
    kind: str  # "external_llm" | "deterministic_local"


@dataclass(frozen=True)
class ChatStreamEvent:
    kind: ChatEventKind
    payload: dict[str, object]
