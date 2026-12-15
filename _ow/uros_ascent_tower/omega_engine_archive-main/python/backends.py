"""Proposal backends behind one adapter interface.

The engine never talks to Groq/Ollama/Claude directly -- it talks to a
ProposalBackend. Tests run on StaticFixtureBackend; live models are smoke tests
only. Interface is synchronous for test simplicity (no pytest-asyncio needed);
live backends wrap the shared ``llm_providers`` client.
"""

from __future__ import annotations

import os
import sys
from dataclasses import dataclass, field
from typing import Dict, Protocol

_PY_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
if _PY_ROOT not in sys.path:
    sys.path.insert(0, _PY_ROOT)


@dataclass
class Proposal:
    """A proposal to feed the Symbol Game. ``kind`` tags the source modality."""

    content: str
    source: str = "fixture"
    kind: str = "text"  # text | llm_response | density | channel | json
    reasoning: str = ""  # retained chain-of-thought (never displayed raw)
    meta: Dict = field(default_factory=dict)


class ProposalBackend(Protocol):
    def propose(self, prompt: str, *, mode: str = "solve") -> Proposal: ...


class StaticFixtureBackend:
    """Returns canned proposals by key. The default test backend."""

    name = "fixture"

    def __init__(self, fixtures: Dict[str, Proposal] | None = None):
        self._fixtures = fixtures or {}

    def add(self, key: str, proposal: Proposal) -> None:
        self._fixtures[key] = proposal

    def propose(self, prompt: str, *, mode: str = "solve") -> Proposal:
        if prompt in self._fixtures:
            return self._fixtures[prompt]
        return Proposal(content=prompt, source="fixture", kind="text")


class _LiveBackend:
    """Wraps llm_providers.make_llm_client for a given provider (smoke only)."""

    def __init__(self, provider: str):
        self.name = provider
        from llm_providers import make_llm_client

        self._client = make_llm_client(provider)

    def propose(self, prompt: str, *, mode: str = "solve") -> Proposal:
        resp = self._client.ask("You are the Omega solver. Answer concisely.", prompt)
        return Proposal(
            content=getattr(resp, "content", str(resp)),
            source=getattr(self._client, "provider", self.name),
            kind="llm_response",
            reasoning=getattr(resp, "reasoning", "") or "",
            meta={"model": getattr(resp, "model", "unknown")},
        )


def GroqBackend() -> _LiveBackend:
    return _LiveBackend("groq")


def OllamaBackend() -> _LiveBackend:
    return _LiveBackend("ollama")


def CerebrasBackend() -> _LiveBackend:
    return _LiveBackend("cerebras")


class ClaudeFileBackend:
    """Reads a pre-recorded Claude response from a file (deterministic replay)."""

    name = "claude_file"

    def __init__(self, path: str):
        self._path = path

    def propose(self, prompt: str, *, mode: str = "solve") -> Proposal:
        with open(self._path, "r", encoding="utf-8") as f:
            return Proposal(content=f.read(), source="claude_file", kind="llm_response")
