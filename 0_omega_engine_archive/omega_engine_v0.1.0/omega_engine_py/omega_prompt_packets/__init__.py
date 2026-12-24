"""omega_prompt_packets: Prompt packets subpackage facade."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import hashlib
from typing import Any, Mapping

from omega_symbol_game.research_packets import digest_payload


class CarrierKind(str, Enum):
    USER_PROMPT = "USER_PROMPT"
    SYSTEM_PROMPT = "SYSTEM_PROMPT"
    LLM_RESPONSE = "LLM_RESPONSE"
    OPAQUE_TEXT = "OPAQUE_TEXT"
    PROMPT = "PROMPT"


@dataclass
class HexId:
    hex_digest: str = "00" * 32


@dataclass
class PromptPacketCore:
    raw: str = ""
    kind: CarrierKind = CarrierKind.USER_PROMPT

    @property
    def content_blake3(self) -> str:
        return hashlib.sha256(self.raw.encode("utf-8")).hexdigest()

    @property
    def schema_version(self) -> str:
        return "v1"

    @property
    def shape_id(self) -> HexId:
        h = hashlib.sha256(f"shape:{self.raw}".encode("utf-8")).hexdigest()
        return HexId(hex_digest=h)

    @property
    def packet_id(self) -> HexId:
        h = hashlib.sha256(f"packet:{self.raw}".encode("utf-8")).hexdigest()
        return HexId(hex_digest=h)

    @classmethod
    def from_raw(cls, text: str, kind: CarrierKind = CarrierKind.USER_PROMPT) -> PromptPacketCore:
        return cls(raw=text, kind=kind)


@dataclass
class PromptPacketRecord:
    raw: str = ""
    kind: CarrierKind = CarrierKind.USER_PROMPT
    sha256: str = ""

    @property
    def core(self) -> PromptPacketCore:
        return PromptPacketCore(raw=self.raw, kind=self.kind)

    @classmethod
    def from_raw(cls, text: str, kind: CarrierKind = CarrierKind.USER_PROMPT) -> PromptPacketRecord:
        h = hashlib.sha256(text.encode("utf-8")).hexdigest()
        return cls(raw=text, kind=kind, sha256=h)


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


__all__ = [
    "digest_payload",
    "sha256_text",
    "CarrierKind",
    "PromptPacketCore",
    "PromptPacketRecord",
]
