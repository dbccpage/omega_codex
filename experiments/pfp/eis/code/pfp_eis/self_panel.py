"""Caller-supplied finite fixtures with checked byte custody; no cleanliness oracle.

AuthorityEffect: None. GenesisEffect: None.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import re


def canonical_sha256(value: dict) -> str:
    raw = json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return hashlib.sha256(raw.encode("utf-8")).hexdigest()


def require_text(value: str, field: str) -> None:
    if type(value) is not str or not value.strip():
        raise ValueError(f"{field} must be a nonempty exact str")
    try:
        value.encode("utf-8")
    except UnicodeEncodeError as error:
        raise ValueError(f"{field} must be UTF-8 encodable") from error


def require_digest(value: str, field: str) -> None:
    if type(value) is not str or re.fullmatch(r"[0-9a-f]{64}", value) is None:
        raise ValueError(f"{field} must be a lowercase SHA-256 hex digest")


@dataclass(frozen=True, slots=True)
class SelfPanelEntry:
    entry_id: str
    content: str
    content_sha256: str

    def __post_init__(self) -> None:
        require_text(self.entry_id, "entry_id")
        if type(self.content) is not str:
            raise TypeError("content must be an exact str")
        require_digest(self.content_sha256, "content_sha256")
        if hashlib.sha256(self.content.encode("utf-8")).hexdigest() != self.content_sha256:
            raise ValueError("CONTENT_DIGEST_MISMATCH")


@dataclass(frozen=True, slots=True)
class SelfPanel:
    entries: tuple[SelfPanelEntry, ...]
    fixture_count: int
    sealed_sha256: str
    authority_effect: str = "None"
    genesis_effect: str = "None"

    def __post_init__(self) -> None:
        if type(self.entries) is not tuple or not self.entries:
            raise ValueError("EMPTY_OR_INVALID_SELF_PANEL")
        if any(type(entry) is not SelfPanelEntry for entry in self.entries):
            raise TypeError("entries must contain exact SelfPanelEntry values")
        if len({entry.entry_id for entry in self.entries}) != len(self.entries):
            raise ValueError("DUPLICATE_ENTRY_ID")
        if type(self.fixture_count) is not int or self.fixture_count != len(self.entries):
            raise ValueError("FIXTURE_COUNT_MISMATCH")
        require_text(self.authority_effect, "authority_effect")
        require_text(self.genesis_effect, "genesis_effect")
        if self.authority_effect != "None" or self.genesis_effect != "None":
            raise ValueError("effects must be None")
        require_digest(self.sealed_sha256, "sealed_sha256")
        if canonical_sha256(self.payload(self.entries)) != self.sealed_sha256:
            raise ValueError("PANEL_DIGEST_MISMATCH")

    @staticmethod
    def payload(entries: tuple[SelfPanelEntry, ...]) -> dict:
        return {
            "entries": [{"entry_id": e.entry_id, "content_sha256": e.content_sha256}
                        for e in entries],
            "fixture_count": len(entries),
        }

    @classmethod
    def from_strings(cls, strings: list[str] | tuple[str, ...]) -> SelfPanel:
        if type(strings) not in (list, tuple) or not strings:
            raise ValueError("self fixtures must be a nonempty list or tuple")
        if any(type(text) is not str for text in strings):
            raise TypeError("every fixture must be an exact str")
        entries = tuple(SelfPanelEntry(
            f"SP-MOCK-{i + 1:04d}", text, hashlib.sha256(text.encode("utf-8")).hexdigest()
        ) for i, text in enumerate(strings))
        return cls(entries, len(entries), canonical_sha256(cls.payload(entries)))
