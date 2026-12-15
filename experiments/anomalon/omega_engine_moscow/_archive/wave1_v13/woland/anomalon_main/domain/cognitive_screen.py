"""Defensive screen input for a Woland bout. AuthorityEffect: None.

The screen reads text that was handed to the bout. It does not produce, send,
or target anything. A feed case carries a digest and no text.
"""

from __future__ import annotations

import hashlib
from collections.abc import Mapping
from dataclasses import dataclass
from enum import Enum
from typing import Protocol

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result

SCREEN_INPUT_SCHEMA = "omega.woland.cognitive-screen-input.v1"
FEED_CASE_SCHEMA = "omega.cogwar.feed-screen-case.v1"
_LOCUS = "omega_engine_woland.domain.cognitive_screen"


class ScreenSubjectKind(str, Enum):
    BOUT_PROMPT = "BOUT_PROMPT"
    CANDIDATE = "CANDIDATE"
    FEED_ITEM = "FEED_ITEM"
    COUNCIL_REPLAY_TURN = "COUNCIL_REPLAY_TURN"


@dataclass(frozen=True)
class CognitiveScreenInputV1:
    subject_kind: ScreenSubjectKind
    text: str | None
    source_ref: str
    content_sha256: str
    carried_residuals: tuple[str, ...] = ()
    schema: str = SCREEN_INPUT_SCHEMA

    @classmethod
    def of_text(
        cls, kind: ScreenSubjectKind, text: str, *, source_ref: str
    ) -> CognitiveScreenInputV1:
        if type(text) is not str:
            raise TypeError("text must be an exact str")
        if type(kind) is not ScreenSubjectKind:
            raise TypeError("subject kind must be a ScreenSubjectKind")
        return cls(
            subject_kind=kind,
            text=text,
            source_ref=source_ref,
            content_sha256=hashlib.sha256(text.encode()).hexdigest(),
            carried_residuals=(),
        )


@dataclass(frozen=True)
class CognitiveScreenVerdictV1:
    status: str
    matched_uids: tuple[str, ...]
    matched_indicators: dict[str, tuple[str, ...]]
    carried_residuals: tuple[str, ...] = ()
    authority_effect: str = "None"


class CognitiveScreenPort(Protocol):
    def screen(self, item: CognitiveScreenInputV1) -> Result[CognitiveScreenVerdictV1, Refusal]: ...


def from_feed_case(case: Mapping) -> Result[CognitiveScreenInputV1, Refusal]:
    """Map one feed-screen case. The case has a digest and no text."""
    if type(case) is not dict and not isinstance(case, Mapping):
        return Err(Refusal("FEED_CASE_SCHEMA_REFUSED", "feed case must be a mapping", _LOCUS))
    if case.get("schema") != FEED_CASE_SCHEMA:
        return Err(Refusal(
            "FEED_CASE_SCHEMA_REFUSED",
            "feed case schema must be omega.cogwar.feed-screen-case.v1",
            _LOCUS,
        ))
    feed = case.get("feed_item")
    if not isinstance(feed, Mapping):
        return Err(Refusal("FEED_CASE_SCHEMA_REFUSED", "feed case has no feed_item", _LOCUS))
    residual = feed.get("residual")
    carried = (residual,) if type(residual) is str and residual else ()
    text_sha = feed.get("text_sha256")
    if type(text_sha) is not str:
        text_sha = ""
    item_id = feed.get("item_id")
    return Ok(CognitiveScreenInputV1(
        subject_kind=ScreenSubjectKind.FEED_ITEM,
        text=None,
        source_ref=item_id if type(item_id) is str else "",
        content_sha256=text_sha,
        carried_residuals=carried,
    ))


__all__ = [
    "FEED_CASE_SCHEMA",
    "SCREEN_INPUT_SCHEMA",
    "CognitiveScreenInputV1",
    "CognitiveScreenPort",
    "CognitiveScreenVerdictV1",
    "ScreenSubjectKind",
    "from_feed_case",
]
