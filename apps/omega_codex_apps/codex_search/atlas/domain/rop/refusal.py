"""Canonical typed refusal value object and error codes for Atlas ROP."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import re
from typing import Any
import unicodedata

_IDENTIFIER = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._:/@-]*$")


class AtlasErrorCode(str, Enum):
    """Canonical typed refusal codes across the Atlas domain and use cases."""

    INVALID_IDENTIFIER = "INVALID_IDENTIFIER"
    INVALID_REVISION = "INVALID_REVISION"
    AMBIGUOUS_SNAPSHOT = "AMBIGUOUS_SNAPSHOT"
    UNKNOWN_SNAPSHOT = "UNKNOWN_SNAPSHOT"
    NO_SNAPSHOTS = "NO_SNAPSHOTS"
    INVALID_LINE_SPAN = "INVALID_LINE_SPAN"
    INVALID_BUDGET = "INVALID_BUDGET"
    INSUFFICIENT_PACKET_BUDGET = "INSUFFICIENT_PACKET_BUDGET"
    INVALID_DEPTH = "INVALID_DEPTH"
    INVALID_LIMIT = "INVALID_LIMIT"
    MISSING_EXPORT_FILE = "MISSING_EXPORT_FILE"
    EXPORT_DIGEST_MISMATCH = "EXPORT_DIGEST_MISMATCH"
    EXPORT_ROW_COUNT_MISMATCH = "EXPORT_ROW_COUNT_MISMATCH"
    SNAPSHOT_REVISION_MISMATCH = "SNAPSHOT_REVISION_MISMATCH"
    INVALID_DAG_SCHEMA = "INVALID_DAG_SCHEMA"
    DUPLICATE_IDENTIFIER = "DUPLICATE_IDENTIFIER"
    UNKNOWN_EDGE_ENDPOINT = "UNKNOWN_EDGE_ENDPOINT"
    STALE_CROSSWALK = "STALE_CROSSWALK"
    INVALID_RELOCATION = "INVALID_RELOCATION"
    HISTORICAL_EDGE_MUTATION = "HISTORICAL_EDGE_MUTATION"
    HISTORICAL_SPINE_MUTATION = "HISTORICAL_SPINE_MUTATION"
    LEDGER_MISMATCH = "LEDGER_MISMATCH"
    MISSING_EDITION_ANCHOR = "MISSING_EDITION_ANCHOR"
    MISSING_EMBEDDED_PAYLOAD = "MISSING_EMBEDDED_PAYLOAD"
    CARD_SECTION_MISMATCH = "CARD_SECTION_MISMATCH"
    CARD_FIELD_ORDER_MISMATCH = "CARD_FIELD_ORDER_MISMATCH"
    SOURCE_DIGEST_MISMATCH = "SOURCE_DIGEST_MISMATCH"
    UNKNOWN_RESULT = "UNKNOWN_RESULT"
    MISSING_ROOT_TERMS = "MISSING_ROOT_TERMS"
    ZERO_BUDGET_GUARD = "ZERO_BUDGET_GUARD"
    EXTERNAL_TOOL_FAILED = "EXTERNAL_TOOL_FAILED"
    IO_ERROR = "IO_ERROR"
    GIT_ERROR = "GIT_ERROR"
    STORAGE_ERROR = "STORAGE_ERROR"
    VALIDATION_ERROR = "VALIDATION_ERROR"


def _require_text(value: Any, field: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"{field} must be a non-empty string")
    return unicodedata.normalize("NFC", value.strip())


def _require_identifier(value: Any, field: str) -> str:
    normalized = _require_text(value, field)
    if _IDENTIFIER.fullmatch(normalized) is None:
        raise ValueError(f"{field} must be a canonical identifier")
    return normalized


@dataclass(frozen=True)
class Refusal:
    """Immutable, hashable typed failure value carried by Err."""

    code: AtlasErrorCode | str
    message: str
    locus: str = ""
    details: tuple[tuple[str, str], ...] = ()

    def __post_init__(self) -> None:
        raw_code = self.code.value if isinstance(self.code, AtlasErrorCode) else self.code
        normalized_code = _require_identifier(raw_code, "code")
        try:
            typed_code: AtlasErrorCode | str = AtlasErrorCode(normalized_code)
        except ValueError:
            typed_code = normalized_code
        object.__setattr__(self, "code", typed_code)
        object.__setattr__(self, "message", _require_text(self.message, "message"))
        if self.locus:
            object.__setattr__(self, "locus", _require_text(self.locus, "locus"))
        normalized = tuple((_require_text(k, "detail key"), str(v)) for k, v in self.details)
        if len({key for key, _ in normalized}) != len(normalized):
            raise ValueError("refusal detail keys must be unique")
        object.__setattr__(self, "details", tuple(sorted(normalized)))

    @property
    def code_str(self) -> str:
        return self.code.value if isinstance(self.code, AtlasErrorCode) else str(self.code)

    def to_dict(self) -> dict[str, Any]:
        return {
            "code": self.code_str,
            "message": self.message,
            "locus": self.locus,
            "details": {key: value for key, value in self.details},
        }
