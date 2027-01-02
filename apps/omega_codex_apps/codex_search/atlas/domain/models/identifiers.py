"""Domain value objects for identifiers, revisions, digests, spans, budgets, and terms."""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import math
import re
from typing import Any, Iterable

from ..rop import AtlasErrorCode, Err, Ok, Refusal, Result

TOKEN_ESTIMATE_METHOD = "max_words_x1.35_and_utf8_bytes_div4"

_CLAIM_RE = re.compile(r"^(DER|OWE|TFQ|IMG)[-_]([0-9]{1,5})$", re.IGNORECASE)
_DAG_NODE_ID_RE = re.compile(r"^[A-Z][A-Z0-9_]*-[A-Za-z0-9_-]+$")
_SNAPSHOT_RE = re.compile(r"^[0-9a-fA-F]{4,40}$")
_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


def estimate_tokens(text: str) -> int:
    """Estimate token usage using the larger of whitespace*1.35 and UTF-8 bytes/4."""
    return max(1, math.ceil(len(text.split()) * 1.35), math.ceil(len(text.encode("utf-8")) / 4))


def packet_wire_size(packet: dict[str, Any]) -> int:
    """Measure serialized packet size including the digits of estimated_tokens_used."""
    measured = dict(packet)
    estimate = 0
    while True:
        measured["estimated_tokens_used"] = estimate
        size = estimate_tokens(json.dumps(measured, ensure_ascii=False) + "\n")
        if size == estimate:
            return size
        estimate = size


@dataclass(frozen=True)
class ClaimId:
    """Canonical normalized claim identifier (e.g., DER-52, OWE-01, TFQ-01)."""

    raw: str
    prefix: str
    number: str

    def __str__(self) -> str:
        return self.raw

    @classmethod
    def from_parts(cls, prefix: str, num: str) -> Result["ClaimId", Refusal]:
        if not isinstance(prefix, str) or not isinstance(num, str):
            return Err(Refusal(AtlasErrorCode.INVALID_IDENTIFIER, "Claim prefix and number must be strings"))
        upper = prefix.strip().upper()
        digits = num.strip()
        if upper not in {"DER", "OWE", "TFQ", "IMG"} or not digits.isdigit() or not (1 <= len(digits) <= 5):
            return Err(
                Refusal(
                    AtlasErrorCode.INVALID_IDENTIFIER,
                    f"Invalid claim identifier parts: {prefix!r}, {num!r}",
                )
            )
        if upper in {"DER", "OWE", "IMG"} and len(digits) == 1:
            normalized = f"{upper}-0{digits}"
        elif upper in {"DER", "OWE", "IMG"} and len(digits) == 2 and digits.startswith("0"):
            normalized = f"{upper}-{digits}"
        elif upper in {"DER", "OWE", "IMG"} and len(digits) <= 2:
            normalized = f"{upper}-{int(digits):02d}"
        else:
            normalized = f"{upper}-{digits}"
        _, norm_num = normalized.split("-", 1)
        return Ok(cls(raw=normalized, prefix=upper, number=norm_num))

    @classmethod
    def parse(cls, text: str) -> Result["ClaimId", Refusal]:
        if not isinstance(text, str):
            return Err(Refusal(AtlasErrorCode.INVALID_IDENTIFIER, "Claim identifier must be a string"))
        match = _CLAIM_RE.fullmatch(text.strip())
        if not match:
            return Err(
                Refusal(
                    AtlasErrorCode.INVALID_IDENTIFIER,
                    f"Invalid claim identifier: {text!r}",
                )
            )
        return cls.from_parts(match.group(1), match.group(2))


@dataclass(frozen=True)
class DagNodeId:
    """Domain-agnostic DAG v2 node identifier (e.g., DER-52, SYS-01, MED-12, THE-03)."""

    value: str

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.value == other.value

    def __hash__(self) -> int:
        return hash((DagNodeId, self.value))

    def __str__(self) -> str:
        return self.value

    @classmethod
    def parse(cls, raw: str) -> Result["DagNodeId", Refusal]:
        if not isinstance(raw, str):
            return Err(Refusal(AtlasErrorCode.INVALID_IDENTIFIER, "DAG v2 node identifier must be a string"))
        cleaned = raw.strip()
        if not _DAG_NODE_ID_RE.fullmatch(cleaned):
            return Err(
                Refusal(
                    AtlasErrorCode.INVALID_IDENTIFIER,
                    f"Invalid DAG v2 node identifier {raw!r}: expected ^[A-Z][A-Z0-9_]*-[A-Za-z0-9_-]+$",
                )
            )
        return Ok(cls(value=cleaned))


@dataclass(frozen=True)
class SnapshotRevision:
    """Validated 4..40-char hexadecimal Git commit prefix or full SHA-1."""

    value: str

    def __str__(self) -> str:
        return self.value

    @classmethod
    def parse(cls, raw: str) -> Result["SnapshotRevision", Refusal]:
        if not isinstance(raw, str):
            return Err(
                Refusal(
                    AtlasErrorCode.INVALID_REVISION,
                    f"Invalid snapshot revision prefix {raw!r}: must be 4..40 hexadecimal characters.",
                )
            )
        req = raw.strip()
        if not _SNAPSHOT_RE.fullmatch(req):
            return Err(
                Refusal(
                    AtlasErrorCode.INVALID_REVISION,
                    f"Invalid snapshot revision prefix {raw!r}: must be 4..40 hexadecimal characters.",
                )
            )
        return Ok(cls(value=req))


@dataclass(frozen=True)
class Sha256Digest:
    """Validated lowercase 64-hex-digit SHA-256 content digest."""

    value: str

    def __str__(self) -> str:
        return self.value

    @classmethod
    def parse(cls, raw: Any, field_name: str = "sha256") -> Result["Sha256Digest", Refusal]:
        if not isinstance(raw, str) or not _SHA256_RE.fullmatch(raw):
            return Err(
                Refusal(
                    AtlasErrorCode.EXPORT_DIGEST_MISMATCH,
                    f"Missing or invalid {field_name}",
                )
            )
        return Ok(cls(value=raw))

    @classmethod
    def of_bytes(cls, data: bytes) -> "Sha256Digest":
        return cls(value=hashlib.sha256(data).hexdigest())


@dataclass(frozen=True)
class LineSpan:
    """1-based inclusive source line span."""

    start: int
    end: int

    def as_list(self) -> list[int]:
        return [self.start, self.end]

    @classmethod
    def create(
        cls,
        start: int,
        end: int,
        total_lines: int | None = None,
        path: str = "<source>",
    ) -> Result["LineSpan", Refusal]:
        if type(start) is not int or type(end) is not int:
            return Err(Refusal(AtlasErrorCode.INVALID_LINE_SPAN, "Line span bounds must be integers"))
        if start < 1 or start > end or (total_lines is not None and end > total_lines):
            bound_msg = f" (1..{total_lines})" if total_lines is not None else ""
            return Err(
                Refusal(
                    AtlasErrorCode.INVALID_LINE_SPAN,
                    f"Requested span {start}..{end} outside {path}{bound_msg}",
                )
            )
        return Ok(cls(start=start, end=end))


@dataclass(frozen=True)
class TokenBudget:
    """Positive packet token budget."""

    limit: int

    @classmethod
    def create(cls, value: Any, max_budget: int | None = 4000) -> Result["TokenBudget", Refusal]:
        if type(value) is not int or value <= 0:
            return Err(
                Refusal(
                    AtlasErrorCode.INVALID_BUDGET,
                    f"Token budget must be a positive integer, got {value!r}",
                )
            )
        if max_budget is not None and value > max_budget:
            return Err(
                Refusal(
                    AtlasErrorCode.INVALID_BUDGET,
                    f"build-packet requires a positive budget of at most {max_budget} estimated tokens",
                )
            )
        return Ok(cls(limit=value))


@dataclass(frozen=True)
class Terms:
    """Immutable ordered set of `holds_on` terms supplying applicability conditions."""

    names: tuple[str, ...] = ()

    @classmethod
    def from_iterable(cls, items: Iterable[str]) -> "Terms":
        deduped: list[str] = []
        seen: set[str] = set()
        for item in items:
            if item not in seen:
                seen.add(item)
                deduped.append(item)
        return cls(names=tuple(deduped))

    def contains_all(self, required: Iterable[str]) -> bool:
        own = set(self.names)
        return set(required).issubset(own)

    def intersection(self, other: "Terms") -> "Terms":
        other_set = set(other.names)
        return Terms(names=tuple(name for name in self.names if name in other_set))

    def to_list(self) -> list[str]:
        return list(self.names)
