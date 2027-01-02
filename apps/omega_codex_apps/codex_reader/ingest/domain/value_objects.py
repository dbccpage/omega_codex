"""Pure domain value objects with exact-type equality and ObligationStatusPolicy."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import re

from .errors import ErrorCode, ReaderIngestError
from .result import Err, Ok, Result

_HEX_SHA_RE = re.compile(r"^[0-9a-f]{40}$")
MAX_INLINE_BLOB_BYTES = 262_144  # 256 KiB
HEAD_EXCERPT_MAX_BYTES = 8_192
HEAD_EXCERPT_MAX_LINES = 120


@dataclass(frozen=True)
class GitRevision:
    sha: str

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.sha == other.sha

    @classmethod
    def parse(cls, raw: str) -> Result[GitRevision, ReaderIngestError]:
        cleaned = raw.strip().lower()
        if not _HEX_SHA_RE.match(cleaned):
            return Err(
                ReaderIngestError(
                    code=ErrorCode.INVALID_REVISION,
                    message=f"Expected 40-character lowercase hex Git SHA, got {raw!r}",
                )
            )
        return Ok(cls(sha=cleaned))


@dataclass(frozen=True)
class ClaimId:
    value: str

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return self.value == other.value

    @classmethod
    def parse(cls, raw: str) -> Result[ClaimId, ReaderIngestError]:
        cleaned = raw.strip()
        if not cleaned or any(ch.isspace() for ch in cleaned):
            return Err(
                ReaderIngestError(
                    code=ErrorCode.MALFORMED_SOURCE_DATA,
                    message=f"Invalid claim identifier: {raw!r}",
                )
            )
        return Ok(cls(value=cleaned))


class StatusCategory(str, Enum):
    DERIVED_VERIFIED = "DERIVED_VERIFIED"
    DERIVED_CONDITIONAL = "DERIVED_CONDITIONAL"
    OPEN_OBLIGATION = "OPEN_OBLIGATION"
    PRICED_OBLIGATION = "PRICED_OBLIGATION"
    SUPPLIED_HOST_TERMS = "SUPPLIED_HOST_TERMS"
    ARCHIVED_UNREPLAYED = "ARCHIVED_UNREPLAYED"
    UNRECONSTRUCTED_EMPIRICAL = "UNRECONSTRUCTED_EMPIRICAL"
    DISCHARGED_OBLIGATION = "DISCHARGED_OBLIGATION"
    PLANNED_STAGE = "PLANNED_STAGE"
    UNKNOWN = "UNKNOWN"


class PlaceGroup(str, Enum):
    SPINE_RUNG = "SPINE_RUNG"
    BAND = "BAND"
    INTAKE = "INTAKE"
    UNPLACED = "UNPLACED"


class LocatorHealthStatus(str, Enum):
    PRESENT = "PRESENT"
    MISSING = "MISSING"
    HASH_MISMATCH = "HASH_MISMATCH"
    TRUNCATED = "TRUNCATED"
    UNVERIFIED_EXTERNAL = "UNVERIFIED_EXTERNAL"


@dataclass(frozen=True)
class StatusClassification:
    category: StatusCategory
    is_open_obligation: bool

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (self.category, self.is_open_obligation) == (
            other.category,
            other.is_open_obligation,
        )


def classify_obligation_status(bucket: str, status_detail: str) -> StatusClassification:
    """Classify (bucket, status_detail) strictly from the actual DAG status vocabulary.

    Never assumes nonexistent strings such as EMPIRICAL_OPEN or IN_PROGRESS.
    """
    b = bucket.strip().upper()
    s = status_detail.strip().upper()

    if s == "DISCHARGED_PROOF_OBLIGATION":
        return StatusClassification(StatusCategory.DISCHARGED_OBLIGATION, False)
    if s == "OPEN_PROOF_OBLIGATION":
        return StatusClassification(StatusCategory.OPEN_OBLIGATION, True)
    if s in ("PRICED_PROOF_OBLIGATION", "UNFREEZING_CHOICE"):
        return StatusClassification(StatusCategory.PRICED_OBLIGATION, True)
    if s == "SUPPLIED_HOST_TERMS":
        return StatusClassification(StatusCategory.SUPPLIED_HOST_TERMS, True)
    if s == "ARCHIVED_UNREPLAYED_PAPER":
        return StatusClassification(StatusCategory.ARCHIVED_UNREPLAYED, True)
    if s == "UNRECONSTRUCTED_EMPIRICAL_WORKFLOW":
        return StatusClassification(StatusCategory.UNRECONSTRUCTED_EMPIRICAL, True)
    if s == "PLANNED_STAGE" or b == "IMAGINED":
        return StatusClassification(StatusCategory.PLANNED_STAGE, False)
    if s == "DERIVED_CONDITIONALLY":
        return StatusClassification(StatusCategory.DERIVED_CONDITIONAL, False)
    if s in (
        "LEAN4_AND_RUST_VERIFIED",
        "LEAN4_VERIFIED",
        "RUST_VERIFIED",
        "LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS",
    ) or b == "DERIVED":
        return StatusClassification(StatusCategory.DERIVED_VERIFIED, False)
    if b == "OWED":
        return StatusClassification(StatusCategory.OPEN_OBLIGATION, True)
    return StatusClassification(StatusCategory.UNKNOWN, False)


def classify_place_group(place: str) -> PlaceGroup:
    p = place.strip()
    if p.startswith("R") and len(p) >= 2 and p[1:].isdigit():
        return PlaceGroup.SPINE_RUNG
    if p == "B-INTAKE":
        return PlaceGroup.INTAKE
    if p.startswith("B-"):
        return PlaceGroup.BAND
    return PlaceGroup.UNPLACED


def is_deductive_edge_kind(kind: str) -> bool:
    """Separate deductive/terms edges from non-deductive motivates_bridge links."""
    return kind.strip().lower() != "motivates_bridge"


def content_type_for_path(path: str) -> str:
    lower = path.lower()
    if lower.endswith(".md"):
        return "text/markdown"
    if lower.endswith(".lean"):
        return "text/x-lean"
    if lower.endswith(".rs"):
        return "text/x-rust"
    if lower.endswith(".agda"):
        return "text/x-agda"
    if lower.endswith(".json") or lower.endswith(".jsonl"):
        return "application/json"
    if lower.endswith(".svg"):
        return "image/svg+xml"
    if lower.endswith(".pdf"):
        return "application/pdf"
    if lower.endswith(".tsv"):
        return "text/tab-separated-values"
    if lower.endswith(".yaml") or lower.endswith(".yml"):
        return "text/yaml"
    return "text/plain"


def build_bounded_excerpt(raw: bytes) -> tuple[str, int]:
    """Return a UTF-8 safe bounded head excerpt (<= 8 KB, <= 120 lines) for oversized files."""
    prefix = raw[:HEAD_EXCERPT_MAX_BYTES]
    while prefix:
        try:
            snippet = prefix.decode("utf-8")
            break
        except UnicodeDecodeError as exc:
            prefix = prefix[: exc.start] if exc.end == len(prefix) else prefix[:-1]
    else:
        snippet = ""
    lines = snippet.splitlines()
    bounded = lines[:HEAD_EXCERPT_MAX_LINES]
    excerpt = "\n".join(bounded)
    return excerpt, len(bounded)
