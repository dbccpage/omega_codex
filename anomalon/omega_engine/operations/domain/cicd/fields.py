"""Domain enums, strict base models, validators, and Annotated field types.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/domain/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:cicd:fields:v1
Scope fence: Pure domain value types, enums, and scalar validators; creates no execution authority.
"""

from __future__ import annotations

import re
import unicodedata
from enum import Enum
from pathlib import PurePosixPath
from typing import Annotated, Any, Literal

from pydantic import BaseModel, BeforeValidator, ConfigDict, field_validator

from anomalon.omega_engine.operations.domain.cicd.constants import (
    _IDENTIFIER_RE,
    _LOWER_GIT_OID_RE,
    _LOWER_SHA256_RE,
    _MAX_DETAIL_CHARACTERS,
    _SAFE_INTEGER_LIMIT,
)


class GateDisposition(str, Enum):
    """Execution disposition policy for a gate."""

    REQUIRED = "REQUIRED"
    ADVISORY = "ADVISORY"
    QUARANTINED = "QUARANTINED"


class GateStatus(str, Enum):
    """Terminal execution status of an individual gate run."""

    PASS = "PASS"
    FAIL = "FAIL"
    SKIP = "SKIP"
    BYPASS = "BYPASS"
    TIMEOUT = "TIMEOUT"
    UNAVAILABLE = "UNAVAILABLE"


class LocalCiVerdict(str, Enum):
    """Aggregate preflight verdict across all executed gates."""

    PREFLIGHT_PASS = "PREFLIGHT_PASS"
    PREFLIGHT_PASS_WITH_ADVISORY_FINDINGS = "PREFLIGHT_PASS_WITH_ADVISORY_FINDINGS"
    PREFLIGHT_FAIL = "PREFLIGHT_FAIL"


class _StrictFrozenModel(BaseModel):
    """Base model enforcing frozen immutability, strict typing, and no extra fields."""

    model_config = ConfigDict(
        extra="forbid",
        frozen=True,
        strict=True,
        validate_default=True,
    )


class _AuthorityNullModel(_StrictFrozenModel):
    """Base model guaranteeing zero execution authority creation."""

    authority_effect: Literal[None] = None
    creates_execution_authority: Literal[False] = False

    @field_validator("creates_execution_authority", mode="before")
    @classmethod
    def _validate_execution_authority(cls, value: Any) -> bool:
        if type(value) is not bool or value:  # noqa: E721
            raise ValueError("creates_execution_authority must be exact false")
        return value


def _canonical_text(value: Any, *, field: str, allow_empty: bool = False) -> str:
    """Validate that text is canonical, NFC-normalized, and free of control characters."""
    if not isinstance(value, str):
        raise ValueError(f"{field} must be a string")
    if (not value and not allow_empty) or value != value.strip():
        raise ValueError(f"{field} must not be empty or have edge whitespace")
    if any(0xD800 <= ord(character) <= 0xDFFF for character in value):
        raise ValueError(f"{field} must contain Unicode scalar values")
    if unicodedata.normalize("NFC", value) != value:
        raise ValueError(f"{field} must be NFC-normalized")
    if any(unicodedata.category(character) == "Cc" for character in value):
        raise ValueError(f"{field} must not contain control characters")
    return value


def _identifier(value: Any, *, field: str) -> str:
    """Validate that value is a lowercase stable identifier."""
    text = _canonical_text(value, field=field)
    if _IDENTIFIER_RE.fullmatch(text) is None:
        raise ValueError(f"{field} must be a lowercase stable identifier")
    return text


def _sha256(value: Any, *, field: str) -> str:
    """Validate that value is a 64-character lowercase hexadecimal SHA-256 digest."""
    text = _canonical_text(value, field=field)
    if _LOWER_SHA256_RE.fullmatch(text) is None:
        raise ValueError(f"{field} must be a lowercase SHA-256 digest")
    return text


def _git_oid(value: Any, *, field: str) -> str:
    """Validate that value is a 40-character lowercase hexadecimal Git commit OID."""
    text = _canonical_text(value, field=field)
    if _LOWER_GIT_OID_RE.fullmatch(text) is None:
        raise ValueError(f"{field} must be a full lowercase Git commit OID")
    return text


def _repo_path(value: Any, *, field: str, allow_dot: bool = False) -> str:
    """Validate that value is a normalized repository-relative POSIX path."""
    text = _canonical_text(value, field=field)
    if text == ".":
        if allow_dot:
            return text
        raise ValueError(f"{field} must name a repository-relative path")
    if text.startswith("/") or "\\" in text or ":" in text:
        raise ValueError(f"{field} must be a relative POSIX path")
    path = PurePosixPath(text)
    if any(part in {"", ".", ".."} for part in path.parts) or str(path) != text:
        raise ValueError(f"{field} must already be normalized")
    return text


def _argv_item(value: Any, *, field: str) -> str:
    """Validate an individual argument vector item as canonical text."""
    return _canonical_text(value, field=field)


def _sorted_unique(
    values: list[str] | tuple[str, ...], *, field: str, casefold_unique: bool = False
) -> tuple[str, ...]:
    """Validate that a sequence of strings is strictly sorted by UTF-8 bytes and unique."""
    result = tuple(values)
    if result != tuple(sorted(result, key=lambda item: item.encode("utf-8"))):
        raise ValueError(f"{field} must be sorted by UTF-8 ordinal bytes")
    if len(result) != len(set(result)):
        raise ValueError(f"{field} must be unique")
    if casefold_unique and len({item.casefold() for item in result}) != len(result):
        raise ValueError(f"{field} must be casefold collision-free")
    return result


def _validate_blob_oid(value: Any) -> str:
    text = _canonical_text(value, field="blob_oid")
    if re.fullmatch(r"[0-9a-f]{40}", text) is None:
        raise ValueError(
            "blob_oid must be exactly 40 lowercase hexadecimal characters"
        )
    return text


def _validate_optional_blob_oid(value: Any) -> str | None:
    if value is None:
        return None
    return _validate_blob_oid(value)


def _validate_optional_sha256(value: Any) -> str | None:
    if value is None:
        return None
    return _sha256(value, field="content_sha256")


def _validate_timeout_seconds(value: Any) -> int:
    if type(value) is not int or value < 0:  # noqa: E721
        raise ValueError("timeout_seconds must be a non-negative integer")
    return value


def _validate_duration_ms(value: Any) -> int:
    if type(value) is not int or not 0 <= value <= _SAFE_INTEGER_LIMIT:  # noqa: E721
        raise ValueError("duration_ms must be a non-negative safe integer")
    return value


def _validate_exit_code(value: Any) -> int | None:
    if value is None:
        return None
    if type(value) is not int or not -(1 << 31) <= value < (1 << 31):  # noqa: E721
        raise ValueError("exit_code must be a signed 32-bit integer or null")
    return value


def _validate_detail(value: Any) -> str:
    text = _canonical_text(value, field="detail")
    if len(text) > _MAX_DETAIL_CHARACTERS:
        raise ValueError(
            f"detail must not exceed {_MAX_DETAIL_CHARACTERS} characters"
        )
    return text


def _validate_residual_code(value: Any) -> str:
    text = _canonical_text(value, field="residual_code")
    if re.fullmatch(r"[A-Z][A-Z0-9_]*", text) is None:
        raise ValueError("residual_code must be an uppercase stable identifier")
    return text


def _validate_canonical_text(value: Any) -> str:
    return _canonical_text(value, field="text")


# Reusable Annotated Field Types
GateId = Annotated[str, BeforeValidator(lambda v: _identifier(v, field="gate_id"))]
ToolId = Annotated[str, BeforeValidator(lambda v: _identifier(v, field="tool_id"))]
AnchorName = Annotated[str, BeforeValidator(lambda v: _identifier(v, field="anchor name"))]

Sha256 = Annotated[str, BeforeValidator(lambda v: _sha256(v, field="sha256"))]
GitOid = Annotated[str, BeforeValidator(lambda v: _git_oid(v, field="git_oid"))]

RepoPath = Annotated[str, BeforeValidator(lambda v: _repo_path(v, field="repo_path"))]
RepoPathOrDot = Annotated[str, BeforeValidator(lambda v: _repo_path(v, field="cwd", allow_dot=True))]
EntrypointPath = Annotated[str, BeforeValidator(lambda v: _repo_path(v, field="entrypoint"))]
CandidatePath = Annotated[str, BeforeValidator(lambda v: _repo_path(v, field="candidate path"))]
AnchorPath = Annotated[str, BeforeValidator(lambda v: _repo_path(v, field="anchor path"))]

BlobOid = Annotated[str, BeforeValidator(_validate_blob_oid)]
OptionalBlobOid = Annotated[str | None, BeforeValidator(_validate_optional_blob_oid)]
OptionalSha256 = Annotated[str | None, BeforeValidator(_validate_optional_sha256)]

TimeoutSeconds = Annotated[int, BeforeValidator(_validate_timeout_seconds)]
DurationMs = Annotated[int, BeforeValidator(_validate_duration_ms)]
ExitCode = Annotated[int | None, BeforeValidator(_validate_exit_code)]
Detail = Annotated[str, BeforeValidator(_validate_detail)]
ResidualCode = Annotated[str, BeforeValidator(_validate_residual_code)]
CanonicalText = Annotated[str, BeforeValidator(_validate_canonical_text)]
