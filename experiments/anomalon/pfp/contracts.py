"""Wave 1 PFP protocol contracts (allowlist stimulus projection and canonical JSON).

AuthorityEffect: None.
GenesisEffect: None.

What this supports:
- Strict Pydantic v2 allowlist projection (`StimulusProjectionV1`) replacing the
  `HIDDEN_KEYS` denylist in `experiments/pfp/pfp/use_cases/pfp_prompt.py`.
- Exact-integer / float-refusing canonical JSON serialization (`CanonicalJsonProfileV1`)
  converging onto `omega-canonical-v1` and `rfc8785-jcs` per Wave 0 lock `W-02`.

What this does not support:
- Compilation or execution of Rust crates (`cargo` / `lake`), live provider calls,
  or promotion authority (`AuthorityEffect` remains `"None"`).
"""

from __future__ import annotations

import hashlib
import json
import math
import re
from collections.abc import Mapping
from typing import Any, Literal

from pydantic import BaseModel, ConfigDict, StrictStr, field_validator, model_validator

AUTHORITY_EFFECT_NONE: Literal["None"] = "None"
CANONICAL_MARKER_V1: Literal["omega-canonical-v1"] = "omega-canonical-v1"
RFC8785_JCS_PROFILE: Literal["rfc8785-jcs"] = "rfc8785-jcs"
SUPPORTED_CANONICAL_PROFILES: frozenset[str] = frozenset(
    {CANONICAL_MARKER_V1, RFC8785_JCS_PROFILE}
)
MAX_SAFE_JCS_INTEGER: int = (1 << 53) - 1
_SHA256_HEX_RE = re.compile(r"^[0-9a-f]{64}$")

ALLOWED_STIMULUS_KEYS: frozenset[str] = frozenset(
    {
        "task_id",
        "attempt_id",
        "objective",
        "public_input",
        "answer_schema",
        "input_sha256",
        "authority_effect",
    }
)
REQUIRED_STIMULUS_KEYS: frozenset[str] = frozenset(
    {"task_id", "objective", "public_input", "answer_schema"}
)

# Exhaustive set of normalized forbidden keys refused recursively inside nested
# `public_input` and `answer_schema` mappings (and refused at top level via
# `ALLOWED_STIMULUS_KEYS`). Includes legacy `HIDDEN_KEYS`, oracle/answer synonyms,
# provider/secret headers, and authority-bearing fields.
FORBIDDEN_NESTED_KEYS: frozenset[str] = frozenset(
    {
        "held_out_terms",
        "test_databases",
        "ground_truth",
        "groundtruth",
        "optimal_cost",
        "solution",
        "category",
        "note",
        "oracle_answer",
        "oracle",
        "host_diagnostics",
        "judge_diagnostics",
        "checker_diagnostics",
        "diagnostics",
        "expected",
        "answer",
        "gold",
        "gold_answer",
        "reference_answer",
        "target_answer",
        "correct_answer",
        "label",
        "labels",
        "rubric",
        "grading_key",
        "grader_notes",
        "hidden_tests",
        "private_tests",
        "sealed_grader",
        "sealed_tests",
        "api_key",
        "apikey",
        "secret",
        "secrets",
        "secret_key",
        "private_key",
        "token",
        "access_token",
        "refresh_token",
        "api_token",
        "auth_token",
        "bearer_token",
        "bearer",
        "authorization",
        "auth_header",
        "headers",
        "provider_headers",
        "provider_secrets",
        "omega_provider_secret_headers",
        "openrouter_api_key",
        "credentials",
        "password",
        "authorized_by",
        "authority_effect",
        "promoted",
        "promotion_decision",
        "admitted_by",
        "admission",
    }
)

_FORBIDDEN_KEY_PREFIXES: tuple[str, ...] = (
    "expected_",
    "oracle_",
    "secret_",
    "private_",
    "sealed_",
    "hidden_",
    "gold_",
    "judge_",
    "checker_",
)
_FORBIDDEN_KEY_SUFFIXES: tuple[str, ...] = (
    "_expected",
    "_oracle",
    "_secret",
    "_secrets",
    "_password",
    "_api_key",
    "_credentials",
    "_ground_truth",
    "_diagnostics",
)


class RefusalError(ValueError):
    """Typed fail-closed refusal carrying a machine-readable code and path."""

    def __init__(self, code: str, detail: str, *, field_path: str | None = None) -> None:
        self.code = code
        self.detail = detail
        self.field_path = field_path
        message = f"{code}: {detail}" if field_path is None else f"{code} ({field_path}): {detail}"
        super().__init__(message)


def _normalize_key(key: str) -> str:
    return key.strip().lower().replace("-", "_")


def _is_forbidden_nested_key(key: str) -> bool:
    norm = _normalize_key(key)
    if norm in FORBIDDEN_NESTED_KEYS:
        return True
    if norm.startswith(_FORBIDDEN_KEY_PREFIXES) or norm.endswith(_FORBIDDEN_KEY_SUFFIXES):
        return True
    return (
        "secret_header" in norm
        or "api_key" in norm
        or "ground_truth" in norm
        or "omega_provider_secret" in norm
    )


def _validate_utf8_str(text: str, *, path: str) -> None:
    try:
        text.encode("utf-8")
    except UnicodeEncodeError as exc:
        raise RefusalError(
            "INVALID_UTF8_STRING",
            "lone surrogate or unencodable string is forbidden",
            field_path=path,
        ) from exc


def _validate_exact_json_value(
    value: Any,
    *,
    path: str = "$",
    max_safe_int: int | None = None,
) -> None:
    if value is None:
        return
    if type(value) is bool:
        return
    if type(value) is float:
        if math.isnan(value) or math.isinf(value):
            raise RefusalError(
                "NON_FINITE_FLOAT",
                f"non-finite float {value!r} is forbidden",
                field_path=path,
            )
        raise RefusalError(
            "FLOAT_FORBIDDEN",
            f"floating-point value {value!r} is forbidden",
            field_path=path,
        )
    if type(value) is int:
        if max_safe_int is not None and abs(value) > max_safe_int:
            raise RefusalError(
                "INTEGER_OUT_OF_RANGE",
                f"integer {value} exceeds JCS safe bound +/-{max_safe_int}",
                field_path=path,
            )
        return
    if type(value) is str:
        _validate_utf8_str(value, path=path)
        return
    if type(value) is list:
        for idx, item in enumerate(value):
            _validate_exact_json_value(item, path=f"{path}[{idx}]", max_safe_int=max_safe_int)
        return
    if type(value) is dict:
        for key, item in value.items():
            if type(key) is not str:
                raise RefusalError(
                    "INVALID_JSON_KEY",
                    f"mapping key must be exact str, got {type(key).__name__}",
                    field_path=path,
                )
            _validate_utf8_str(key, path=f"{path}.{key}")
            _validate_exact_json_value(item, path=f"{path}.{key}", max_safe_int=max_safe_int)
        return
    raise RefusalError(
        "UNSUPPORTED_JSON_VALUE",
        f"unsupported exact JSON value type {type(value).__name__}",
        field_path=path,
    )


def _to_omega_canonical_wire(value: Any) -> list[Any]:
    if value is None:
        return [CANONICAL_MARKER_V1, "null", None]
    if type(value) is bool:
        return [CANONICAL_MARKER_V1, "bool", value]
    if type(value) is int:
        return [CANONICAL_MARKER_V1, "int", str(value)]
    if type(value) is str:
        return [CANONICAL_MARKER_V1, "string", value]
    if type(value) is list:
        return [CANONICAL_MARKER_V1, "list", [_to_omega_canonical_wire(item) for item in value]]
    if type(value) is dict:
        body: list[Any] = [
            [CANONICAL_MARKER_V1, "string", "builtins"],
            [CANONICAL_MARKER_V1, "string", "dict"],
        ]
        for key in sorted(value.keys()):
            body.append(
                [
                    CANONICAL_MARKER_V1,
                    "entry",
                    [
                        [CANONICAL_MARKER_V1, "string", key],
                        _to_omega_canonical_wire(value[key]),
                    ],
                ]
            )
        return [CANONICAL_MARKER_V1, "mapping", body]
    raise RefusalError(
        "UNSUPPORTED_JSON_VALUE",
        f"unsupported canonical wire value type {type(value).__name__}",
    )


def _format_es_string(text: str) -> str:
    out = ['"']
    for ch in text:
        code = ord(ch)
        if ch == '"':
            out.append('\\"')
        elif ch == "\\":
            out.append("\\\\")
        elif ch == "\b":
            out.append("\\b")
        elif ch == "\f":
            out.append("\\f")
        elif ch == "\n":
            out.append("\\n")
        elif ch == "\r":
            out.append("\\r")
        elif ch == "\t":
            out.append("\\t")
        elif code < 0x20:
            out.append(f"\\u{code:04x}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def _serialize_rfc8785_jcs(value: Any) -> str:
    if value is None:
        return "null"
    if type(value) is bool:
        return "true" if value else "false"
    if type(value) is int:
        return str(value)
    if type(value) is str:
        return _format_es_string(value)
    if type(value) is list:
        return "[" + ",".join(_serialize_rfc8785_jcs(item) for item in value) + "]"
    if type(value) is dict:
        ordered_keys = sorted(value.keys(), key=lambda k: k.encode("utf-16-be"))
        parts = [
            f"{_format_es_string(k)}:{_serialize_rfc8785_jcs(value[k])}" for k in ordered_keys
        ]
        return "{" + ",".join(parts) + "}"
    raise RefusalError(
        "UNSUPPORTED_JSON_VALUE",
        f"unsupported JCS value type {type(value).__name__}",
    )


def _scan_nested_forbidden_keys(value: Any, *, path: str) -> None:
    if type(value) is dict:
        for key, item in value.items():
            if type(key) is not str:
                raise RefusalError(
                    "INVALID_JSON_KEY",
                    f"mapping key must be exact str, got {type(key).__name__}",
                    field_path=path,
                )
            child_path = f"{path}.{key}"
            if _is_forbidden_nested_key(key):
                raise RefusalError(
                    "FORBIDDEN_NESTED_KEY",
                    f"forbidden secret, synonym, or authority key {key!r} is refused",
                    field_path=child_path,
                )
            _scan_nested_forbidden_keys(item, path=child_path)
    elif type(value) is list:
        for idx, item in enumerate(value):
            _scan_nested_forbidden_keys(item, path=f"{path}[{idx}]")


class CanonicalJsonProfileV1(BaseModel):
    """Exact-value canonical JSON serializer for `omega-canonical-v1` and `rfc8785-jcs`.

    AuthorityEffect: None.
    Refuses `float`, `NaN`, `Inf`, and any non-declared profile with `RefusalError`.
    """

    model_config = ConfigDict(extra="forbid", frozen=True, strict=True)

    profile: Literal["omega-canonical-v1", "rfc8785-jcs"]
    authority_effect: Literal["None"] = AUTHORITY_EFFECT_NONE

    @classmethod
    def from_name(cls, profile: str) -> CanonicalJsonProfileV1:
        if type(profile) is not str or profile not in SUPPORTED_CANONICAL_PROFILES:
            raise RefusalError(
                "UNSUPPORTED_CANONICAL_PROFILE",
                f"expected one of {sorted(SUPPORTED_CANONICAL_PROFILES)}, got {profile!r}",
                field_path="profile",
            )
        if profile == CANONICAL_MARKER_V1:
            return cls(profile=CANONICAL_MARKER_V1)
        return cls(profile=RFC8785_JCS_PROFILE)

    def validate_value(self, value: Any, *, path: str = "$") -> None:
        max_safe = MAX_SAFE_JCS_INTEGER if self.profile == RFC8785_JCS_PROFILE else None
        _validate_exact_json_value(value, path=path, max_safe_int=max_safe)

    def serialize(self, value: Any) -> str:
        self.validate_value(value)
        if self.profile == CANONICAL_MARKER_V1:
            wire = _to_omega_canonical_wire(value)
            return json.dumps(wire, ensure_ascii=False, separators=(",", ":"), allow_nan=False)
        return _serialize_rfc8785_jcs(value)

    def encode_bytes(self, value: Any) -> bytes:
        return self.serialize(value).encode("utf-8")

    def sha256(self, value: Any) -> str:
        return hashlib.sha256(self.encode_bytes(value)).hexdigest()


class StimulusProjectionV1(BaseModel):
    """Strict allowlist stimulus projection replacing `HIDDEN_KEYS` denylist.

    AuthorityEffect: None.
    Allows only `task_id`, `attempt_id`, `objective`, `public_input`,
    `answer_schema`, `input_sha256`, and `authority_effect` (`"None"`), and
    recursively refuses floats and forbidden secret/synonym/authority keys.
    """

    model_config = ConfigDict(extra="forbid", frozen=True, strict=True)

    task_id: StrictStr
    attempt_id: StrictStr | None = None
    objective: StrictStr
    public_input: dict[str, Any]
    answer_schema: dict[str, Any]
    input_sha256: StrictStr | None = None
    authority_effect: Literal["None"] = AUTHORITY_EFFECT_NONE

    @field_validator("task_id", "attempt_id")
    @classmethod
    def _validate_short_id(cls, value: str | None, info: Any) -> str | None:
        if value is None:
            return None
        if not value.strip() or len(value) > 200:
            raise RefusalError(
                "INVALID_TASK_OR_ATTEMPT_ID",
                f"{info.field_name} must be 1..200 non-whitespace characters",
                field_path=info.field_name,
            )
        return value

    @field_validator("objective")
    @classmethod
    def _validate_objective(cls, value: str) -> str:
        if not value.strip():
            raise RefusalError(
                "INVALID_OBJECTIVE",
                "objective must be non-empty",
                field_path="objective",
            )
        return value

    @field_validator("input_sha256")
    @classmethod
    def _validate_digest(cls, value: str | None) -> str | None:
        if value is None:
            return None
        if not _SHA256_HEX_RE.match(value):
            raise RefusalError(
                "INVALID_INPUT_SHA256",
                "input_sha256 must be 64 lowercase hexadecimal characters",
                field_path="input_sha256",
            )
        return value

    @model_validator(mode="after")
    def _validate_nested_surfaces(self) -> StimulusProjectionV1:
        canonical = CanonicalJsonProfileV1(profile=CANONICAL_MARKER_V1)
        for field_name, mapping in (
            ("public_input", self.public_input),
            ("answer_schema", self.answer_schema),
        ):
            _scan_nested_forbidden_keys(mapping, path=field_name)
            canonical.validate_value(mapping, path=field_name)
        return self

    def canonical_payload(self) -> dict[str, Any]:
        payload: dict[str, Any] = {
            "task_id": self.task_id,
            "objective": self.objective,
            "public_input": self.public_input,
            "answer_schema": self.answer_schema,
            "authority_effect": self.authority_effect,
        }
        if self.attempt_id is not None:
            payload["attempt_id"] = self.attempt_id
        return payload

    def compute_input_sha256(
        self,
        *,
        profile: Literal["omega-canonical-v1", "rfc8785-jcs"] = CANONICAL_MARKER_V1,
    ) -> str:
        return CanonicalJsonProfileV1.from_name(profile).sha256(self.canonical_payload())

    @classmethod
    def project(
        cls,
        payload: Mapping[str, Any],
        *,
        allowed_public_input_keys: frozenset[str] | None = None,
        profile: Literal["omega-canonical-v1", "rfc8785-jcs"] = CANONICAL_MARKER_V1,
        compute_digest: bool = True,
        verify_digest: bool = False,
    ) -> StimulusProjectionV1:
        """Project a raw stimulus dict through the strict allowlist, raising `RefusalError`."""
        if not isinstance(payload, Mapping):
            raise RefusalError(
                "INVALID_STIMULUS_PAYLOAD",
                f"stimulus payload must be a mapping, got {type(payload).__name__}",
            )
        for key in payload.keys():
            if type(key) is not str:
                raise RefusalError(
                    "INVALID_STIMULUS_KEY",
                    f"top-level key must be exact str, got {type(key).__name__}",
                )
            if key not in ALLOWED_STIMULUS_KEYS:
                raise RefusalError(
                    "STIMULUS_KEY_NOT_ALLOWLISTED",
                    f"top-level key {key!r} is not in ALLOWED_STIMULUS_KEYS",
                    field_path=key,
                )

        missing = sorted(REQUIRED_STIMULUS_KEYS - set(payload.keys()))
        if missing:
            raise RefusalError(
                "MISSING_REQUIRED_STIMULUS_KEYS",
                f"missing required keys: {missing}",
            )

        if payload.get("authority_effect", AUTHORITY_EFFECT_NONE) != AUTHORITY_EFFECT_NONE:
            raise RefusalError(
                "AUTHORITY_EFFECT_NON_NONE",
                f"authority_effect must be {AUTHORITY_EFFECT_NONE!r}",
                field_path="authority_effect",
            )

        public_input = payload["public_input"]
        answer_schema = payload["answer_schema"]
        if type(public_input) is not dict:
            raise RefusalError(
                "INVALID_PUBLIC_INPUT",
                f"public_input must be dict, got {type(public_input).__name__}",
                field_path="public_input",
            )
        if type(answer_schema) is not dict:
            raise RefusalError(
                "INVALID_ANSWER_SCHEMA",
                f"answer_schema must be dict, got {type(answer_schema).__name__}",
                field_path="answer_schema",
            )

        if allowed_public_input_keys is not None:
            for key in public_input.keys():
                if type(key) is not str or key not in allowed_public_input_keys:
                    raise RefusalError(
                        "PUBLIC_INPUT_KEY_NOT_ALLOWLISTED",
                        f"public_input key {key!r} is not in allowed_public_input_keys",
                        field_path=f"public_input.{key}",
                    )

        _scan_nested_forbidden_keys(public_input, path="public_input")
        _scan_nested_forbidden_keys(answer_schema, path="answer_schema")

        canon = CanonicalJsonProfileV1.from_name(profile)
        canon.validate_value(public_input, path="public_input")
        canon.validate_value(answer_schema, path="answer_schema")

        try:
            projected = cls(
                task_id=payload["task_id"],
                attempt_id=payload.get("attempt_id"),
                objective=payload["objective"],
                public_input=public_input,
                answer_schema=answer_schema,
                input_sha256=payload.get("input_sha256"),
                authority_effect=AUTHORITY_EFFECT_NONE,
            )
        except RefusalError:
            raise
        except Exception as exc:
            raise RefusalError("STIMULUS_VALIDATION_FAILED", str(exc)) from exc

        expected_digest = projected.compute_input_sha256(profile=profile)
        if projected.input_sha256 is not None:
            if verify_digest and projected.input_sha256 != expected_digest:
                raise RefusalError(
                    "INPUT_SHA256_MISMATCH",
                    f"expected {expected_digest}, got {projected.input_sha256}",
                    field_path="input_sha256",
                )
            return projected

        if compute_digest:
            return cls(
                task_id=projected.task_id,
                attempt_id=projected.attempt_id,
                objective=projected.objective,
                public_input=projected.public_input,
                answer_schema=projected.answer_schema,
                input_sha256=expected_digest,
                authority_effect=AUTHORITY_EFFECT_NONE,
            )
        return projected
