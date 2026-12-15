#!/usr/bin/env python3
"""Off-context multi-model derivation & adversarial audit swarm for Chalmers monograph.

Enforces Certificate != Authority:
  1. Untrusted proposals/critiques fetched from Sakana Fugu (fugu-ultra / fugu-max)
     and OpenAI (/v1/responses with strict JSON Schema).
  2. Strict LF ('\\n') byte custody: hashes match raw bytes on disk across OSes.
  3. Zero-secret scrubbing: blocks sk-*, fish_*, fugu-*, Bearer tokens, and raw .env values.
  4. Deterministic 2-strike Lean 4 compiler + #print axioms gate (0 Classical.choice, 0 sorryAx)
     plus optional zero-float Python AST check.
"""

from __future__ import annotations

import argparse
import ast
import atexit
from concurrent.futures import Future, ThreadPoolExecutor, as_completed
from dataclasses import dataclass
from datetime import datetime, timezone
from enum import Enum
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
from typing import Mapping, Sequence
import urllib.error
import urllib.request

try:
    import jsonschema  # type: ignore[import-untyped]
except ImportError:
    jsonschema = None

# ---------------------------------------------------------------------------
# Strict JSON Type Aliases (No typing.Any)
# ---------------------------------------------------------------------------

JsonScalar = str | int | float | bool | None
JsonValue = JsonScalar | Sequence["JsonValue"] | Mapping[str, "JsonValue"]
JsonObject = dict[str, JsonValue]

ALLOWED_LEAN_AXIOMS: frozenset[str] = frozenset({"propext", "Quot.sound"})
FORBIDDEN_LEAN_PATTERNS: tuple[tuple[str, re.Pattern[str]], ...] = (
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("sorryAx", re.compile(r"\bsorryAx\b")),
    ("Classical.choice", re.compile(r"\bClassical\.choice\b")),
    ("axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("partial", re.compile(r"\bpartial\b")),
    ("#eval", re.compile(r"(?m)^\s*#eval\b")),
    ("@[extern", re.compile(r"@\[[^\]]*\bextern\b")),
    ("@[implemented_by", re.compile(r"@\[[^\]]*\bimplemented_by\b")),
    ("opaque", re.compile(r"(?m)^\s*(?:(?:private|protected|noncomputable)\s+)*opaque\b")),
)
SECRET_PREFIX_PATTERNS: tuple[re.Pattern[str], ...] = (
    re.compile(r"\bsk-[A-Za-z0-9_-]{12,}\b"),
    re.compile(r"\bfish_[0-9a-fA-F]{16,}\b"),
    re.compile(r"\bfugu[-_][A-Za-z0-9_-]{12,}\b", re.IGNORECASE),
    re.compile(r"Bearer\s+[A-Za-z0-9._\-]{12,}"),
)
SECRET_ENV_MARKERS: tuple[str, ...] = ("KEY", "TOKEN", "SECRET", "PASSWORD")
AXIOM_LINE_RE = re.compile(
    r"^'([^']+)'\s+depends on axioms:\s+\[([^\]]*)\]\s*$"
)
AXIOM_NONE_RE = re.compile(r"^'([^']+)'\s+does not depend on any axioms\s*$")


# ---------------------------------------------------------------------------
# Domain Value Objects & Result Types
# ---------------------------------------------------------------------------


class ProviderKind(str, Enum):
    OPENAI = "openai"
    FUGU = "fugu"


class WireProtocol(str, Enum):
    RESPONSES = "responses"
    CHAT_COMPLETIONS = "chat_completions"


class PacketRole(str, Enum):
    PROPOSER = "proposer"
    OPPONENT = "opponent"
    HYGIENE = "hygiene"


@dataclass(frozen=True)
class ProviderEndpoint:
    provider: ProviderKind
    wire: WireProtocol
    base_url: str
    api_key: str


@dataclass(frozen=True)
class PacketSpec:
    packet_id: str
    milestone: str
    role: PacketRole
    provider: ProviderKind
    wire: WireProtocol
    model: str
    reasoning_effort: str | None
    instructions: str
    prompt: str
    require_lean_check: bool
    allowed_imports: tuple[str, ...]
    require_zero_float_python: bool
    max_repairs: int = 2
    timeout_sec: int = 600
    use_background: bool = False
    poll_interval_sec: int = 10


@dataclass(frozen=True)
class TokenTelemetry:
    input_tokens: int
    output_tokens: int
    reasoning_tokens: int
    orchestration_input_tokens: int
    orchestration_output_tokens: int
    total_tokens: int

    def to_json(self) -> JsonObject:
        return {
            "input_tokens": self.input_tokens,
            "output_tokens": self.output_tokens,
            "reasoning_tokens": self.reasoning_tokens,
            "orchestration_input_tokens": self.orchestration_input_tokens,
            "orchestration_output_tokens": self.orchestration_output_tokens,
            "total_tokens": self.total_tokens,
        }


@dataclass(frozen=True)
class WireCallSuccess:
    response_id: str
    raw_response_json: str
    extracted_output_text: str
    telemetry: TokenTelemetry


@dataclass(frozen=True)
class WireCallFailure:
    error_kind: str
    detail: str


WireCallResult = WireCallSuccess | WireCallFailure


@dataclass(frozen=True)
class VerificationVerdict:
    passed: bool
    checked_theorems: tuple[str, ...]
    axiom_census: dict[str, tuple[str, ...]]
    zero_float_ast_ok: bool
    diagnostics: str

    def to_json(self) -> JsonObject:
        return {
            "passed": self.passed,
            "checked_theorems": list(self.checked_theorems),
            "axiom_census": {
                k: list(v) for k, v in sorted(self.axiom_census.items())
            },
            "zero_float_ast_ok": self.zero_float_ast_ok,
            "diagnostics": self.diagnostics,
        }


@dataclass(frozen=True)
class AttemptRecord:
    attempt_index: int
    response_id: str
    prompt_relpath: str
    prompt_sha256: str
    raw_output_relpath: str
    raw_output_sha256: str
    response_relpath: str
    response_sha256: str
    telemetry: TokenTelemetry
    verification: VerificationVerdict

    def to_json(self) -> JsonObject:
        return {
            "attempt_index": self.attempt_index,
            "response_id": self.response_id,
            "prompt_relpath": self.prompt_relpath,
            "prompt_sha256": self.prompt_sha256,
            "raw_output_relpath": self.raw_output_relpath,
            "raw_output_sha256": self.raw_output_sha256,
            "response_relpath": self.response_relpath,
            "response_sha256": self.response_sha256,
            "telemetry": self.telemetry.to_json(),
            "verification": self.verification.to_json(),
        }


@dataclass(frozen=True)
class PacketReceipt:
    packet_id: str
    milestone: str
    role: str
    provider: str
    model: str
    status: str
    final_attempt_index: int
    response_id: str
    prompt_sha256: str
    raw_output_sha256: str
    attempts: tuple[AttemptRecord, ...]

    def to_json(self) -> JsonObject:
        return {
            "packet_id": self.packet_id,
            "milestone": self.milestone,
            "role": self.role,
            "provider": self.provider,
            "model": self.model,
            "status": self.status,
            "final_attempt_index": self.final_attempt_index,
            "response_id": self.response_id,
            "prompt_sha256": self.prompt_sha256,
            "raw_output_sha256": self.raw_output_sha256,
            "attempts": [a.to_json() for a in self.attempts],
        }


# ---------------------------------------------------------------------------
# Structured Output Schema (Shared Across OpenAI & Fugu)
# ---------------------------------------------------------------------------

DERIVATION_PROPOSAL_SCHEMA: JsonObject = {
    "type": "object",
    "additionalProperties": False,
    "required": [
        "packet_id",
        "claim_ids",
        "lean_module_source",
        "theorem_names",
        "python_exact_witness",
        "falsifier_gate",
        "adversarial_notes",
    ],
    "properties": {
        "packet_id": {"type": "string"},
        "claim_ids": {"type": "array", "items": {"type": "string"}},
        "lean_module_source": {"type": "string"},
        "theorem_names": {"type": "array", "items": {"type": "string"}},
        "python_exact_witness": {"type": "string"},
        "falsifier_gate": {"type": "string"},
        "adversarial_notes": {"type": "array", "items": {"type": "string"}},
    },
}


# ---------------------------------------------------------------------------
# LF Byte Custody & Secret Guard
# ---------------------------------------------------------------------------


def normalize_lf(text: str) -> str:
    """Normalize CRLF and CR line endings to pure LF ('\\n')."""
    return text.replace("\r\n", "\n").replace("\r", "\n")


def sha256_lf_str(text: str) -> str:
    """Compute SHA-256 over LF-normalized UTF-8 bytes."""
    return hashlib.sha256(normalize_lf(text).encode("utf-8")).hexdigest()


class SecretGuard:
    """Scrubs and blocks API keys and secret prefixes prior to disk writes."""

    def __init__(self, raw_secrets: Sequence[str]) -> None:
        cleaned = sorted(
            {s.strip() for s in raw_secrets if len(s.strip()) >= 8},
            key=len,
            reverse=True,
        )
        self._literals: tuple[str, ...] = tuple(cleaned)

    def scrub(self, text: str) -> str:
        out = text
        for secret in self._literals:
            out = out.replace(secret, "[REDACTED_ENV_SECRET]")
        for pattern in SECRET_PREFIX_PATTERNS:
            out = pattern.sub("[REDACTED_TOKEN_PREFIX]", out)
        return out

    def assert_clean(self, text: str, context_label: str) -> None:
        for secret in self._literals:
            if secret in text:
                raise RuntimeError(
                    f"SecretGuard blocked literal secret in {context_label}"
                )
        for pattern in SECRET_PREFIX_PATTERNS:
            if pattern.search(text) is not None:
                raise RuntimeError(
                    f"SecretGuard blocked token prefix pattern in {context_label}"
                )


def write_lf_artifact(
    path: Path, content: str, guard: SecretGuard, label: str
) -> str:
    """Scrub, assert zero secrets, write exact LF UTF-8 bytes, return SHA-256."""
    scrubbed = normalize_lf(guard.scrub(content))
    guard.assert_clean(scrubbed, label)
    raw_bytes = scrubbed.encode("utf-8")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw_bytes)
    return hashlib.sha256(raw_bytes).hexdigest()


def load_dotenv_silent(dotenv_path: Path) -> dict[str, str]:
    """Parse .env without echoing values or mutating existing process vars."""
    parsed: dict[str, str] = {}
    if not dotenv_path.is_file():
        return parsed
    raw = normalize_lf(dotenv_path.read_text(encoding="utf-8"))
    for line in raw.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("#") or "=" not in stripped:
            continue
        key, val = stripped.split("=", 1)
        k = key.removeprefix("export ").strip()
        v = val.strip().strip("'").strip('"')
        if k:
            parsed[k] = v
    return parsed


def locate_dotenv_paths(repo_root: Path) -> tuple[Path, ...]:
    """Return candidate .env paths, falling back to git common-dir parent for worktrees."""
    candidates: list[Path] = []
    local_env = repo_root / ".env"
    if local_env.is_file():
        candidates.append(local_env)

    try:
        proc = subprocess.run(
            ["git", "-C", str(repo_root), "rev-parse", "--git-common-dir"],
            capture_output=True,
            text=True,
            timeout=10,
            check=False,
        )
    except (FileNotFoundError, OSError, subprocess.TimeoutExpired):
        proc = None

    if proc is not None and proc.returncode == 0:
        common_raw = proc.stdout.strip()
        if common_raw:
            common_dir = Path(common_raw)
            if not common_dir.is_absolute():
                common_dir = (repo_root / common_dir).resolve()
            else:
                common_dir = common_dir.resolve()
            primary_env = common_dir.parent / ".env"
            if primary_env.is_file() and primary_env not in candidates:
                candidates.append(primary_env)

    return tuple(candidates)


def resolve_env_endpoints(
    repo_root: Path,
) -> tuple[dict[ProviderKind, ProviderEndpoint], SecretGuard]:
    dotenv_vars: dict[str, str] = {}
    # Load primary/common .env first, then let worktree-local .env override it.
    for dotenv_path in reversed(locate_dotenv_paths(repo_root)):
        dotenv_vars.update(load_dotenv_silent(dotenv_path))
    merged: dict[str, str] = {**dotenv_vars, **dict(os.environ)}

    secret_candidates: list[str] = []
    for k, v in merged.items():
        upper = k.upper()
        if any(tok in upper for tok in SECRET_ENV_MARKERS):
            secret_candidates.append(v)

    guard = SecretGuard(secret_candidates)
    endpoints: dict[ProviderKind, ProviderEndpoint] = {}

    openai_key = merged.get("OPENAI_API_KEY", "").strip()
    openai_base = (
        merged.get("OPENAI_BASE_URL", "https://api.openai.com/v1")
        .strip()
        .rstrip("/")
    )
    if openai_key:
        endpoints[ProviderKind.OPENAI] = ProviderEndpoint(
            provider=ProviderKind.OPENAI,
            wire=WireProtocol.RESPONSES,
            base_url=openai_base,
            api_key=openai_key,
        )

    fugu_key = (
        merged.get("SAKANA_API_KEY", "").strip()
        or merged.get("FUGU_API_KEY", "").strip()
    )
    fugu_base = (
        merged.get("SAKANA_BASE_URL", "").strip()
        or merged.get("FUGU_BASE_URL", "").strip()
        or "https://api.sakana.ai/v1"
    ).rstrip("/")
    if fugu_key:
        endpoints[ProviderKind.FUGU] = ProviderEndpoint(
            provider=ProviderKind.FUGU,
            wire=WireProtocol.RESPONSES,
            base_url=fugu_base,
            api_key=fugu_key,
        )

    return endpoints, guard


# ---------------------------------------------------------------------------
# JSON Validation & Wire Dispatch (OpenAI /v1/responses + Sakana Fugu)
# ---------------------------------------------------------------------------


def as_dict(val: object) -> dict[str, JsonValue] | None:
    if isinstance(val, dict):
        return val
    return None


def as_int(val: object, default: int = 0) -> int:
    if isinstance(val, bool):
        return default
    if isinstance(val, int):
        return val
    return default


def build_wire_payload(
    spec: PacketSpec, active_prompt: str, wire: WireProtocol
) -> JsonObject:
    if wire == WireProtocol.RESPONSES:
        payload: JsonObject = {
            "model": spec.model,
            "instructions": spec.instructions,
            "input": active_prompt,
            "store": True if spec.use_background else False,
            "text": {
                "format": {
                    "type": "json_schema",
                    "name": "chalmers_derivation_proposal",
                    "strict": True,
                    "schema": DERIVATION_PROPOSAL_SCHEMA,
                }
            },
        }
        if spec.use_background:
            payload["background"] = True
        if spec.reasoning_effort is not None:
            payload["reasoning"] = {"effort": spec.reasoning_effort}
        return payload

    # Fallback OpenAI-compatible /chat/completions wire shape
    chat_payload: JsonObject = {
        "model": spec.model,
        "messages": [
            {"role": "system", "content": spec.instructions},
            {"role": "user", "content": active_prompt},
        ],
        "response_format": {
            "type": "json_schema",
            "json_schema": {
                "name": "chalmers_derivation_proposal",
                "strict": True,
                "schema": DERIVATION_PROPOSAL_SCHEMA,
            },
        },
    }
    if spec.reasoning_effort is not None:
        chat_payload["reasoning_effort"] = spec.reasoning_effort
    return chat_payload


def extract_telemetry(resp_obj: Mapping[str, JsonValue]) -> TokenTelemetry:
    usage = as_dict(resp_obj.get("usage")) or {}
    in_tok = as_int(usage.get("input_tokens")) or as_int(
        usage.get("prompt_tokens")
    )
    out_tok = as_int(usage.get("output_tokens")) or as_int(
        usage.get("completion_tokens")
    )
    in_details = (
        as_dict(usage.get("input_tokens_details"))
        or as_dict(usage.get("prompt_tokens_details"))
        or {}
    )
    out_details = (
        as_dict(usage.get("output_tokens_details"))
        or as_dict(usage.get("completion_tokens_details"))
        or {}
    )
    reas_tok = as_int(out_details.get("reasoning_tokens"))
    # Sakana Fugu emits orchestration_*_tokens inside *_tokens_details (and some gateways at top level).
    orch_in = as_int(usage.get("orchestration_input_tokens")) or as_int(
        in_details.get("orchestration_input_tokens")
    )
    orch_out = as_int(usage.get("orchestration_output_tokens")) or as_int(
        out_details.get("orchestration_output_tokens")
    )
    total = as_int(usage.get("total_tokens")) or (
        in_tok + out_tok + orch_in + orch_out
    )
    return TokenTelemetry(
        input_tokens=in_tok,
        output_tokens=out_tok,
        reasoning_tokens=reas_tok,
        orchestration_input_tokens=orch_in,
        orchestration_output_tokens=orch_out,
        total_tokens=total,
    )


def extract_output_text(
    resp_obj: Mapping[str, JsonValue], wire: WireProtocol
) -> str:
    if wire == WireProtocol.RESPONSES:
        top_text = resp_obj.get("output_text")
        if isinstance(top_text, str) and top_text.strip():
            return top_text
        output_items = resp_obj.get("output")
        if isinstance(output_items, list):
            chunks: list[str] = []
            for item in output_items:
                item_dict = as_dict(item)
                if item_dict is None or item_dict.get("type") != "message":
                    continue
                content_list = item_dict.get("content")
                if not isinstance(content_list, list):
                    continue
                for part in content_list:
                    part_dict = as_dict(part)
                    if part_dict is None:
                        continue
                    ptype = part_dict.get("type")
                    if ptype == "refusal":
                        refusal_msg = part_dict.get("refusal", "Model refusal")
                        raise ValueError(f"Model refusal: {refusal_msg}")
                    if ptype in ("output_text", "text"):
                        txt = part_dict.get("text")
                        if isinstance(txt, str):
                            chunks.append(txt)
            if chunks:
                return "\n".join(chunks)

    choices = resp_obj.get("choices")
    if isinstance(choices, list) and choices:
        first = as_dict(choices[0]) or {}
        msg = as_dict(first.get("message")) or {}
        content = msg.get("content")
        if isinstance(content, str) and content.strip():
            return content

    raise ValueError("Unable to locate text output in provider JSON response")


def _http_json_request(
    url: str,
    api_key: str,
    method: str,
    body_bytes: bytes | None,
    timeout_sec: float,
    guard: SecretGuard,
) -> dict[str, JsonValue] | WireCallFailure:
    headers = {
        "Authorization": f"Bearer {api_key}",
        "Accept": "application/json",
    }
    if body_bytes is not None:
        headers["Content-Type"] = "application/json"
    req = urllib.request.Request(
        url=url,
        data=body_bytes,
        method=method,
        headers=headers,
    )
    try:
        with urllib.request.urlopen(req, timeout=max(1.0, timeout_sec)) as resp:
            raw_bytes = resp.read()
    except urllib.error.HTTPError as exc:
        err_body = exc.read().decode("utf-8", errors="replace")
        return WireCallFailure(
            error_kind=f"HTTP_{exc.code}",
            detail=guard.scrub(err_body)[:1200],
        )
    except urllib.error.URLError as exc:
        return WireCallFailure(
            error_kind="URL_ERROR",
            detail=guard.scrub(str(exc.reason))[:800],
        )
    except TimeoutError as exc:
        return WireCallFailure(
            error_kind="TIMEOUT",
            detail=guard.scrub(
                str(exc) or f"Request timed out after {int(timeout_sec)}s"
            )[:800],
        )
    except OSError as exc:
        return WireCallFailure(
            error_kind="IO_ERROR",
            detail=guard.scrub(str(exc))[:800],
        )

    raw_text = normalize_lf(guard.scrub(raw_bytes.decode("utf-8")))
    try:
        parsed = json.loads(raw_text)
    except json.JSONDecodeError as exc:
        return WireCallFailure(
            error_kind="INVALID_RESPONSE_JSON", detail=str(exc)
        )

    resp_dict = as_dict(parsed)
    if resp_dict is None:
        return WireCallFailure(
            error_kind="NON_OBJECT_RESPONSE",
            detail="Top-level provider response is not a JSON object",
        )
    return resp_dict


def dispatch_http_call(
    endpoint: ProviderEndpoint,
    wire: WireProtocol,
    payload: JsonObject,
    timeout_sec: int,
    guard: SecretGuard,
    use_background: bool = False,
    poll_interval_sec: int = 10,
) -> WireCallResult:
    if use_background and wire != WireProtocol.RESPONSES:
        return WireCallFailure(
            error_kind="INVALID_WIRE_OPTION",
            detail="use_background=True requires wire='responses'",
        )

    route = (
        "/responses" if wire == WireProtocol.RESPONSES else "/chat/completions"
    )
    url = f"{endpoint.base_url}{route}"
    body_bytes = normalize_lf(
        json.dumps(payload, ensure_ascii=False, indent=2)
    ).encode("utf-8")

    started = time.monotonic()
    first = _http_json_request(
        url=url,
        api_key=endpoint.api_key,
        method="POST",
        body_bytes=body_bytes,
        timeout_sec=float(timeout_sec),
        guard=guard,
    )
    if isinstance(first, WireCallFailure):
        return first
    resp_dict = first

    resp_id = resp_dict.get("id")
    if not isinstance(resp_id, str) or not resp_id.strip():
        return WireCallFailure(
            error_kind="MISSING_RESPONSE_ID",
            detail="Provider response lacked string 'id'",
        )

    if use_background:
        poll_url = f"{endpoint.base_url}/responses/{resp_id}"
        while resp_dict.get("status") in ("queued", "in_progress"):
            elapsed = time.monotonic() - started
            remaining = float(timeout_sec) - elapsed
            if remaining <= 0.0:
                return WireCallFailure(
                    error_kind="BACKGROUND_TIMEOUT",
                    detail=(
                        f"Background response {resp_id} remained "
                        f"'{resp_dict.get('status')}' after {timeout_sec}s"
                    ),
                )
            time.sleep(min(float(max(1, poll_interval_sec)), remaining))
            polled = _http_json_request(
                url=poll_url,
                api_key=endpoint.api_key,
                method="GET",
                body_bytes=None,
                timeout_sec=min(60.0, max(5.0, float(timeout_sec) - (time.monotonic() - started))),
                guard=guard,
            )
            if isinstance(polled, WireCallFailure):
                return polled
            resp_dict = polled

        final_bg_status = resp_dict.get("status")
        if final_bg_status != "completed":
            return WireCallFailure(
                error_kind=f"BACKGROUND_STATUS_{final_bg_status}",
                detail=guard.scrub(json.dumps(resp_dict.get("error", final_bg_status)))[:1000],
            )
    elif wire == WireProtocol.RESPONSES:
        sync_status = resp_dict.get("status")
        if isinstance(sync_status, str) and sync_status != "completed":
            return WireCallFailure(
                error_kind=f"RESPONSE_STATUS_{sync_status}",
                detail=guard.scrub(json.dumps(resp_dict.get("error", sync_status)))[:1000],
            )

    try:
        out_text = normalize_lf(extract_output_text(resp_dict, wire))
    except ValueError as exc:
        return WireCallFailure(
            error_kind="OUTPUT_EXTRACTION_ERROR", detail=str(exc)
        )

    canonical_resp = normalize_lf(
        json.dumps(resp_dict, ensure_ascii=False, indent=2, sort_keys=True)
    )
    return WireCallSuccess(
        response_id=resp_id,
        raw_response_json=canonical_resp,
        extracted_output_text=out_text,
        telemetry=extract_telemetry(resp_dict),
    )


# ---------------------------------------------------------------------------
# Deterministic Gate: JSON Schema + Zero-Float AST + Lean 4 Axiom Census
# ---------------------------------------------------------------------------


def validate_proposal_schema(raw_output_text: str) -> tuple[JsonObject | None, str]:
    try:
        parsed = json.loads(raw_output_text)
    except json.JSONDecodeError as exc:
        return None, f"Output text is not valid JSON: {exc}"

    obj = as_dict(parsed)
    if obj is None:
        return None, "Output JSON root must be an object."

    if jsonschema is not None:
        try:
            jsonschema.validate(instance=obj, schema=DERIVATION_PROPOSAL_SCHEMA)
        except Exception as exc:  # jsonschema.ValidationError
            return None, f"JSON Schema validation failed: {exc}"
    else:
        req_keys = {
            "packet_id",
            "claim_ids",
            "lean_module_source",
            "theorem_names",
            "python_exact_witness",
            "falsifier_gate",
            "adversarial_notes",
        }
        if set(obj.keys()) != req_keys:
            return (
                None,
                f"Exact required keys mismatch: got {sorted(obj.keys())}",
            )

    return obj, ""


def _is_int_literal_expr(expr: ast.AST) -> bool:
    if isinstance(expr, ast.Constant):
        return type(expr.value) is int
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, (ast.UAdd, ast.USub)):
        return _is_int_literal_expr(expr.operand)
    return False


def _is_negative_int_literal_expr(expr: ast.AST) -> bool:
    if isinstance(expr, ast.Constant):
        return type(expr.value) is int and expr.value < 0
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.USub):
        return isinstance(expr.operand, ast.Constant) and type(expr.operand.value) is int and expr.operand.value > 0
    return False


def check_zero_float_python_ast(py_source: str) -> tuple[bool, str]:
    if not py_source.strip():
        return True, ""
    try:
        tree = ast.parse(py_source)
    except SyntaxError as exc:
        return False, f"python_exact_witness SyntaxError: {exc}"

    forbidden_names = {"float", "complex", "eval", "exec", "getattr", "__import__"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            return (
                False,
                f"Forbidden float/complex literal {node.value!r} at line {node.lineno}",
            )
        if isinstance(node, ast.Name) and node.id in forbidden_names:
            return (
                False,
                f"Forbidden identifier '{node.id}' at line {node.lineno}",
            )
        if isinstance(node, ast.Attribute) and node.attr in forbidden_names:
            return (
                False,
                f"Forbidden attribute '.{node.attr}' at line {node.lineno}",
            )
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            if _is_negative_int_literal_expr(node.right):
                return (
                    False,
                    f"Forbidden negative-exponent power at line {node.lineno}",
                )
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            if _is_int_literal_expr(node.left) or _is_int_literal_expr(node.right):
                return (
                    False,
                    f"Forbidden true-division with int literal at line {node.lineno}",
                )
    return True, ""


DEFAULT_WAVE1_BUNDLE_RELPATH: str = (
    "experiments/ana_000_to_chalmers/evidence/wave1_swarm_runs_bundle.tar.gz"
)
DEFAULT_M3_BUNDLE_RELPATH: str = (
    "experiments/ana_000_to_chalmers/evidence/m3_swarm_runs_bundle.tar.gz"
)
DEFAULT_M4_BUNDLE_RELPATH: str = (
    "experiments/ana_000_to_chalmers/evidence/m4_swarm_runs_bundle.tar.gz"
)
DEFAULT_SWARM_BUNDLE_RELPATHS = (
    DEFAULT_WAVE1_BUNDLE_RELPATH,
    DEFAULT_M3_BUNDLE_RELPATH,
    DEFAULT_M4_BUNDLE_RELPATH,
)
_CORE_OLEAN_CACHE: dict[tuple[str, str], str] = {}


def _cleanup_core_olean_cache() -> None:
    for d in list(_CORE_OLEAN_CACHE.values()):
        shutil.rmtree(d, ignore_errors=True)
    _CORE_OLEAN_CACHE.clear()


atexit.register(_cleanup_core_olean_cache)


def sanitized_lean_env(lean_path_env: str | None) -> dict[str, str]:
    """Build subprocess env for untrusted Lean code without API secret variables."""
    env = {
        k: v
        for k, v in os.environ.items()
        if not any(tok in k.upper() for tok in SECRET_ENV_MARKERS)
    }
    if lean_path_env:
        env["LEAN_PATH"] = lean_path_env
    return env


def ensure_chalmers_core_lean_path(
    lean_bin: str,
    repo_root: Path | None = None,
) -> tuple[str | None, str]:
    """Precompile experiments/ana_000_to_chalmers/lean4/ChalmersCore.lean into an ephemeral .olean dir."""
    root = (
        repo_root.resolve()
        if repo_root is not None
        else Path(__file__).resolve().parents[4]
    )
    core_src = root / "experiments" / "chalmers" / "lean4" / "ChalmersCore.lean"
    if not core_src.is_file():
        return None, f"Missing ChalmersCore.lean at {core_src}"
    core_sha = hashlib.sha256(core_src.read_bytes()).hexdigest()
    cache_key = (lean_bin, core_sha)
    cached_dir = _CORE_OLEAN_CACHE.get(cache_key)
    if cached_dir is not None and (Path(cached_dir) / "ChalmersCore.olean").is_file():
        return cached_dir, ""

    tmp_dir = tempfile.mkdtemp(prefix="chalmers_core_olean_")
    olean_out = Path(tmp_dir) / "ChalmersCore.olean"
    try:
        proc = subprocess.run(
            [lean_bin, "-o", str(olean_out), str(core_src)],
            capture_output=True,
            text=True,
            timeout=120,
            env=sanitized_lean_env(None),
            check=False,
        )
    except FileNotFoundError:
        shutil.rmtree(tmp_dir, ignore_errors=True)
        return None, f"Lean compiler binary '{lean_bin}' not found on PATH."
    except subprocess.TimeoutExpired:
        shutil.rmtree(tmp_dir, ignore_errors=True)
        return None, "Precompiling ChalmersCore.lean timed out after 120s."

    if proc.returncode != 0 or not olean_out.is_file():
        diag = normalize_lf((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
        shutil.rmtree(tmp_dir, ignore_errors=True)
        return None, f"Failed to precompile ChalmersCore.lean:\n{diag[:2400]}"

    _CORE_OLEAN_CACHE[cache_key] = tmp_dir
    return tmp_dir, ""


def load_tar_gz_bundle(bundle_path: Path | None) -> dict[str, bytes]:
    """Load deterministic tar.gz swarm run bundle members keyed by POSIX relpath."""
    if bundle_path is None or not bundle_path.is_file():
        return {}
    members: dict[str, bytes] = {}
    with tarfile.open(bundle_path, mode="r:gz") as tf:
        for info in tf.getmembers():
            if not info.isfile():
                continue
            extracted = tf.extractfile(info)
            if extracted is None:
                continue
            norm_name = info.name.lstrip("./")
            members[norm_name] = extracted.read()
    return members


def resolve_swarm_artifact_bytes(
    relpath: str,
    repo_root: Path,
    bundle_members: Mapping[str, bytes],
) -> tuple[bytes | None, str]:
    """Return (raw_bytes, source_kind) from disk first, falling back to tar.gz bundle."""
    disk_path = repo_root / relpath
    if disk_path.is_file():
        return disk_path.read_bytes(), "disk"
    norm_rel = relpath.replace("\\", "/").lstrip("./")
    if norm_rel in bundle_members:
        return bundle_members[norm_rel], "bundle"
    return None, "missing"


def _strip_lean_block_comments(text: str) -> str:
    out: list[str] = []
    depth = 0
    i = 0
    n = len(text)
    while i < n:
        if text[i : i + 2] == "/-":
            depth += 1
            out.append("  ")
            i += 2
        elif text[i : i + 2] == "-/" and depth > 0:
            depth -= 1
            out.append("  ")
            i += 2
        elif depth > 0:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def _extract_declared_lean_theorems(normalized: str) -> tuple[str, ...]:
    cleaned = _strip_lean_block_comments(normalized)
    blocks: list[tuple[str, list[str]]] = []
    found: list[str] = []
    for raw_line in cleaned.splitlines():
        s = raw_line.strip()
        if not s or s.startswith("--"):
            continue
        m_ns = re.match(r"^namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\b", s)
        if m_ns is not None:
            blocks.append(("ns", m_ns.group(1).split(".")))
            continue
        m_sec = re.match(r"^section(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\b", s)
        if m_sec is not None:
            parts = m_sec.group(1).split(".") if m_sec.group(1) else []
            blocks.append(("sec", parts))
            continue
        m_end = re.match(r"^end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\b", s)
        if m_end is not None:
            end_name = m_end.group(1)
            if end_name is None:
                if blocks:
                    blocks.pop()
            else:
                parts = end_name.split(".")
                for idx in range(len(blocks) - 1, -1, -1):
                    if blocks[idx][1] == parts:
                        del blocks[idx:]
                        break
            continue
        m_thm = re.match(
            r"^(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_'.]*)\b",
            s,
        )
        if m_thm is not None:
            ns_parts = [p for kind, parts in blocks if kind == "ns" for p in parts]
            raw_name = m_thm.group(1)
            fq = ".".join([*ns_parts, raw_name]) if ns_parts else raw_name
            if fq not in found:
                found.append(fq)
    return tuple(found)


def check_lean4_module(
    lean_source: str,
    theorem_names: Sequence[str],
    allowed_imports: Sequence[str],
    lean_bin: str,
    lean_path_env: str | None,
) -> tuple[bool, dict[str, tuple[str, ...]], str]:
    normalized = normalize_lf(lean_source)
    for label, pattern in FORBIDDEN_LEAN_PATTERNS:
        if pattern.search(normalized) is not None:
            return (
                False,
                {},
                f"Forbidden Lean token '{label}' detected in proposal.",
            )

    allowed_set = set(allowed_imports) | {"Init"}
    for line in _strip_lean_block_comments(normalized).splitlines():
        m_imp = re.match(r"^\s*import\s+(.+)$", line)
        if m_imp is not None:
            imported = m_imp.group(1).split("--", 1)[0].strip().split()
            for mod in imported:
                if mod not in allowed_set:
                    return (
                        False,
                        {},
                        f"Disallowed Lean import '{mod}'; allowed: {sorted(allowed_set)}",
                    )

    if not theorem_names:
        return False, {}, "Proposal declared zero theorem_names to verify."

    declared_theorems = _extract_declared_lean_theorems(normalized)
    all_theorems = tuple(dict.fromkeys([*theorem_names, *declared_theorems]))
    probe_lines = [f"#print axioms {thm}" for thm in all_theorems]
    probe_source = normalized + "\n\n" + "\n".join(probe_lines) + "\n"

    effective_lean_path = lean_path_env
    if "ChalmersCore" in allowed_set and not effective_lean_path:
        core_dir, core_err = ensure_chalmers_core_lean_path(lean_bin)
        if core_dir is None:
            return False, {}, core_err
        effective_lean_path = core_dir

    env = sanitized_lean_env(effective_lean_path)

    with tempfile.TemporaryDirectory(prefix="chalmers_lean_gate_") as tmp_dir:
        probe_file = Path(tmp_dir) / "ProposalProbe.lean"
        probe_file.write_bytes(probe_source.encode("utf-8"))
        try:
            proc = subprocess.run(
                [lean_bin, str(probe_file)],
                capture_output=True,
                text=True,
                timeout=120,
                env=env,
                check=False,
            )
        except FileNotFoundError:
            return (
                False,
                {},
                f"Lean compiler binary '{lean_bin}' not found on PATH.",
            )
        except subprocess.TimeoutExpired:
            return False, {}, "Lean 4 verification timed out after 120s."

    combined_out = normalize_lf((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
    if proc.returncode != 0:
        return False, {}, combined_out[:3800]

    census: dict[str, tuple[str, ...]] = {}
    joined_out = re.sub(r",\n\s+", ", ", combined_out)
    for line in joined_out.splitlines():
        s = line.strip()
        m_none = AXIOM_NONE_RE.match(s)
        if m_none is not None:
            census[m_none.group(1)] = ()
            continue
        m_ax = AXIOM_LINE_RE.match(s)
        if m_ax is not None:
            ax_list = tuple(
                a.strip() for a in m_ax.group(2).split(",") if a.strip()
            )
            census[m_ax.group(1)] = ax_list

    for thm in all_theorems:
        if thm not in census:
            return (
                False,
                census,
                f"Missing '#print axioms' output for theorem '{thm}'.",
            )
        illegal = [a for a in census[thm] if a not in ALLOWED_LEAN_AXIOMS]
        if illegal:
            return (
                False,
                census,
                f"Theorem '{thm}' uses disallowed axioms: {illegal}",
            )

    return True, census, "OK"


def evaluate_proposal(
    spec: PacketSpec,
    raw_output_text: str,
    lean_bin: str,
    lean_path_env: str | None,
) -> VerificationVerdict:
    proposal, schema_err = validate_proposal_schema(raw_output_text)
    if proposal is None:
        return VerificationVerdict(
            passed=False,
            checked_theorems=(),
            axiom_census={},
            zero_float_ast_ok=False,
            diagnostics=schema_err,
        )

    py_src = proposal.get("python_exact_witness")
    py_text = py_src if isinstance(py_src, str) else ""
    ast_ok = True
    if spec.require_zero_float_python:
        ast_ok, ast_err = check_zero_float_python_ast(py_text)
        if not ast_ok:
            return VerificationVerdict(
                passed=False,
                checked_theorems=(),
                axiom_census={},
                zero_float_ast_ok=False,
                diagnostics=ast_err,
            )

    if not spec.require_lean_check:
        return VerificationVerdict(
            passed=True,
            checked_theorems=(),
            axiom_census={},
            zero_float_ast_ok=ast_ok,
            diagnostics="SCHEMA_AND_AST_OK",
        )

    lean_src_val = proposal.get("lean_module_source")
    lean_src = lean_src_val if isinstance(lean_src_val, str) else ""
    raw_thms = proposal.get("theorem_names")
    thm_names: list[str] = []
    if isinstance(raw_thms, list):
        for item in raw_thms:
            if isinstance(item, str) and item.strip():
                thm_names.append(item.strip())

    lean_ok, census, diag = check_lean4_module(
        lean_source=lean_src,
        theorem_names=thm_names,
        allowed_imports=spec.allowed_imports,
        lean_bin=lean_bin,
        lean_path_env=lean_path_env,
    )
    return VerificationVerdict(
        passed=lean_ok,
        checked_theorems=tuple(thm_names),
        axiom_census=census,
        zero_float_ast_ok=ast_ok,
        diagnostics=diag,
    )


# ---------------------------------------------------------------------------
# 2-Strike Packet Runner & Receipt Verification
# ---------------------------------------------------------------------------


def build_repair_prompt(
    original_prompt: str,
    prior_raw_output: str,
    diagnostics: str,
    strike_num: int,
    max_repairs: int,
) -> str:
    trimmed_diag = normalize_lf(diagnostics)[:3500]
    trimmed_prev = normalize_lf(prior_raw_output)[:6000]
    return (
        f"{original_prompt}\n\n"
        f"--- DETERMINISTIC GATE FAILURE (STRIKE {strike_num} OF {max_repairs}) ---\n"
        "Your previous proposal failed local deterministic verification.\n"
        "Fix ONLY the exact compiler/schema/axiom error below while keeping "
        "0 Classical.choice, 0 sorryAx, and strict JSON Schema compliance.\n\n"
        f"Previous JSON Proposal:\n{trimmed_prev}\n\n"
        f"Exact Verifier Diagnostics:\n{trimmed_diag}\n"
    )


def execute_packet_with_repair_loop(
    spec: PacketSpec,
    endpoint: ProviderEndpoint,
    run_root: Path,
    repo_root: Path,
    guard: SecretGuard,
    lean_bin: str,
    lean_path_env: str | None,
) -> PacketReceipt:
    packet_dir = run_root / spec.packet_id
    attempts: list[AttemptRecord] = []
    active_prompt = spec.prompt
    final_status = "FAILED_VERIFICATION"

    for attempt_idx in range(spec.max_repairs + 1):
        attempt_dir = packet_dir / f"attempt_{attempt_idx:02d}"
        wire_payload = build_wire_payload(spec, active_prompt, spec.wire)
        rendered_prompt_str = json.dumps(
            wire_payload, ensure_ascii=False, indent=2, sort_keys=True
        )
        prompt_path = attempt_dir / "rendered_prompt.json"
        prompt_sha = write_lf_artifact(
            prompt_path,
            rendered_prompt_str + "\n",
            guard,
            f"{spec.packet_id}:prompt:{attempt_idx}",
        )

        wire_res = dispatch_http_call(
            endpoint=endpoint,
            wire=spec.wire,
            payload=wire_payload,
            timeout_sec=spec.timeout_sec,
            guard=guard,
            use_background=spec.use_background,
            poll_interval_sec=spec.poll_interval_sec,
        )

        if isinstance(wire_res, WireCallFailure):
            err_json = (
                json.dumps(
                    {
                        "error_kind": wire_res.error_kind,
                        "detail": wire_res.detail,
                    },
                    ensure_ascii=False,
                    indent=2,
                )
                + "\n"
            )
            raw_out_path = attempt_dir / "raw_output.txt"
            resp_path = attempt_dir / "response.json"
            raw_sha = write_lf_artifact(
                raw_out_path, err_json, guard, f"{spec.packet_id}:err_out"
            )
            resp_sha = write_lf_artifact(
                resp_path, err_json, guard, f"{spec.packet_id}:err_resp"
            )
            verdict = VerificationVerdict(
                passed=False,
                checked_theorems=(),
                axiom_census={},
                zero_float_ast_ok=False,
                diagnostics=f"{wire_res.error_kind}: {wire_res.detail}",
            )
            attempts.append(
                AttemptRecord(
                    attempt_index=attempt_idx,
                    response_id="ERROR_NO_RESPONSE_ID",
                    prompt_relpath=prompt_path.relative_to(repo_root).as_posix(),
                    prompt_sha256=prompt_sha,
                    raw_output_relpath=raw_out_path.relative_to(repo_root).as_posix(),
                    raw_output_sha256=raw_sha,
                    response_relpath=resp_path.relative_to(repo_root).as_posix(),
                    response_sha256=resp_sha,
                    telemetry=TokenTelemetry(0, 0, 0, 0, 0, 0),
                    verification=verdict,
                )
            )
            final_status = "WIRE_ERROR"
            break

        raw_out_path = attempt_dir / "raw_output.txt"
        resp_path = attempt_dir / "response.json"
        raw_sha = write_lf_artifact(
            raw_out_path,
            wire_res.extracted_output_text,
            guard,
            f"{spec.packet_id}:raw_output:{attempt_idx}",
        )
        resp_sha = write_lf_artifact(
            resp_path,
            wire_res.raw_response_json + "\n",
            guard,
            f"{spec.packet_id}:response:{attempt_idx}",
        )

        verdict = evaluate_proposal(
            spec=spec,
            raw_output_text=wire_res.extracted_output_text,
            lean_bin=lean_bin,
            lean_path_env=lean_path_env,
        )
        write_lf_artifact(
            attempt_dir / "verification.json",
            json.dumps(verdict.to_json(), ensure_ascii=False, indent=2) + "\n",
            guard,
            f"{spec.packet_id}:verification:{attempt_idx}",
        )

        attempts.append(
            AttemptRecord(
                attempt_index=attempt_idx,
                response_id=wire_res.response_id,
                prompt_relpath=prompt_path.relative_to(repo_root).as_posix(),
                prompt_sha256=prompt_sha,
                raw_output_relpath=raw_out_path.relative_to(repo_root).as_posix(),
                raw_output_sha256=raw_sha,
                response_relpath=resp_path.relative_to(repo_root).as_posix(),
                response_sha256=resp_sha,
                telemetry=wire_res.telemetry,
                verification=verdict,
            )
        )

        # Mirror terminal attempt to top-level <packet_dir>/ for flat-layout parity
        write_lf_artifact(
            packet_dir / "rendered_prompt.json",
            rendered_prompt_str + "\n",
            guard,
            f"{spec.packet_id}:top_prompt",
        )
        write_lf_artifact(
            packet_dir / "raw_output.txt",
            wire_res.extracted_output_text,
            guard,
            f"{spec.packet_id}:top_raw_output",
        )
        write_lf_artifact(
            packet_dir / "response.json",
            wire_res.raw_response_json + "\n",
            guard,
            f"{spec.packet_id}:top_response",
        )

        if verdict.passed:
            final_status = "VERIFIED"
            break

        if attempt_idx < spec.max_repairs:
            active_prompt = build_repair_prompt(
                original_prompt=spec.prompt,
                prior_raw_output=wire_res.extracted_output_text,
                diagnostics=verdict.diagnostics,
                strike_num=attempt_idx + 1,
                max_repairs=spec.max_repairs,
            )

    last = attempts[-1]
    return PacketReceipt(
        packet_id=spec.packet_id,
        milestone=spec.milestone,
        role=spec.role.value,
        provider=spec.provider.value,
        model=spec.model,
        status=final_status,
        final_attempt_index=last.attempt_index,
        response_id=last.response_id,
        prompt_sha256=last.prompt_sha256,
        raw_output_sha256=last.raw_output_sha256,
        attempts=tuple(attempts),
    )


HISTORICAL_PROPOSAL_PACKET_ID_MAP: dict[tuple[str, str, str], str] = {
    ("m1b_twolook_junction", "01_proposer_fugu_ultra", "8a14f81887b5b25430f7e6385d29451155bb78b9e3e1ef85e4f790520d777910"): "M1b_split_report_involution_parity",
    ("m1b_twolook_junction", "02_opponent_openai_frontier", "5c4d603a0d60cd9564a7fc1f21469e4a16c4de7a3c557617d467622c1a71fa12"): "M1b-UM02-DER16412-dark-copy",
    ("m1b_twolook_junction", "03_hygiene_gpt54_mini", "1e2473ab675be566268604d533577db8c434f62e8d5652dc4848d1346d5e8edc"): "M1b-UM02-SD07-CH01-audit-01",
    ("m2_sr_gr_holonomy", "01_closed_interferometer_legs_fugu_ultra", "bddd8ace002e0da173294ff38af755c89b1275335892740f521d1d80fd0f2696"): "SD-02A_SD-05A_SD-05B_SD-08B_closed_interferometer_S3_plaquette_v3",
    ("m2_sr_gr_holonomy", "02_rindler_regauging_opponent_astra", "38de65eae448ab7fb20b01ed27a9bc13e145a76d109f5d0bb621731cd282a95d"): "M2-Black-Rod-based-transport",
    ("m2_sr_gr_holonomy", "03_multihinge_regge_bianchi_fugu_max", "f916a7336bf42280722d8c500c0c239c4bf83fd619dcea0c4fb6aad8f16ca76b"): "multi_hinge_regge_sd06_owe10704_10705",
    ("m2_sr_gr_holonomy", "04_continuum_regulator_fence_sol", "bbd810faad0e351a142885e1d3b38e8e84b91205350c9623b14485a408c8a010"): "OWE-10706_SD-08C_continuum_fence",
    ("m2_sr_gr_holonomy", "05_m2_claim_hygiene_luna", "50db6f43b12c657f21a479efba9e6b273417d94c6f08c601a4d527973f899222"): "SD-GR-OWE-audit-closed-loop",
    ("m3_unified_carrier_pi", "01_carrier_pi_core_and_descent_fugu_ultra", "05be8f915320893298bd1e3520fb3b9fe719a96e3b151b1acaea9cdb4382ca90"): "UM-06A-operational-four-shadow-descent",
    ("m3_unified_carrier_pi", "02_cross_shadow_noninterference_astra", "f844bdfc2a6964152d206f661391431d5305b74a87353e2e7f3b3b11c7d8d289"): "enacted-pi-cross-shadow-orthogonality",
    ("m3_unified_carrier_pi", "03_n2_terms_drop_obstructions_fugu_max", "ceadb3331caeae1443d70ee014d895ed8429df8ffaf8ae49c8e1f255f79efd52"): "CHALMERS-MAINLINE-N2-FINITE-CORRESPONDENCE-GATE-V1",
    ("m3_unified_carrier_pi", "04_kraus_stochastic_dark_copy_lift_sol", "a05d192ca6d0ffeee016bffd6e4a76b857787bc795e00cd119b1726ea695e55f"): "PR517-GAP3-PI-KRAUS-01",
    ("m3_unified_carrier_pi", "05_m3_hygiene_and_sync_luna", "fe1c5e418eadd24fef97fae10735b4058a07600c54dd9f3c59a7167483ff55ac"): "M3-UM-06A-AUDIT",
    ("m4_dark_copy_fork", "01_fork_a_constitutive_gates_fugu_ultra", "a7adf5f60139a4363fb7f5f706e996401565f520d305c34565874d317bd42c44"): "fork-a-incomplete-signature-audit-01",
    ("m4_dark_copy_fork", "02_fork_b_russellian_bundle_astra", "de8e67314d25f7c4bca33d2fad6ced9dca3fc9b1c44a1004007dcd28aef7a5d5"): "fork-b-quotient-image-rigidity-01",
    ("m4_dark_copy_fork", "03_adversarial_fork_breaker_fugu_max", "71cfa2430ddf479346646eaa7bc8d929fd8691854db1a22612587c5127a1173d"): "AB-PHEN-18-FORK-A-B-ATTACK",
    ("m4_dark_copy_fork", "04_fork_c_independence_closure_sol", "2d3568feb00ec0ed0c1fd5fff144a7808225b8c3ae5d126f5e3de218dca0b4c2"): "CHALMERS-PI-FORK-C-DER-16571",
    ("m4_dark_copy_fork", "05_m4_antibodies_and_monograph_verdict_luna", "abee841f5c8d5b9e062e6c02a29b4a325456b8b9343713a44170b4c679a10905"): "PKT-W9-M4-CLAIM-HYGIENE-01",
    ("m5_tabletop_seal_harness", "01_proposer_fugu_ultra", "f48c888dbc3d5ec83fd5029156bac84aabbfee1127ee23ebe53134a5947323d6"): "M5Proposer-DER-16571-EncounterTestimony-strike1-repair",
    ("m5_tabletop_seal_harness", "02_opponent_openai_frontier", "ab2f96d8fad9b2198a039342def05d4df9bd9b689f4104d3873ecd71a4d99366"): "M5Opponent-QP03-CH01-SD04B",
    ("m5_tabletop_seal_harness", "03_hygiene_gpt54_mini", "90888c1b30cd2e5f1ae63678afa6b449fb97e8f3b00897279ef09a9f8312c7c8"): "packet-20261122-001",
}


def verify_swarm_receipt(
    receipt_path: Path,
    repo_root: Path,
    guard: SecretGuard,
    bundle_path: Path | None = None,
) -> tuple[bool, list[str]]:
    """Verify disk or tar.gz bundle bytes, LF discipline, response IDs, schema, and zero secrets."""
    errors: list[str] = []
    if not receipt_path.is_file():
        return False, [f"Receipt file not found: {receipt_path}"]

    bundles = (
        [bundle_path]
        if bundle_path is not None
        else [
            repo_root / rel
            for rel in DEFAULT_SWARM_BUNDLE_RELPATHS
            if (repo_root / rel).is_file()
        ]
    )
    bundle_members: dict[str, bytes] = {}
    for bundle in bundles:
        try:
            members = load_tar_gz_bundle(bundle)
        except Exception as exc:
            return False, [f"Failed to read swarm bundle {bundle}: {exc}"]
        for rel in bundle_members.keys() & members.keys():
            if bundle_members[rel] != members[rel]:
                return False, [f"Conflicting swarm bundle bytes for {rel} in {bundle}"]
        bundle_members.update(members)

    raw_receipt_bytes = receipt_path.read_bytes()
    if b"\r" in raw_receipt_bytes:
        errors.append(f"CR/CRLF byte detected in receipt file {receipt_path}")

    receipt_text = raw_receipt_bytes.decode("utf-8")
    try:
        guard.assert_clean(receipt_text, str(receipt_path))
    except RuntimeError as exc:
        errors.append(str(exc))

    try:
        data = as_dict(json.loads(receipt_text))
    except json.JSONDecodeError as exc:
        return False, [f"Receipt is not valid JSON: {exc}"]
    if data is None:
        return False, ["Receipt root is not a JSON object"]

    if data.get("AuthorityEffect") != "None":
        errors.append("Receipt must declare AuthorityEffect == 'None'")
    if data.get("overall_status") != "COMPLETED":
        errors.append(
            f"Receipt overall_status must be 'COMPLETED', got {data.get('overall_status')!r}"
        )

    manifest_rel = data.get("manifest_relpath")
    manifest_sha = data.get("manifest_sha256")
    if not isinstance(manifest_rel, str) or not manifest_rel.strip() or not isinstance(manifest_sha, str) or not manifest_sha.strip():
        errors.append("Receipt missing required non-empty manifest_relpath/manifest_sha256")
    else:
        manifest_disk = repo_root / manifest_rel
        if manifest_disk.is_file():
            actual_manifest_sha = sha256_lf_str(
                manifest_disk.read_text(encoding="utf-8")
            )
            if actual_manifest_sha != manifest_sha:
                errors.append(
                    f"Manifest SHA-256 mismatch on {manifest_rel} "
                    f"(expected {manifest_sha}, got {actual_manifest_sha})"
                )
        else:
            errors.append(f"Manifest file missing on disk: {manifest_rel}")

    packets = data.get("packets")
    if not isinstance(packets, list) or not packets:
        return False, ["Receipt contains zero packet records"]

    packet_count = data.get("packet_count")
    verified_count = data.get("verified_count")
    if (
        type(packet_count) is not int
        or type(verified_count) is not int
        or verified_count != packet_count
        or packet_count != len(packets)
    ):
        errors.append(
            f"Receipt packet_count/verified_count mismatch "
            f"(verified={verified_count!r}, packet_count={packet_count!r}, len={len(packets)})"
        )

    campaign_name = str(data.get("campaign", ""))
    for pkt in packets:
        pkt_dict = as_dict(pkt)
        if pkt_dict is None:
            errors.append("Malformed packet entry in receipt")
            continue
        pid = str(pkt_dict.get("packet_id", "UNKNOWN"))
        if pkt_dict.get("status") != "VERIFIED":
            errors.append(f"{pid}: packet status must be 'VERIFIED', got {pkt_dict.get('status')!r}")
        attempts = pkt_dict.get("attempts")
        if not isinstance(attempts, list) or not attempts:
            errors.append(f"{pid}: missing attempts list")
            continue
        final_idx = pkt_dict.get("final_attempt_index")
        if type(final_idx) is not int:
            errors.append(f"{pid}: final_attempt_index must be int, got {final_idx!r}")

        terminal_checked = False
        for att_pos, att in enumerate(attempts):
            att_dict = as_dict(att)
            if att_dict is None:
                errors.append(f"{pid}: malformed attempt entry at {att_pos}")
                continue
            idx = att_dict.get("attempt_index")
            verif_dict = as_dict(att_dict.get("verification")) or {}
            attempt_passed = verif_dict.get("passed") is True
            is_terminal = att_pos == len(attempts) - 1
            if is_terminal:
                terminal_checked = True
                if type(final_idx) is int and idx != final_idx:
                    errors.append(
                        f"{pid}: final_attempt_index {final_idx} != last attempt_index {idx!r}"
                    )
                if not attempt_passed:
                    errors.append(f"{pid}[{idx}]: terminal attempt verification.passed must be True")
                if pkt_dict.get("raw_output_sha256") != att_dict.get("raw_output_sha256"):
                    errors.append(f"{pid}[{idx}]: packet raw_output_sha256 != terminal attempt raw_output_sha256")
                if pkt_dict.get("response_id") != att_dict.get("response_id"):
                    errors.append(f"{pid}[{idx}]: packet response_id != terminal attempt response_id")
                ax_census = as_dict(verif_dict.get("axiom_census"))
                if pkt_dict.get("role") in ("proposer", "opponent"):
                    if not ax_census:
                        errors.append(f"{pid}[{idx}]: missing non-empty axiom_census on terminal attempt")
                    else:
                        for thm_k, axs_v in ax_census.items():
                            if not isinstance(axs_v, list) or any(
                                not isinstance(a, str) or a not in ALLOWED_LEAN_AXIOMS for a in axs_v
                            ):
                                errors.append(
                                    f"{pid}[{idx}]: disallowed axioms in census for {thm_k}: {axs_v!r}"
                                )

            resolved_texts: dict[str, str] = {}
            for field_path, field_sha in (
                ("prompt_relpath", "prompt_sha256"),
                ("raw_output_relpath", "raw_output_sha256"),
                ("response_relpath", "response_sha256"),
            ):
                rel = att_dict.get(field_path)
                expected_sha = att_dict.get(field_sha)
                if not isinstance(rel, str) or not isinstance(expected_sha, str):
                    errors.append(f"{pid}[{idx}]: missing {field_path}/{field_sha}")
                    continue
                raw_bytes, _src_kind = resolve_swarm_artifact_bytes(
                    rel, repo_root, bundle_members
                )
                if raw_bytes is None:
                    errors.append(
                        f"{pid}[{idx}]: missing artifact on disk and bundle {rel}"
                    )
                    continue
                if b"\r" in raw_bytes:
                    errors.append(f"{pid}[{idx}]: CR/CRLF byte detected in {rel}")
                actual_sha = hashlib.sha256(raw_bytes).hexdigest()
                if actual_sha != expected_sha:
                    lf_sha = sha256_lf_str(raw_bytes.decode("utf-8", errors="replace"))
                    if lf_sha == expected_sha:
                        errors.append(
                            f"{pid}[{idx}]: CRLF vs LF byte mismatch on {rel} "
                            "(LF matches receipt, source has CRLF)"
                        )
                    else:
                        errors.append(
                            f"{pid}[{idx}]: SHA-256 mismatch on {rel} "
                            f"(expected {expected_sha}, got {actual_sha})"
                        )
                text_content = raw_bytes.decode("utf-8")
                resolved_texts[field_path] = text_content
                try:
                    guard.assert_clean(text_content, rel)
                except RuntimeError as exc:
                    errors.append(str(exc))

            # Verify response.json id parity and disallow ERROR_NO_RESPONSE_ID
            expected_id = att_dict.get("response_id")
            if not isinstance(expected_id, str) or not expected_id.strip() or expected_id == "ERROR_NO_RESPONSE_ID":
                errors.append(f"{pid}[{idx}]: invalid or ERROR_NO_RESPONSE_ID response_id ({expected_id!r})")
            elif "response_relpath" in resolved_texts:
                try:
                    resp_json = as_dict(json.loads(resolved_texts["response_relpath"]))
                except json.JSONDecodeError as exc:
                    errors.append(f"{pid}[{idx}]: response.json invalid JSON ({exc})")
                    resp_json = None
                if resp_json is not None and resp_json.get("id") != expected_id:
                    errors.append(
                        f"{pid}[{idx}]: response_id mismatch "
                        f"({resp_json.get('id')} != {expected_id})"
                    )

            # Enforce JSON-object and proposal schema on verified raw_output.txt
            if attempt_passed and "raw_output_relpath" in resolved_texts:
                out_prop, schema_err = validate_proposal_schema(
                    resolved_texts["raw_output_relpath"]
                )
                if out_prop is None:
                    errors.append(
                        f"{pid}[{idx}]: verified raw_output.txt schema failure ({schema_err})"
                    )
                else:
                    att_raw_sha = str(att_dict.get("raw_output_sha256", ""))
                    expected_prop_pid = HISTORICAL_PROPOSAL_PACKET_ID_MAP.get(
                        (campaign_name, pid, att_raw_sha),
                        pid,
                    )
                    if out_prop.get("packet_id") != expected_prop_pid:
                        errors.append(
                            f"{pid}[{idx}]: proposal packet_id mismatch "
                            f"(expected {expected_prop_pid!r}, got {out_prop.get('packet_id')!r})"
                        )
        if not terminal_checked:
            errors.append(f"{pid}: missing terminal attempt verification")

    return len(errors) == 0, errors


# ---------------------------------------------------------------------------
# Manifest Parsing & Starter Template Generator
# ---------------------------------------------------------------------------


def parse_manifest(manifest_path: Path) -> tuple[str, tuple[PacketSpec, ...]]:
    raw = as_dict(json.loads(manifest_path.read_text(encoding="utf-8")))
    if raw is None:
        raise ValueError("Manifest root must be a JSON object")
    campaign = str(raw.get("campaign", "chalmers_monograph_wave10"))
    raw_packets = raw.get("packets")
    if not isinstance(raw_packets, list) or not raw_packets:
        raise ValueError("Manifest requires non-empty 'packets' array")

    specs: list[PacketSpec] = []
    for item in raw_packets:
        d = as_dict(item)
        if d is None:
            raise ValueError("Each packet entry must be an object")
        eff = d.get("reasoning_effort")
        imports_raw = d.get("allowed_imports", ["Init"])
        allowed_imports = (
            tuple(str(x) for x in imports_raw)
            if isinstance(imports_raw, list)
            else ("Init",)
        )
        specs.append(
            PacketSpec(
                packet_id=str(d["packet_id"]),
                milestone=str(d.get("milestone", "M1b")),
                role=PacketRole(str(d.get("role", "proposer"))),
                provider=ProviderKind(str(d["provider"])),
                wire=WireProtocol(str(d.get("wire", "responses"))),
                model=str(d["model"]),
                reasoning_effort=str(eff) if isinstance(eff, str) else None,
                instructions=str(d["instructions"]),
                prompt=str(d["prompt"]),
                require_lean_check=bool(d.get("require_lean_check", True)),
                allowed_imports=allowed_imports,
                require_zero_float_python=bool(
                    d.get("require_zero_float_python", True)
                ),
                max_repairs=as_int(d.get("max_repairs"), default=2),
                timeout_sec=as_int(d.get("timeout_sec"), default=600),
                use_background=bool(d.get("use_background", False)),
                poll_interval_sec=max(1, as_int(d.get("poll_interval_sec"), default=10)),
            )
        )
    return campaign, tuple(specs)


def emit_sample_manifest(dest: Path, guard: SecretGuard) -> None:
    sample: JsonObject = {
        "campaign": "m1b_twolook_junction",
        "packets": [
            {
                "packet_id": "01_proposer_fugu_ultra",
                "milestone": "M1b",
                "role": "proposer",
                "provider": "fugu",
                "wire": "responses",
                "model": "fugu-ultra",
                "reasoning_effort": "high",
                "require_lean_check": True,
                "allowed_imports": ["Init"],
                "require_zero_float_python": True,
                "max_repairs": 2,
                "timeout_sec": 1800,
                "instructions": (
                    "You are a constructive Lean 4.33.0 formalizer (import Init only, "
                    "0 Classical.choice, 0 sorryAx). Return strict JSON matching schema."
                ),
                "prompt": (
                    "Formalize in Init-only Lean 4.33.0 the Fin 3 end-exchange-equivariant "
                    "3-to-2 split-report obstruction (0/8 valid maps) and construct the "
                    "Bool x Bool 4-to-2 equivariant witness with explicit return-copy choice."
                ),
            },
            {
                "packet_id": "02_opponent_openai_frontier",
                "milestone": "M1b",
                "role": "opponent",
                "provider": "openai",
                "wire": "responses",
                "model": "gpt-6.2-sol",
                "reasoning_effort": "high",
                "require_lean_check": True,
                "allowed_imports": ["Init"],
                "require_zero_float_python": True,
                "max_repairs": 2,
                "timeout_sec": 600,
                "instructions": (
                    "You are Black Rod / Symmetry Hunter. Attempt to construct a counterexample "
                    "or formalize a tighter U x Bool dark-copy lift boundary in Init-only Lean 4."
                ),
                "prompt": (
                    "Test whether Look-1-to-Look-2 retained comparison on fixed (word, verdict) "
                    "can exceed 1/2 without carried participant locus state, and formalize its "
                    "U x Bool product-lift invariance."
                ),
            },
            {
                "packet_id": "03_hygiene_gpt54_mini",
                "milestone": "M1b",
                "role": "hygiene",
                "provider": "openai",
                "wire": "responses",
                "model": "gpt-5.4-mini",
                "reasoning_effort": "low",
                "require_lean_check": False,
                "allowed_imports": ["Init"],
                "require_zero_float_python": True,
                "max_repairs": 1,
                "timeout_sec": 300,
                "instructions": (
                    "Audit claim-ledger scope and 4-point Claim Hygiene boundaries. "
                    "Leave lean_module_source empty and theorem_names empty."
                ),
                "prompt": (
                    "Audit UM-02, SD-07, and CH-01 wording so finite formal ceilings are strictly "
                    "separated from unperformed human tabletop trials."
                ),
            },
        ],
    }
    write_lf_artifact(
        dest,
        json.dumps(sample, ensure_ascii=False, indent=2) + "\n",
        guard,
        "sample_manifest",
    )


# ---------------------------------------------------------------------------
# CLI Entrypoint
# ---------------------------------------------------------------------------


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic multi-model derivation swarm for experiments/chalmers."
    )
    parser.add_argument(
        "--mode",
        choices=("run", "verify", "dry-run", "emit-sample-manifest"),
        default="verify",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=Path(__file__).resolve().parents[4],
        help="Path to omega_codex repository root (housing .env).",
    )
    parser.add_argument(
        "--manifest",
        type=Path,
        default=Path("experiments/ana_000_to_chalmers/manifests/m1b_swarm_manifest.json"),
    )
    parser.add_argument(
        "--receipt",
        type=Path,
        default=None,
        help="Explicit receipt path for --mode verify.",
    )
    parser.add_argument(
        "--bundle",
        type=Path,
        default=None,
        help=(
            "Optional tar.gz bundle fallback for --mode verify when runs/ is absent "
            f"(defaults to {DEFAULT_WAVE1_BUNDLE_RELPATH} when present)."
        ),
    )
    parser.add_argument(
        "--replay",
        action="store_true",
        help="Isolate outputs into runs/<campaign>_replay/ to preserve primary evidence.",
    )
    parser.add_argument("--max-workers", type=int, default=4)
    parser.add_argument("--lean-bin", type=str, default="lean")
    parser.add_argument("--lean-path", type=str, default=None)
    args = parser.parse_args(argv)

    repo_root: Path = args.repo_root.resolve()
    endpoints, guard = resolve_env_endpoints(repo_root)

    if args.mode == "emit-sample-manifest":
        dest = (
            args.manifest
            if args.manifest.is_absolute()
            else repo_root / args.manifest
        )
        emit_sample_manifest(dest, guard)
        print(f"Wrote LF-normalized sample manifest to {dest}")
        return 0

    if args.mode == "verify":
        if args.receipt is None:
            print("Error: --receipt is required for --mode verify", file=sys.stderr)
            return 2
        rcpt = (
            args.receipt
            if args.receipt.is_absolute()
            else repo_root / args.receipt
        )
        bundle_arg = (
            (args.bundle if args.bundle.is_absolute() else repo_root / args.bundle)
            if args.bundle is not None
            else None
        )
        ok, errs = verify_swarm_receipt(
            rcpt, repo_root, guard, bundle_path=bundle_arg
        )
        if not ok:
            for e in errs:
                print(f"[FAIL] {e}", file=sys.stderr)
            return 1
        print(f"COMPLETED verification: {rcpt} (exact LF byte & digest parity)")
        return 0

    if args.mode == "dry-run":
        manifest_path = (
            args.manifest
            if args.manifest.is_absolute()
            else repo_root / args.manifest
        )
        raw_manifest = manifest_path.read_bytes()
        if b"\r" in raw_manifest:
            print(
                f"CR/CRLF byte detected in manifest: {manifest_path}",
                file=sys.stderr,
            )
            return 1
        campaign, specs = parse_manifest(manifest_path)
        seen_ids: set[str] = set()
        needs_core = False
        for s in specs:
            if s.packet_id in seen_ids:
                print(f"Duplicate packet_id in manifest: {s.packet_id}", file=sys.stderr)
                return 1
            seen_ids.add(s.packet_id)
            wire_payload = build_wire_payload(s, s.prompt, s.wire)
            rendered = json.dumps(wire_payload, ensure_ascii=False, indent=2, sort_keys=True)
            guard.assert_clean(rendered, f"dry-run:{s.packet_id}")
            if "ChalmersCore" in s.allowed_imports:
                needs_core = True
            cred_ok = s.provider in endpoints
            print(
                f"[DRY-RUN OK] {s.packet_id} role={s.role.value} "
                f"{s.provider.value}:{s.model} effort={s.reasoning_effort} "
                f"imports={list(s.allowed_imports)} creds_configured={cred_ok}"
            )
        if needs_core:
            core_dir, core_err = ensure_chalmers_core_lean_path(args.lean_bin, repo_root)
            if core_dir is None:
                print(f"[DRY-RUN WARN] ChalmersCore precompile check: {core_err}")
            else:
                print(f"[DRY-RUN OK] ChalmersCore.olean precompiled via {args.lean_bin}")
        print(
            f"COMPLETED dry-run: campaign={campaign} packets={len(specs)} "
            f"manifest={manifest_path.relative_to(repo_root).as_posix()}"
        )
        return 0

    # --mode run
    manifest_path = (
        args.manifest
        if args.manifest.is_absolute()
        else repo_root / args.manifest
    )
    campaign, specs = parse_manifest(manifest_path)

    missing_providers = {
        s.provider for s in specs if s.provider not in endpoints
    }
    if missing_providers:
        names = ", ".join(sorted(p.value for p in missing_providers))
        print(
            f"Missing API credentials in .env / environment for: {names} "
            "(expected OPENAI_API_KEY and SAKANA_API_KEY / FUGU_API_KEY).",
            file=sys.stderr,
        )
        return 2

    chalmers_root = repo_root / "experiments" / "chalmers"
    run_folder_name = f"{campaign}_replay" if args.replay else campaign
    run_root = chalmers_root / "runs" / run_folder_name
    receipt_suffix = "_replay_swarm_receipt.json" if args.replay else "_swarm_receipt.json"
    receipt_out = chalmers_root / "evidence" / f"{campaign}{receipt_suffix}"

    results_by_id: dict[str, PacketReceipt] = {}
    with ThreadPoolExecutor(max_workers=max(1, args.max_workers)) as pool:
        future_map: dict[Future[PacketReceipt], PacketSpec] = {
            pool.submit(
                execute_packet_with_repair_loop,
                spec=s,
                endpoint=endpoints[s.provider],
                run_root=run_root,
                repo_root=repo_root,
                guard=guard,
                lean_bin=args.lean_bin,
                lean_path_env=args.lean_path,
            ): s
            for s in specs
        }
        for fut in as_completed(future_map):
            pkt_receipt = fut.result()
            results_by_id[pkt_receipt.packet_id] = pkt_receipt
            print(
                f"[{pkt_receipt.status}] {pkt_receipt.packet_id} "
                f"({pkt_receipt.provider}:{pkt_receipt.model}, "
                f"attempts={len(pkt_receipt.attempts)})"
            )

    ordered_receipts = [results_by_id[s.packet_id] for s in specs]
    all_verified = all(r.status == "VERIFIED" for r in ordered_receipts)

    swarm_receipt_obj: JsonObject = {
        "AuthorityEffect": "None",
        "schema_version": "1.0.0",
        "campaign": campaign,
        "replay_isolated": args.replay,
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "manifest_relpath": manifest_path.relative_to(repo_root).as_posix(),
        "manifest_sha256": sha256_lf_str(
            manifest_path.read_text(encoding="utf-8")
        ),
        "overall_status": "COMPLETED" if all_verified else "PARTIAL_OR_FAILED",
        "packet_count": len(ordered_receipts),
        "verified_count": sum(1 for r in ordered_receipts if r.status == "VERIFIED"),
        "packets": [r.to_json() for r in ordered_receipts],
    }

    write_lf_artifact(
        receipt_out,
        json.dumps(swarm_receipt_obj, ensure_ascii=False, indent=2) + "\n",
        guard,
        "swarm_receipt",
    )

    ok, errs = verify_swarm_receipt(receipt_out, repo_root, guard)
    if not ok:
        for e in errs:
            print(f"[POST-RUN RECEIPT FAIL] {e}", file=sys.stderr)
        return 1

    print(f"Wrote & verified LF receipt: {receipt_out}")
    return 0 if all_verified else 1


if __name__ == "__main__":
    raise SystemExit(main())
