"""The single process seam between Python and the native `omega_symbol_game` host.

AuthorityEffect: None. Nothing in this module certifies, promotes, admits, or
terminalizes anything. It moves exact bytes across a process boundary and
checks the native protocol's declared bindings. The prime protocol carries a
request commitment; the runtime protocol carries only an action echo, not a
cryptographic request identity.

Why a subprocess and not PyO3
-----------------------------
The native host's `main.rs` is already a JSON-over-stdin/stdout program with
prime modes (`--describe`, `--derive-carrier-manifest`, and bare stdin ->
evaluate) and a separate `invoke` runtime protocol. Every call crosses as a pair
of byte strings; this adapter returns the complete decoded outcome, not a
raw-stdout custody receipt. A process boundary also
keeps `SolveReceipt`, `ReplayedSolve`, `ControlState` and `StepPermit` inside
one Rust process, as that crate's documentation requires, and it needs no
Python packaging metadata in a repository that deliberately has none.

House rules this module exists to satisfy
-----------------------------------------
- `RULE_FFI_SEAM_ISOLATION_001` and the Parity Seam Isolation Invariant in
  `.agents/AGENTS.md`: FFI seams live in one dedicated module. Callers must not
  spawn the host themselves.
- `RULE_FFI_RESULT_PARITY_001`: every boundary crossing returns the kernel
  railway type. A process or integrity failure becomes `Err(Refusal(...))`,
  never a raised exception or a bare `None`; a valid native refusal remains
  `Ok` evidence. No non-zero exit, malformed byte stream, or timeout escapes
  this module as a traceback.
- OEOS ADR-0001: OEOS owns process and resource control. It does not own
  mathematics, evaluator decisions, terminal verdicts, or `ActionLicense`
  values, and this module authors none of them -- it returns what the host said,
  after checking the host said it about this request.
"""

from __future__ import annotations

import atexit
import hashlib
import json
import math
import os
import queue
import subprocess
import tempfile
import threading
import time
import uuid
from collections import deque
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass
from pathlib import Path
from types import MappingProxyType
from typing import Any, Final

from anomalon.omega_engine.operations.domain.rop.result import Err, Ok, Refusal, Result

__all__ = [
    "CANONICALIZATION_PROFILE",
    "DESCRIPTION_SCHEMA",
    "MAX_REQUEST_BYTES",
    "OUTCOME_SCHEMA",
    "REQUEST_SCHEMA",
    "RUNTIME_MAX_REQUEST_BYTES",
    "RUNTIME_OUTCOME_SCHEMA",
    "RUNTIME_REQUEST_SCHEMA",
    "UNIVERSAL_RUNTIME_INPUT_DOMAIN",
    "HostLocation",
    "RustSandboxHost",
    "RustSymbolGameHost",
    "SymgamHost",
    "canonical_request_bytes",
    "locate_host_binary",
    "verify_exact_rational_witness",
    "verify_outcome",
]

DESCRIPTION_SCHEMA: Final[str] = "omega.oesos.rust-prime-host-description.v1"
REQUEST_SCHEMA: Final[str] = "omega.oesos.rust-prime-host-request.v1"
OUTCOME_SCHEMA: Final[str] = "omega.oesos.rust-prime-host-outcome.v1"
RUNTIME_REQUEST_SCHEMA: Final[str] = "omega.symbol-game.runtime-request.v1"
RUNTIME_OUTCOME_SCHEMA: Final[str] = "omega.symbol-game.runtime-outcome.v1"
# v2: same actions and payloads; a failed dispatch carries a typed `refusal`.
RUNTIME_REQUEST_SCHEMA_V2: Final[str] = "omega.symbol-game.runtime-request.v2"
RUNTIME_OUTCOME_SCHEMA_V2: Final[str] = "omega.symbol-game.runtime-outcome.v2"

CANONICALIZATION_PROFILE: Final[str] = "omega-sorted-json-no-float-v1"

MAX_REQUEST_BYTES: Final[int] = 1_048_576
# The campaign runtime intake ceiling is separate from the prime-host profile.
RUNTIME_MAX_REQUEST_BYTES: Final[int] = 65_536
# Signed projection material has its own complete-envelope bound, not a work budget.
WOLAND_BOUT_RUNTIME_MAX_REQUEST_BYTES: Final[int] = 1024 * 1024
# Matches invoke::MAX_DAG_RUNTIME_REQUEST_BYTES: payload ceiling plus envelope.
DAG_RUNTIME_MAX_REQUEST_BYTES: Final[int] = 256 * 1024 + 4096
# Raw byte arrays and nested artifact provenance need the native action's ceiling.
PROMPT_ARTIFACT_RUNTIME_MAX_REQUEST_BYTES: Final[int] = 12 * 1024 * 1024
# A local-CI gate request may reach the 4 MiB bounded JSON gate limit; carried as a
# JSON string, each byte can at most double when escaped.
LOCAL_CI_RUNTIME_MAX_REQUEST_BYTES: Final[int] = 8 * 1024 * 1024 + 4096

HOST_BINARY_ENV: Final[str] = "OMEGA_SYMBOL_GAME_HOST"
CRATE_NAME: Final[str] = "omega_symbol_game"
# The classifier/detector host. Same transport, same rules; a second binary
# rather than a second seam, so nothing outside this module spawns either.
SYMGAM_BINARY: Final[str] = "symgam"
SYMGAM_BINARY_ENV: Final[str] = "OMEGA_SYMGAM_HOST"
SYMGAM_DESCRIPTION_SCHEMA: Final[str] = "omega.symgam.host-description.v1"
# Each override names one binary. A lookup for any other binary ignores it, so
# pointing OMEGA_SYMBOL_GAME_HOST at the main host cannot hand that binary to
# a symgam caller.
HOST_BINARY_ENVS: Final[Mapping[str, str]] = MappingProxyType(
    {CRATE_NAME: HOST_BINARY_ENV, SYMGAM_BINARY: SYMGAM_BINARY_ENV}
)
WORKSPACE_MARKER: Final[Path] = Path("omega_engine") / "crates_rs" / "Cargo.toml"

DEFAULT_TIMEOUT_SECONDS: Final[float] = 300.0


def _refuse(code: str, message: str, locus: str = "", **details: Any) -> Err:
    """Build the one shape a failed crossing is allowed to take."""
    return Err(
        Refusal(
            code=code,
            message=message,
            locus=locus or "anomalon.omega_engine.os.adapters.rust_host.ffi",
            details=tuple((key, str(value)) for key, value in sorted(details.items())),
        )
    )


@dataclass(frozen=True)
class HostLocation:
    """Where the native host binary was found, and how."""

    binary: Path
    discovered_by: str


def repo_root(start: Path | None = None) -> Path | None:
    """Walk upward until the Rust workspace manifest is visible.

    Returns None rather than guessing, so a caller running from an unexpected
    working directory gets a typed refusal instead of a wrong path.
    """
    here = (start or Path(__file__).resolve()).resolve()
    for candidate in (here, *here.parents):
        if (candidate / WORKSPACE_MARKER).is_file():
            return candidate
    return None


def locate_host_binary(
    explicit: Path | None = None,
    binary_name: str = CRATE_NAME,
) -> Result[HostLocation, Refusal]:
    """Resolve the native host binary.

    Order: explicit argument, then the environment variable that names this
    binary (`OMEGA_SYMBOL_GAME_HOST` for `omega_symbol_game`,
    `OMEGA_SYMGAM_HOST` for `symgam`), then the workspace `target/` directory
    preferring `release` over `debug`. A missing binary is a refusal, not an
    exception -- the caller is expected to surface "the engine is not built"
    as a normal outcome.
    """
    if explicit is not None:
        path = Path(explicit)
        if path.is_file():
            return Ok(HostLocation(binary=path, discovered_by="explicit"))
        return _refuse(
            "HOST_BINARY_NOT_FOUND",
            "the explicitly supplied host binary path does not exist",
            path=path,
        )

    env_name = HOST_BINARY_ENVS.get(binary_name)
    from_env = os.environ.get(env_name) if env_name else None
    if from_env:
        path = Path(from_env)
        if path.is_file():
            return Ok(HostLocation(binary=path, discovered_by="environment"))
        return _refuse(
            "HOST_BINARY_NOT_FOUND",
            f"{env_name} is set but does not point at a file",
            path=path,
        )

    root = repo_root()
    if root is None:
        return _refuse(
            "HOST_BINARY_NOT_FOUND",
            "could not locate the Rust workspace root from this module",
            marker=WORKSPACE_MARKER,
        )

    roots = [root]
    git_file = root / ".git"
    if git_file.is_file():
        try:
            content = git_file.read_text(encoding="utf-8")
            for line in content.splitlines():
                if line.startswith("gitdir:"):
                    gitdir = Path(line.split(":", 1)[1].strip()).resolve()
                    for parent in gitdir.parents:
                        if (parent / WORKSPACE_MARKER).is_file() and parent not in roots:
                            roots.append(parent)
                            break
        except OSError:
            pass

    for r in roots:
        target = r / "omega_engine" / "crates_rs" / "target"
        suffixes = (".exe", "") if os.name == "nt" else ("", ".exe")
        for profile in ("release", "debug"):
            for suffix in suffixes:
                candidate = target / profile / f"{binary_name}{suffix}"
                if candidate.is_file():
                    return Ok(HostLocation(binary=candidate, discovered_by=f"target/{profile}"))

    return _refuse(
        "HOST_BINARY_NOT_FOUND",
        f"the native binary {binary_name!r} is not built; "
        "run `cargo build -j 1` for the crate that provides it",
        searched=target,
    )


def _reject_floats(value: Any, path: str = "$") -> str | None:
    """Return the path of the first float found, or None.

    The declared canonicalization profile is `omega-sorted-json-no-float-v1`.
    Binary floating point has no exact canonical decimal form, so admitting one
    would silently break digest reproducibility between the two languages. A
    bool is deliberately not treated as a number here; `isinstance(True, int)`
    is true in Python and JSON keeps them distinct.
    """
    if isinstance(value, float):
        return path
    if isinstance(value, Mapping):
        for key, item in value.items():
            found = _reject_floats(item, f"{path}.{key}")
            if found is not None:
                return found
        return None
    if isinstance(value, (list, tuple)):
        for index, item in enumerate(value):
            found = _reject_floats(item, f"{path}[{index}]")
            if found is not None:
                return found
    return None


def canonical_request_bytes(request: Mapping[str, Any]) -> Result[bytes, Refusal]:
    """Encode a request under the profile the host declares, or refuse.

    Uses exactly the encoding `compute_rust_host_outcome_root` uses on the
    return leg -- sorted keys, no whitespace, no NaN/Infinity -- so both
    directions of the boundary agree byte for byte.
    """
    if not isinstance(request, Mapping):
        return _refuse(
            "HOST_REQUEST_NOT_CANONICAL",
            "request must be a mapping",
            actual_type=type(request).__name__,
        )

    float_at = _reject_floats(request)
    if float_at is not None:
        return _refuse(
            "HOST_REQUEST_NOT_CANONICAL",
            f"canonicalization profile {CANONICALIZATION_PROFILE} forbids floating point values",
            locus=float_at,
        )

    try:
        encoded = json.dumps(
            request,
            allow_nan=False,
            ensure_ascii=False,
            separators=(",", ":"),
            sort_keys=True,
        ).encode("utf-8")
    except (TypeError, ValueError) as exc:
        return _refuse(
            "HOST_REQUEST_NOT_CANONICAL",
            "request is not JSON-encodable under the canonical profile",
            reason=exc,
        )

    if len(encoded) > MAX_REQUEST_BYTES:
        return _refuse(
            "HOST_REQUEST_TOO_LARGE",
            "request exceeds the host's declared maximum request size",
            size_bytes=len(encoded),
            max_bytes=MAX_REQUEST_BYTES,
        )

    return Ok(encoded)


def _require_string_keys(value: Any) -> None:
    """Reject coerced object keys and text that cannot cross UTF-8 JSON."""
    if isinstance(value, str):
        value.encode("utf-8")
    elif isinstance(value, Mapping):
        for key, item in value.items():
            if not isinstance(key, str):
                raise TypeError("runtime JSON object keys must be strings")
            key.encode("utf-8")
            _require_string_keys(item)
    elif isinstance(value, (list, tuple)):
        for item in value:
            _require_string_keys(item)


def runtime_request_byte_limit(action: str) -> int:
    """The runtime envelope ceiling for ``action``.

    Mirrors ``omega_symbol_game::invoke::runtime_request_byte_limit``, published per action
    in ``--describe-runtime`` (v2) and held equal by ``tests/test_runtime_contract_drift.py``.
    """
    if action == "architecture_dag_verify":
        return DAG_RUNTIME_MAX_REQUEST_BYTES
    if action == "woland_bout":
        return WOLAND_BOUT_RUNTIME_MAX_REQUEST_BYTES
    if action == "local_ci_gate_evaluate":
        return LOCAL_CI_RUNTIME_MAX_REQUEST_BYTES
    if action in {
        "prompt_artifact",
        "pfp_fail_closed_gate",
        "validate_reply_residual",
        "prompt_workbench",
        "prompt_civilization",
        "llm_turn_rules_evaluate",
        "llm_turn_reply_block_parse",
    }:
        return PROMPT_ARTIFACT_RUNTIME_MAX_REQUEST_BYTES
    return RUNTIME_MAX_REQUEST_BYTES


def _runtime_request_bytes(
    action: str,
    payload: Any,
    schema: str = RUNTIME_REQUEST_SCHEMA,
    *,
    request_id: str | None = None,
) -> Result[bytes, Refusal]:
    """Encode finite JSON values for the runtime's action-owned validation.

    Transport admission of a finite float does not assert that any particular
    native action accepts that payload. This is not the prime host's no-float
    commitment profile. Nonfinite numbers, lossy object keys and values that
    cannot cross UTF-8 JSON are refused before spawning. The ceiling includes
    the complete request envelope.
    """
    try:
        if not isinstance(action, str):
            raise TypeError("runtime action must be a string")
        _require_string_keys(payload)
        envelope: dict[str, Any] = {
            "schema_version": schema,
            "action": action,
            "payload": payload,
        }
        if request_id is not None:
            envelope["request_id"] = request_id
        encoded = json.dumps(
            envelope,
            allow_nan=False,
            ensure_ascii=False,
            separators=(",", ":"),
            sort_keys=True,
        ).encode("utf-8")
    except (TypeError, ValueError, UnicodeError, RecursionError) as exc:
        return _refuse(
            "HOST_RUNTIME_REQUEST_INVALID",
            "runtime request is not losslessly UTF-8 JSON-encodable",
            reason=exc,
        )
    limit = runtime_request_byte_limit(action)
    if len(encoded) > limit:
        return _refuse(
            "HOST_RUNTIME_REQUEST_TOO_LARGE",
            "runtime request exceeds the action's intake ceiling",
            size_bytes=len(encoded),
            max_bytes=limit,
        )
    return Ok(encoded)


def _unique_json_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    decoded: dict[str, Any] = {}
    for key, value in pairs:
        if key in decoded:
            raise ValueError("native JSON contains a duplicate object key")
        decoded[key] = value
    return decoded


def _finite_json_float(token: str) -> float:
    value = float(token)
    if not math.isfinite(value):
        raise ValueError("native JSON contains a nonfinite number")
    return value


def _reject_json_constant(token: str) -> Any:
    raise ValueError(f"native JSON contains the non-JSON constant {token}")


def _verify_runtime_outcome(
    action: str, outcome: Mapping[str, Any]
) -> Result[Mapping[str, Any], Refusal]:
    """Validate the existing runtime envelope without inventing request custody."""
    fields = {
        "schema_version",
        "action",
        "success",
        "result",
        "error",
        "authority_effect",
    }
    if set(outcome) != fields:
        return _refuse(
            "HOST_RUNTIME_OUTCOME_INVALID",
            "runtime outcome must carry exactly the six declared fields",
            missing=sorted(fields - set(outcome)),
            extra=sorted(set(outcome) - fields),
        )
    if outcome["schema_version"] != RUNTIME_OUTCOME_SCHEMA:
        return _refuse(
            "HOST_RUNTIME_OUTCOME_SCHEMA_MISMATCH",
            "runtime outcome does not carry the expected schema version",
            expected=RUNTIME_OUTCOME_SCHEMA,
            actual=outcome["schema_version"],
        )
    if outcome["action"] != action:
        return _refuse(
            "HOST_RUNTIME_ACTION_MISMATCH",
            "runtime outcome action does not echo the request action",
            expected=action,
            actual=outcome["action"],
        )
    if outcome["authority_effect"] != "None":
        return _refuse(
            "HOST_AUTHORITY_CEILING_VIOLATED",
            "runtime outcome declares an authority effect other than None",
            actual=outcome["authority_effect"],
        )
    if type(outcome["success"]) is not bool:
        return _refuse("HOST_RUNTIME_OUTCOME_INVALID", "runtime success must be an exact boolean")
    if outcome["success"]:
        # Some(Value::Null) is a legitimate native success and serializes null.
        if outcome["error"] is not None:
            return _refuse(
                "HOST_RUNTIME_OUTCOME_INVALID",
                "successful runtime dispatch must not carry an error",
            )
    elif outcome["result"] is not None or not isinstance(outcome["error"], str):
        return _refuse(
            "HOST_RUNTIME_OUTCOME_INVALID",
            "failed runtime dispatch must carry a string error and a null result",
        )
    return Ok(outcome)


_RUNTIME_REFUSAL_FIELDS: Final[frozenset[str]] = frozenset({"code", "message", "locus", "details"})
_BASE_RUNTIME_OUTCOME_V2_FIELDS: Final[frozenset[str]] = frozenset(
    {"schema_version", "action", "success", "result", "refusal", "authority_effect"}
)
_UNIVERSAL_BINDING_FIELDS: Final[frozenset[str]] = frozenset(
    {"request_id_sha256", "input_digest", "binary_sha256"}
)
UNIVERSAL_RUNTIME_INPUT_DOMAIN: Final[str] = "omega.symbol-game.runtime-input.v1"


def _verify_runtime_outcome_v2(
    action: str, outcome: Mapping[str, Any]
) -> Result[Mapping[str, Any], Refusal]:
    """Validate the v2 envelope: v1 fields with ``error`` replaced by a typed ``refusal``."""
    outcome_keys = set(outcome)
    allowed = _BASE_RUNTIME_OUTCOME_V2_FIELDS | _UNIVERSAL_BINDING_FIELDS
    missing = sorted(_BASE_RUNTIME_OUTCOME_V2_FIELDS - outcome_keys)
    extra = sorted(outcome_keys - allowed)
    if missing or extra:
        return _refuse(
            "HOST_RUNTIME_OUTCOME_INVALID",
            "runtime outcome v2 must carry exactly the six declared fields",
            missing=missing,
            extra=extra,
        )
    if outcome["schema_version"] not in (RUNTIME_OUTCOME_SCHEMA_V2, "v2"):
        return _refuse(
            "HOST_RUNTIME_OUTCOME_SCHEMA_MISMATCH",
            "runtime outcome does not carry the expected schema version",
            expected=RUNTIME_OUTCOME_SCHEMA_V2,
            actual=outcome["schema_version"],
        )
    if outcome["action"] != action:
        return _refuse(
            "HOST_RUNTIME_ACTION_MISMATCH",
            "runtime outcome action does not echo the request action",
            expected=action,
            actual=outcome["action"],
        )
    if outcome["authority_effect"] != "None":
        return _refuse(
            "HOST_AUTHORITY_CEILING_VIOLATED",
            "runtime outcome declares an authority effect other than None",
            actual=outcome["authority_effect"],
        )
    if type(outcome["success"]) is not bool:
        return _refuse("HOST_RUNTIME_OUTCOME_INVALID", "runtime success must be an exact boolean")
    refusal = outcome["refusal"]
    if outcome["success"]:
        if refusal is not None:
            return _refuse(
                "HOST_RUNTIME_OUTCOME_INVALID",
                "successful runtime dispatch must not carry a refusal",
            )
        return Ok(outcome)
    if outcome["result"] is not None:
        return _refuse(
            "HOST_RUNTIME_OUTCOME_INVALID",
            "failed runtime dispatch must carry a null result",
        )
    if (
        not isinstance(refusal, Mapping)
        or set(refusal) != _RUNTIME_REFUSAL_FIELDS
        or not all(isinstance(refusal[key], str) and refusal[key] for key in ("code", "message", "locus"))
        or not isinstance(refusal["details"], Mapping)
    ):
        return _refuse(
            "HOST_RUNTIME_OUTCOME_INVALID",
            "failed runtime dispatch must carry a typed refusal {code, message, locus, details}",
        )
    return Ok(outcome)


def _verify_universal_bindings(
    action: str,
    payload: Any,
    outcome: Mapping[str, Any],
    expected_binary_sha256: str | None = None,
    request_id: str | None = None,
) -> Result[Mapping[str, Any], Refusal]:
    """Verify cryptographic outcome bindings: request_id_sha256, binary_sha256, and input_digest."""
    if request_id is not None:
        expected_req_sha = f"sha256:{hashlib.sha256(request_id.encode('utf-8')).hexdigest()}"
        actual_req_sha = outcome.get("request_id_sha256")
        if actual_req_sha != expected_req_sha:
            return _refuse(
                "HOST_REQUEST_ID_MISMATCH",
                "the runtime answer request_id_sha256 does not match the client request_id",
                action=action,
                expected=expected_req_sha,
                actual=actual_req_sha,
                request_id=request_id,
            )

    if expected_binary_sha256 is not None and "binary_sha256" in outcome:
        actual_binary_sha256 = outcome.get("binary_sha256")
        if actual_binary_sha256 != expected_binary_sha256:
            return _refuse(
                "HOST_BINARY_MISMATCH",
                "the runtime answer binary_sha256 does not match the executable hash",
                action=action,
                expected=expected_binary_sha256,
                actual=actual_binary_sha256,
            )

    if "input_digest" in outcome and outcome.get("input_digest") is not None:
        try:
            expected_input_digest = f"sha256:{framed_sha256(UNIVERSAL_RUNTIME_INPUT_DOMAIN, sorted_json_bytes(payload))}"
        except Exception as exc:
            return _refuse(
                "HOST_INPUT_BINDING_MISMATCH",
                "failed to compute universal input digest for request payload",
                reason=exc,
            )
        actual_input_digest = outcome.get("input_digest")
        if actual_input_digest != expected_input_digest:
            return _refuse(
                "HOST_INPUT_BINDING_MISMATCH",
                "the runtime answer universal input_digest is not bound to the request that was sent",
                action=action,
                expected=expected_input_digest,
                actual=actual_input_digest,
            )

    return _verify_input_binding(action, payload, outcome)


def native_refusal(outcome: Mapping[str, Any]) -> Refusal | None:
    """The typed native refusal of a verified v2 outcome, or None on success.

    A native refusal is evidence, not a transport failure: callers keep the
    outcome ``Ok`` and read the refusal from it.
    """
    refusal = outcome.get("refusal")
    if refusal is None:
        return None
    return Refusal(
        code=refusal["code"],
        message=refusal["message"],
        locus=refusal["locus"],
        details=tuple(sorted((str(k), str(v)) for k, v in refusal["details"].items())),
    )


RUST_HOST_OUTCOME_SCHEMA = "omega.oesos.rust-prime-host-outcome.v1"


def sorted_json_bytes(value: Any) -> bytes:
    """Sorted keys, no whitespace, no NaN: the host's commitment encoding."""
    return json.dumps(
        value,
        allow_nan=False,
        ensure_ascii=False,
        separators=(",", ":"),
        sort_keys=True,
    ).encode("utf-8")


def framed_sha256(domain: str, payload: bytes) -> str:
    """``u32_be(len(domain)) || domain || u64_be(len(payload)) || payload``.

    The framing behind every commitment the Rust host issues
    (``omega_symbol_game_runtime::framed_sha256``), reproduced here so the seam
    can recompute a commitment rather than trust it.
    """
    encoded = domain.encode("utf-8")
    framed = len(encoded).to_bytes(4, "big") + encoded + len(payload).to_bytes(8, "big") + payload
    return hashlib.sha256(framed).hexdigest()


def compute_rust_host_outcome_root(outcome: Mapping[str, Any]) -> str:
    """Reproduce the Rust host's framed SHA-256 outcome commitment."""
    normalized = json.loads(json.dumps(dict(outcome)))
    if not isinstance(normalized, dict):
        raise TypeError("Rust host outcome must be a mapping")
    normalized.pop("outcome_root_sha256", None)
    return framed_sha256(RUST_HOST_OUTCOME_SCHEMA, sorted_json_bytes(normalized))


FUNCTIONAL_REQUEST_DOMAIN: Final[str] = "omega.symbol-game.functional-evaluate-request.v1"
GENESIS_REQUEST_DOMAIN: Final[str] = "omega.genesis.resolve-input.v1"
PROJECTION_REQUEST_DOMAIN: Final[str] = "omega.symbol-game.projection-evaluate-request.v1"
CONTINUUM_REQUEST_DOMAIN: Final[str] = "omega.symbol-game.continuum-evaluate-request.v1"
WDP_PACKET_REQUEST_DOMAIN: Final[str] = "omega.wdp.source-packet-request.v1"
WOLAND_REQUEST_DOMAIN: Final[str] = "omega.woland.bout-input.v1"
NATIVE_PORT_REQUEST_DOMAIN: Final[str] = "omega.native.port-input.v1"


def functional_input_digest(payload: Mapping[str, Any]) -> str:
    """The digest a ``functional_evaluate`` receipt must carry for ``payload``."""
    return framed_sha256(FUNCTIONAL_REQUEST_DOMAIN, sorted_json_bytes(payload))


def projection_input_digest(payload: Mapping[str, Any]) -> str:
    """The commitment carried by a declared finite projection receipt."""
    return framed_sha256(PROJECTION_REQUEST_DOMAIN, sorted_json_bytes(payload))


# Runtime actions whose answer names the request it answers, mapped to the part
# of the payload that answer is bound to. Every other action echoes only its
# name, which binds nothing.
#: Input-bound actions: ``action -> (subject key or None for the whole payload, domain)``.
#: The answer's ``result.input_digest`` must equal ``framed_sha256(domain, json(subject))``.
#: This mirrors ``omega_symbol_game::invoke::input_bindings``, which the binary publishes in
#: ``--describe-runtime`` (v2); ``tests/test_runtime_contract_drift.py`` fails if the two
#: differ. Before that test, six port actions (``immune_screen``, ``immune_pharmacy_search``,
#: ``immune_pharmacy_search_file``, ``intelligence_lifecycle``, ``intelligence_lifecycle_file``,
#: ``workflow_composition_v3``) were missing here, so their answers went unchecked.
_INPUT_BINDINGS: Final[Mapping[str, tuple[str | None, str]]] = MappingProxyType(
    {
        "functional_evaluate": (None, FUNCTIONAL_REQUEST_DOMAIN),
        "functional_verify": ("request", FUNCTIONAL_REQUEST_DOMAIN),
        "projection_evaluate": (None, PROJECTION_REQUEST_DOMAIN),
        "projection_verify": ("request", PROJECTION_REQUEST_DOMAIN),
        "wdp_packet_evaluate": (None, WDP_PACKET_REQUEST_DOMAIN),
        "wdp_packet_verify": ("request", WDP_PACKET_REQUEST_DOMAIN),
        "genesis_resolve": (None, GENESIS_REQUEST_DOMAIN),
        "continuum_evaluate": (None, CONTINUUM_REQUEST_DOMAIN),
        "woland_bout": (None, WOLAND_REQUEST_DOMAIN),
        "immune_allostery": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "immune_clonal": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "immune_admission": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "immune_activation": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "immune_screen": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "immune_pharmacy_search": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "immune_pharmacy_search_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "prompt_civilization": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "woland_support_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "woland_support": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "prompt_rank": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "prompt_metabolism": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "prompt_metabolism_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "learning_signals": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "learning_signals_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "intelligence_lifecycle": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "intelligence_lifecycle_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "skill_garden_cull": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "skill_garden_cull_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "workflow_substitute": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "workflow_validate": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "workflow_graph": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "provider_budget": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "anthropic_messages": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "anthropic_messages_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "provider_http": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "provider_http_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "workflow_operation_v3": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "workflow_composition_v3": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "prompt_workbench": (None, NATIVE_PORT_REQUEST_DOMAIN),
        "prompt_workbench_file": (None, NATIVE_PORT_REQUEST_DOMAIN),
    }
)


def _verify_input_binding(
    action: str, payload: Any, outcome: Mapping[str, Any]
) -> Result[Mapping[str, Any], Refusal]:
    """Refuse an input-bound answer whose digest is not this request's digest.

    A native refusal (``success: false``) carries no result and so no digest;
    it is returned unchanged, as every native verdict is.
    """
    binding = _INPUT_BINDINGS.get(action)
    if binding is None or not outcome["success"]:
        return Ok(outcome)
    key, domain = binding
    subject = payload.get(key) if key is not None and isinstance(payload, Mapping) else payload
    result = outcome["result"]
    claimed = result.get("input_digest") if isinstance(result, Mapping) else None
    if not isinstance(subject, Mapping) or claimed != framed_sha256(domain, sorted_json_bytes(subject)):
        return _refuse(
            "HOST_INPUT_BINDING_MISMATCH",
            "the runtime answer is not bound to the request that was sent",
            action=action,
            claimed=claimed,
        )
    return Ok(outcome)


def _compute_outcome_root(outcome: Mapping[str, Any]) -> Result[str, Refusal]:
    """Recompute the host's framed commitment over the outcome."""
    try:
        return Ok(compute_rust_host_outcome_root(outcome))
    except (TypeError, ValueError) as exc:
        return _refuse(
            "HOST_OUTCOME_ROOT_UNVERIFIABLE",
            "the outcome could not be re-encoded for commitment recomputation",
            reason=exc,
        )


def verify_outcome(
    request: Mapping[str, Any],
    outcome: Mapping[str, Any],
) -> Result[Mapping[str, Any], Refusal]:
    """Check that this outcome is bound to this request, and is self-consistent.

    Independently recomputes the host's `outcome_root_sha256` rather than
    trusting the field, then checks the request-identity echo. An outcome that
    parses but belongs to a different request is the failure mode this exists
    to catch.
    """
    if outcome.get("schema_version") != OUTCOME_SCHEMA:
        return _refuse(
            "HOST_OUTCOME_SCHEMA_MISMATCH",
            "outcome does not carry the expected schema version",
            expected=OUTCOME_SCHEMA,
            actual=outcome.get("schema_version"),
        )

    claimed_root = outcome.get("outcome_root_sha256")
    recomputed = _compute_outcome_root(outcome)
    if isinstance(recomputed, Err):
        return recomputed
    if claimed_root != recomputed.value:
        return _refuse(
            "HOST_OUTCOME_ROOT_MISMATCH",
            "recomputed outcome commitment does not match the value the host emitted",
            claimed=claimed_root,
            recomputed=recomputed.value,
        )

    refused_at_intake = outcome.get("execution_status") == "REFUSED"

    for field in ("request_id_sha256", "challenge_hex"):
        expected = request.get(field)
        actual = outcome.get(field)
        if actual is None:
            # The host nulls the identity fields when it refuses before parsing
            # them -- a malformed request has no id to echo. That is a real
            # outcome and must reach the caller with the host's own refusal
            # codes intact, so it is not treated as a binding failure. Outside
            # a refusal there is no legitimate reason for a null id.
            if refused_at_intake:
                continue
            return _refuse(
                "HOST_OUTCOME_BINDING_MISMATCH",
                f"outcome omits {field} without refusing",
                field=field,
                execution_status=outcome.get("execution_status"),
            )
        if expected is not None and expected != actual:
            return _refuse(
                "HOST_OUTCOME_BINDING_MISMATCH",
                f"outcome {field} does not echo the request",
                field=field,
                expected=expected,
                actual=actual,
            )

    expected_registry = request.get("expected_host_registry_hash_sha256")
    actual_registry = outcome.get("host_registry_hash_sha256")
    if expected_registry is not None and expected_registry != actual_registry:
        return _refuse(
            "HOST_OUTCOME_BINDING_MISMATCH",
            "outcome came from a host whose registry hash is not the one the request pinned",
            expected=expected_registry,
            actual=actual_registry,
        )

    if outcome.get("authority_effect") != "None":
        return _refuse(
            "HOST_AUTHORITY_CEILING_VIOLATED",
            "outcome declares an authority effect other than None",
            actual=outcome.get("authority_effect"),
        )

    return Ok(outcome)


# --------------------------------------------------------------------------
# Process orphan defense & lifecycle registry
# --------------------------------------------------------------------------
_ACTIVE_DAEMONS: set[subprocess.Popen[bytes]] = set()


def _cleanup_daemons() -> None:
    """Ensure zero orphan daemon processes remain on Windows upon process exit."""
    for proc in list(_ACTIVE_DAEMONS):
        try:
            if proc.poll() is None:
                proc.kill()
        except OSError:
            pass
    _ACTIVE_DAEMONS.clear()


atexit.register(_cleanup_daemons)


_POST_SEND_UNKNOWN_CODES: Final[frozenset[str]] = frozenset(
    {"HOST_PIPE_BROKEN", "HOST_DAEMON_EXIT", "HOST_IO_ERROR"}
)


def _outcome_unknown(action: str, request_id: str, cause: Refusal) -> Err[Refusal]:
    """Refuse with ``HOST_OUTCOME_UNKNOWN`` after a request may have executed.

    The daemon is never retried and never replaced by a cold spawn once a
    request was written: the action may have run, so replay needs a durable
    idempotency mechanism this seam does not have (at-most-once custody).
    """
    return _refuse(
        "HOST_OUTCOME_UNKNOWN",
        "the request was sent to the native daemon but no verified outcome was received; "
        "the action may have executed and is not retried",
        action=action,
        request_id=request_id,
        cause_code=cause.code,
    )

class _PersistentDaemonWorker:
    """Persistent stdio worker running `omega_symbol_game invoke-daemon`.

    Provides single-line NDJSON request/response framing with:
    - Dedicated stdout reader thread + Queue for Windows-safe per-request timeouts.
    - Dedicated stderr reader thread + bounded deque preventing pipe buffer deadlocks.
    - Automatic process crash and pipe failure detection.
    - Bounded turn recycling (default: 5,000 turns).
    """

    def __init__(
        self,
        binary: Path,
        environ: Mapping[str, str] | None = None,
        max_turns: int = 5000,
        max_line_bytes: int = 8 * 1024 * 1024,
    ) -> None:
        if max_line_bytes < 1:
            raise ValueError("max_line_bytes must be positive")
        self.binary = binary
        self.environ = environ
        self.max_turns = max_turns
        self.max_line_bytes = max_line_bytes
        self._poisoned = False
        self.turn_count = 0
        self._lock = threading.RLock()
        self.process: subprocess.Popen[bytes] | None = None
        self._stdout_queue: queue.Queue[tuple[bytes | None, Exception | None]] = queue.Queue()
        self._stderr_lines: deque[bytes] = deque(maxlen=100)
        self._stdout_thread: threading.Thread | None = None
        self._stderr_thread: threading.Thread | None = None
        self._spawn()

    def _spawn(self) -> None:
        creationflags = 0
        if os.name == "nt" and hasattr(subprocess, "CREATE_NO_WINDOW"):
            creationflags |= subprocess.CREATE_NO_WINDOW

        self.process = subprocess.Popen(
            [str(self.binary), "invoke-daemon"],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env=self.environ,
            bufsize=0,
            creationflags=creationflags,
        )
        _ACTIVE_DAEMONS.add(self.process)
        self.turn_count = 0
        self._stdout_queue = queue.Queue()
        self._stderr_lines = deque(maxlen=100)
        self._poisoned = False
        proc = self.process

        def _read_stdout(stdout: Any, q: queue.Queue[tuple[bytes | None, Exception | None]]) -> None:
            try:
                while True:
                    line = bytearray()
                    while True:
                        chunk = stdout.readline(self.max_line_bytes + 1 - len(line))
                        if not chunk:
                            break
                        line.extend(chunk)
                        if len(line) > self.max_line_bytes:
                            self._poison(proc)
                            q.put((None, ValueError(f"daemon stdout line exceeds {self.max_line_bytes} bytes")))
                            return
                        if chunk.endswith(b"\n"):
                            break
                    if not line:
                        q.put((None, None))
                        return
                    q.put((bytes(line), None))
            except Exception as exc:
                q.put((None, exc))

        def _read_stderr(stderr: Any, buf: deque[bytes]) -> None:
            try:
                while True:
                    line = stderr.readline()
                    if not line:
                        break
                    buf.append(line)
            except Exception:
                pass

        self._stdout_thread = threading.Thread(
            target=_read_stdout,
            args=(self.process.stdout, self._stdout_queue),
            daemon=True,
            name="RustDaemon-StdoutReader",
        )
        self._stderr_thread = threading.Thread(
            target=_read_stderr,
            args=(self.process.stderr, self._stderr_lines),
            daemon=True,
            name="RustDaemon-StderrReader",
        )
        self._stdout_thread.start()
        self._stderr_thread.start()

    def _poison(self, proc: subprocess.Popen[bytes]) -> None:
        """Kill ``proc`` without taking the lock (a writer may be blocked holding it)."""
        if self.process is proc:
            self._poisoned = True
        try:
            proc.kill()
        except OSError:
            return
        try:
            proc.wait(timeout=1.0)
        except (subprocess.TimeoutExpired, OSError):
            pass

    def is_alive(self) -> bool:
        return not self._poisoned and self.process is not None and self.process.poll() is None

    def close(self) -> None:
        with self._lock:
            if self.process is not None:
                proc = self.process
                self.process = None
                _ACTIVE_DAEMONS.discard(proc)
                try:
                    if proc.poll() is None:
                        if proc.stdin:
                            try:
                                proc.stdin.close()
                            except OSError:
                                pass
                        try:
                            proc.wait(timeout=1.0)
                        except subprocess.TimeoutExpired:
                            proc.kill()
                            proc.wait(timeout=1.0)
                except OSError:
                    pass

    def execute(self, request_bytes: bytes, timeout: float) -> Result[bytes, Refusal]:
        with self._lock:
            if self.turn_count >= self.max_turns or not self.is_alive():
                self.close()
                self._spawn()

            proc = self.process
            if proc is None or proc.stdin is None:
                return _refuse("HOST_SPAWN_FAILED", "native host daemon is unavailable", binary=self.binary)

            wire = request_bytes.rstrip(b"\r\n") + b"\n"
            deadline = time.monotonic() + timeout
            write_errors: list[Exception] = []

            def _write() -> None:
                try:
                    pending = memoryview(wire)
                    while pending:
                        written = proc.stdin.write(pending)
                        if written is None or written <= 0:
                            raise OSError("daemon stdin write made no progress")
                        pending = pending[written:]
                    proc.stdin.flush()
                except Exception as write_exc:
                    write_errors.append(write_exc)

            write_thread = threading.Thread(target=_write, daemon=True, name="RustDaemon-StdinWriter")
            write_thread.start()
            write_thread.join(timeout=max(0.0, deadline - time.monotonic()))
            if write_thread.is_alive():
                self._poison(proc)
                return _refuse(
                    "HOST_TIMEOUT",
                    "the native host daemon did not respond within the allotted time",
                    timeout_seconds=timeout,
                    binary=self.binary,
                )
            if write_errors:
                write_exc = write_errors[0]
                self._poison(proc)
                if isinstance(write_exc, OSError):
                    stderr_text = b"".join(self._stderr_lines).decode("utf-8", errors="replace")[-2048:]
                    return _refuse(
                        "HOST_PIPE_BROKEN", "failed to write to daemon stdin", reason=write_exc, stderr=stderr_text
                    )
                return _refuse("HOST_IO_ERROR", "error writing to native daemon stdin", reason=write_exc)

            try:
                line, exc = self._stdout_queue.get(timeout=max(0.0, deadline - time.monotonic()))
            except queue.Empty:
                self._poison(proc)
                return _refuse(
                    "HOST_TIMEOUT",
                    "the native host daemon did not respond within the allotted time",
                    timeout_seconds=timeout,
                    binary=self.binary,
                )

            if exc is not None:
                self.close()
                return _refuse("HOST_IO_ERROR", "error reading from native daemon stdout", reason=exc)

            if line is None or not line:
                self.close()
                stderr_text = b"".join(self._stderr_lines).decode("utf-8", errors="replace")[-2048:]
                return _refuse(
                    "HOST_DAEMON_EXIT",
                    "native host daemon closed stdout or exited unexpectedly",
                    exit_code=proc.poll(),
                    stderr=stderr_text,
                )

            self.turn_count += 1
            return Ok(line.rstrip(b"\r\n"))


class RustSymbolGameHost:
    """Bounded, refusal-typed access to the native host process."""

    #: Which binary in the workspace target directory this host drives.
    BINARY_NAME: str = CRATE_NAME

    def __init__(
        self,
        binary: Path | None = None,
        timeout_seconds: float = DEFAULT_TIMEOUT_SECONDS,
        process_environ: Mapping[str, str] | None = None,
        *,
        process_observer: Callable[[Mapping[str, Any]], None] | None = None,
        use_daemon: bool = True,
        daemon_max_turns: int = 5000,
    ) -> None:
        if process_observer is not None and not callable(process_observer):
            raise TypeError("process_observer must be callable")
        self._explicit = binary
        self._timeout_seconds = timeout_seconds
        self._process_environ = process_environ
        self._process_observer = process_observer
        # An observer is promised every actual host process capture, and only the
        # one-shot path runs a process per call. With an observer the daemon would
        # answer while the observer saw nothing (the native gate batch then had no
        # capture to bind), so an observed host never uses the daemon.
        self._use_daemon = use_daemon and process_observer is None
        self._daemon_max_turns = daemon_max_turns
        self._daemon_worker: _PersistentDaemonWorker | None = None
        self._daemon_lock = threading.Lock()
        self._binary_sha256_cache: str | None = None

    def close(self) -> None:
        """Shut down the persistent daemon subprocess cleanly."""
        with self._daemon_lock:
            if self._daemon_worker is not None:
                self._daemon_worker.close()
                self._daemon_worker = None

    def __enter__(self) -> RustSymbolGameHost:
        return self

    def __exit__(self, exc_type: Any, exc_val: Any, exc_tb: Any) -> None:
        self.close()

    def __del__(self) -> None:
        self.close()

    def _get_binary_sha256(self, binary: Path) -> str | None:
        if self._binary_sha256_cache is None:
            try:
                self._binary_sha256_cache = f"sha256:{hashlib.sha256(binary.read_bytes()).hexdigest()}"
            except OSError:
                return None
        return self._binary_sha256_cache

    def _get_or_create_daemon(self) -> Result[_PersistentDaemonWorker, Refusal]:
        with self._daemon_lock:
            if self._daemon_worker is not None and self._daemon_worker.is_alive():
                return Ok(self._daemon_worker)
            located = locate_host_binary(self._explicit, self.BINARY_NAME)
            if isinstance(located, Err):
                return located
            binary = located.value.binary
            if self._daemon_worker is not None:
                self._daemon_worker.close()
            try:
                self._daemon_worker = _PersistentDaemonWorker(
                    binary=binary,
                    environ=self._process_environ,
                    max_turns=self._daemon_max_turns,
                )
                return Ok(self._daemon_worker)
            except (OSError, subprocess.SubprocessError) as exc:
                return _refuse("HOST_SPAWN_FAILED", "failed to spawn persistent daemon", reason=exc, binary=binary)

    def _run(
        self,
        args: Sequence[str],
        stdin_bytes: bytes | None,
    ) -> Result[Mapping[str, Any], Refusal]:
        located = locate_host_binary(self._explicit, self.BINARY_NAME)
        if isinstance(located, Err):
            return located
        binary = located.value.binary

        started = time.monotonic_ns()
        try:
            completed = subprocess.run(
                [str(binary), *args],
                input=stdin_bytes if stdin_bytes is not None else b"",
                capture_output=True,
                timeout=self._timeout_seconds,
                check=False,
                env=self._process_environ,
            )
        except subprocess.TimeoutExpired:
            return _refuse(
                "HOST_TIMEOUT",
                "the native host did not terminate within the allotted time",
                timeout_seconds=self._timeout_seconds,
                binary=binary,
            )
        except OSError as exc:
            return _refuse(
                "HOST_SPAWN_FAILED",
                "the native host process could not be started",
                reason=exc,
                binary=binary,
            )

        if self._process_observer is not None:
            # A per-instance host-owned observer receives the actual capture
            # before parsing, including failed exits and invalid JSON. It does
            # not authenticate an OS/kernel observation or bound stream size.
            capture = MappingProxyType({
                "args": (str(binary), *args),
                "stdin_bytes": stdin_bytes if stdin_bytes is not None else b"",
                "stdout_bytes": completed.stdout,
                "stderr_bytes": completed.stderr,
                "exit_code": completed.returncode,
                "elapsed_seconds": (time.monotonic_ns() - started) / 1_000_000_000,
            })
            try:
                self._process_observer(capture)
            except Exception as exc:
                return _refuse("HOST_OBSERVATION_FAILED", "native capture could not be retained", reason=exc)

        if completed.returncode != 0:
            return _refuse(
                "HOST_NONZERO_EXIT",
                "the native host exited non-zero",
                exit_code=completed.returncode,
                stderr=completed.stderr.decode("utf-8", errors="replace")[:2048],
            )

        try:
            decoded = json.loads(
                completed.stdout.decode("utf-8"),
                object_pairs_hook=_unique_json_object,
                parse_float=_finite_json_float,
                parse_constant=_reject_json_constant,
            )
            _require_string_keys(decoded)
        except (UnicodeDecodeError, ValueError, RecursionError) as exc:
            return _refuse(
                "HOST_OUTPUT_NOT_JSON",
                "the native host wrote something that is not JSON to stdout",
                reason=exc,
                stdout_prefix=completed.stdout[:256],
            )

        if not isinstance(decoded, dict):
            return _refuse(
                "HOST_OUTPUT_NOT_OBJECT",
                "the native host returned a JSON value that is not an object",
                actual_type=type(decoded).__name__,
            )

        return Ok(decoded)

    def invoke_runtime_with_file(
        self, action: str, payload: Any, *, file_action: str
    ) -> Result[Mapping[str, Any], Refusal]:
        """Move large artifacts through a digest-bound file owned by this process seam.

        The file action must verify the declared digest and size before decoding.
        Small inputs continue through the ordinary runtime envelope.
        """
        try:
            _require_string_keys(payload)
            raw = json.dumps(
                payload, allow_nan=False, ensure_ascii=False, separators=(",", ":")
            ).encode("utf-8")
            if len(raw) <= 60_000:
                return self.invoke_runtime(action, payload)
            if len(raw) > 64 * 1024 * 1024:
                return _refuse("RUNTIME_REQUEST_TOO_LARGE", "bound artifact exceeds 64 MiB")
            with tempfile.TemporaryDirectory(prefix="omega-runtime-") as directory:
                request_file = Path(directory) / "request.json"
                request_file.write_bytes(raw)
                return self.invoke_runtime(
                    file_action,
                    {
                        "request_file": str(request_file),
                        "size": len(raw),
                        "sha256": "sha256:" + hashlib.sha256(raw).hexdigest(),
                    },
                )
        except (OSError, TypeError, ValueError, RecursionError) as exc:
            return _refuse("RUNTIME_ARTIFACT_UNAVAILABLE", str(exc))

    def invoke_runtime(self, action: str, payload: Any) -> Result[Mapping[str, Any], Refusal]:
        """Return the complete runtime outcome, never only its result payload.

        ``Ok`` means transport and envelope checks passed. Native ``success``
        reports dispatch, not semantic acceptance; even ``success: false`` is
        retained as ``Ok`` with the native error. Callers must retain this
        record before inspecting either success or the inner semantic result.

        Most runtime actions carry no request digest, so their action echo is
        not a request binding. Input-bound actions (``functional_evaluate``,
        ``functional_verify``) answer with an ``input_digest`` that is recomputed
        here and refused as ``HOST_INPUT_BINDING_MISMATCH`` when it differs. The
        request is size-limited; stdout is still captured in memory, not
        protected by a bounded streaming reader.
        """
        request_id = f"req-{uuid.uuid4().hex}"
        if self._use_daemon:
            daemon_encoded = _runtime_request_bytes(
                action, payload, RUNTIME_REQUEST_SCHEMA_V2, request_id=request_id
            )
            if isinstance(daemon_encoded, Err):
                return daemon_encoded
            request_bytes = daemon_encoded.value
            worker_res = self._get_or_create_daemon()
            if isinstance(worker_res, Ok):
                worker = worker_res.value
                line_res = worker.execute(request_bytes, self._timeout_seconds)
                if isinstance(line_res, Err) and line_res.error.code in _POST_SEND_UNKNOWN_CODES:
                    return _outcome_unknown(action, request_id, line_res.error)

                if isinstance(line_res, Ok):
                    try:
                        decoded = json.loads(
                            line_res.value.decode("utf-8"),
                            object_pairs_hook=_unique_json_object,
                            parse_float=_finite_json_float,
                            parse_constant=_reject_json_constant,
                        )
                        _require_string_keys(decoded)
                    except (UnicodeDecodeError, ValueError, RecursionError) as exc:
                        return _refuse("HOST_OUTPUT_NOT_JSON", "daemon wrote non-JSON output", reason=exc)

                    verified = _verify_runtime_outcome_v2(action, decoded)
                    if isinstance(verified, Err):
                        return verified
                    expected_binary = self._get_binary_sha256(worker.binary)
                    return _verify_universal_bindings(
                        action,
                        payload,
                        verified.value,
                        expected_binary_sha256=expected_binary,
                        request_id=request_id,
                    )
                if isinstance(line_res, Err):
                    return line_res

        encoded = _runtime_request_bytes(action, payload)
        if isinstance(encoded, Err):
            return encoded
        produced = self._run(["invoke"], stdin_bytes=encoded.value)
        if isinstance(produced, Err):
            return produced
        verified = _verify_runtime_outcome(action, produced.value)
        if isinstance(verified, Err):
            return verified
        return _verify_input_binding(action, payload, verified.value)

    def invoke_runtime_typed(
        self, action: str, payload: Any
    ) -> Result[Mapping[str, Any], Refusal]:
        """Like :meth:`invoke_runtime`, over the v2 envelope with a typed refusal.

        ``Ok`` still means only that transport and envelope checks passed. A
        failed dispatch is ``Ok`` with ``success: false`` and a ``refusal``
        ``{code, message, locus, details}``; read it with :func:`native_refusal`.
        """
        request_id = f"req-{uuid.uuid4().hex}"
        if self._use_daemon:
            daemon_encoded = _runtime_request_bytes(
                action, payload, RUNTIME_REQUEST_SCHEMA_V2, request_id=request_id
            )
            if isinstance(daemon_encoded, Err):
                return daemon_encoded
            request_bytes = daemon_encoded.value
            worker_res = self._get_or_create_daemon()
            if isinstance(worker_res, Ok):
                worker = worker_res.value
                line_res = worker.execute(request_bytes, self._timeout_seconds)
                if isinstance(line_res, Err) and line_res.error.code in _POST_SEND_UNKNOWN_CODES:
                    return _outcome_unknown(action, request_id, line_res.error)

                if isinstance(line_res, Ok):
                    try:
                        decoded = json.loads(
                            line_res.value.decode("utf-8"),
                            object_pairs_hook=_unique_json_object,
                            parse_float=_finite_json_float,
                            parse_constant=_reject_json_constant,
                        )
                        _require_string_keys(decoded)
                    except (UnicodeDecodeError, ValueError, RecursionError) as exc:
                        return _refuse("HOST_OUTPUT_NOT_JSON", "daemon wrote non-JSON output", reason=exc)

                    verified = _verify_runtime_outcome_v2(action, decoded)
                    if isinstance(verified, Err):
                        return verified
                    expected_binary = self._get_binary_sha256(worker.binary)
                    return _verify_universal_bindings(
                        action,
                        payload,
                        verified.value,
                        expected_binary_sha256=expected_binary,
                        request_id=request_id,
                    )
                if isinstance(line_res, Err):
                    return line_res

        encoded = _runtime_request_bytes(action, payload, RUNTIME_REQUEST_SCHEMA_V2)
        if isinstance(encoded, Err):
            return encoded
        produced = self._run(["invoke"], stdin_bytes=encoded.value)
        if isinstance(produced, Err):
            return produced
        verified = _verify_runtime_outcome_v2(action, produced.value)
        if isinstance(verified, Err):
            return verified
        return _verify_input_binding(action, payload, verified.value)

    def describe(self) -> Result[Mapping[str, Any], Refusal]:
        """Ask the host to identify itself.

        The returned record carries the registry hash and source revision a
        caller must pin into a request, so this is normally the first call.
        """
        result = self._run(["--describe"], stdin_bytes=None)
        if isinstance(result, Err):
            return result

        description = result.value
        if description.get("schema_version") != DESCRIPTION_SCHEMA:
            return _refuse(
                "HOST_DESCRIPTION_SCHEMA_MISMATCH",
                "host description does not carry the expected schema version",
                expected=DESCRIPTION_SCHEMA,
                actual=description.get("schema_version"),
            )
        if description.get("authority_effect") != "None":
            return _refuse(
                "HOST_AUTHORITY_CEILING_VIOLATED",
                "host description declares an authority effect other than None",
                actual=description.get("authority_effect"),
            )
        return Ok(description)

    def derive_carrier_manifest(
        self,
        request: Mapping[str, Any],
    ) -> Result[Mapping[str, Any], Refusal]:
        """Summarise a request's carrier without evaluating it."""
        encoded = canonical_request_bytes(request)
        if isinstance(encoded, Err):
            return encoded
        return self._run(["--derive-carrier-manifest"], stdin_bytes=encoded.value)

    def evaluate(self, request: Mapping[str, Any]) -> Result[Mapping[str, Any], Refusal]:
        """Evaluate one request and return a verified outcome.

        The outcome is checked against this request before it is returned, so a
        caller receiving `Ok` has an outcome whose commitment was independently
        recomputed here and whose identity fields echo what was sent.

        `Ok` does NOT mean the host accepted anything. A host outcome carrying
        `execution_status: "REFUSED"` is still returned as `Ok`, because it is a
        verified evidence record and the refusal is the host's verdict to make.
        OEOS may not author an evaluator decision or terminal verdict
        (ADR-0001), so this seam must not relabel a host refusal as its own.
        `Err` is reserved for the transport and integrity failures this module
        genuinely owns: a missing binary, a timeout, a non-zero exit, output
        that is not a JSON object, a commitment that does not recompute, or an
        outcome bound to a different request.

        Callers must branch on `execution_status` and retain the whole record;
        the Zero Data-Loss Invariant in `.agents/AGENTS.md` forbids discarding
        it.
        """
        encoded = canonical_request_bytes(request)
        if isinstance(encoded, Err):
            return encoded

        produced = self._run([], stdin_bytes=encoded.value)
        if isinstance(produced, Err):
            return produced

        return verify_outcome(request, produced.value)


class SymgamHost(RustSymbolGameHost):
    """The classifier and detector host.

    Same process seam, same refusal discipline, different binary. Two operations
    that prune a search *without a model call*:

    - :meth:`classify_board` decides which repair moves can possibly help. A
      ``LOCAL_CURVATURE`` verdict means every gauge move provably preserves the
      syndrome, so rewording is wasted effort and the branch dies for free.
    - :meth:`detect` decides whether a candidate is worth replaying at all.

    Both return ``Ok`` for any well-formed answer, including a refusal, for the
    same reason :meth:`RustSymbolGameHost.evaluate` does: the verdict belongs to
    the host, and OEOS may not author one. ``Err`` means the seam could not
    vouch for the bytes.
    """

    BINARY_NAME = SYMGAM_BINARY

    def request(
        self, mode: str, raw_bytes: bytes | None = None
    ) -> Result[Mapping[str, Any], Refusal]:
        """Forward a bounded symgam request without rewriting its custody bytes.

        Keep all detector context fields and the raw-byte digest intact. This
        is the public presentation seam; callers do not select another binary
        or access the private process runner when symgam is unavailable.
        """
        if mode == "--describe" and raw_bytes is None:
            return self.describe()
        if mode not in ("classify-board", "detect"):
            return _refuse("HOST_MODE_UNSUPPORTED", "unsupported symgam operation", mode=mode)
        if not isinstance(raw_bytes, bytes):
            return _refuse("HOST_REQUEST_NOT_BYTES", "symgam request must be bytes")
        if len(raw_bytes) > MAX_REQUEST_BYTES:
            return _refuse(
                "HOST_REQUEST_TOO_LARGE",
                "symgam request exceeds its byte limit",
                limit=MAX_REQUEST_BYTES,
            )
        return self._run([mode], stdin_bytes=raw_bytes)

    def describe(self) -> Result[Mapping[str, Any], Refusal]:
        result = self._run(["--describe"], stdin_bytes=None)
        if isinstance(result, Err):
            return result
        description = result.value
        if description.get("schema_version") != SYMGAM_DESCRIPTION_SCHEMA:
            return _refuse(
                "HOST_DESCRIPTION_SCHEMA_MISMATCH",
                "symgam description does not carry the expected schema version",
                expected=SYMGAM_DESCRIPTION_SCHEMA,
                actual=description.get("schema_version"),
            )
        return Ok(description)

    def classify_board(
        self,
        d0: Sequence[Sequence[int]],
        d1: Sequence[Sequence[int]],
        a: Sequence[int],
    ) -> Result[Mapping[str, Any], Refusal]:
        """Classify one declared finite gauge board.

        The chain law is checked first: a nonzero ``D1*D0`` is ``BOARD_INVALID``
        and outranks everything, because a graded diagram is not a cochain
        complex and interpreting its syndrome would be a category error.
        """
        request = {
            "d0": [list(row) for row in d0],
            "d1": [list(row) for row in d1],
            "a": list(a),
        }
        encoded = canonical_request_bytes(request)
        if isinstance(encoded, Err):
            return encoded
        return self._run(["classify-board"], stdin_bytes=encoded.value)

    def detect(
        self,
        candidate: Mapping[str, Any],
        *,
        prompt: str | None = None,
        unexplored_branches: int = 0,
        seen_digests: Sequence[str] | None = None,
        semantic_replay_passed: bool = False,
    ) -> Result[Mapping[str, Any], Refusal]:
        """Run the anti-skill pharmacy over one candidate packet."""
        request = {
            "candidate": dict(candidate),
            "context": {
                "prompt": prompt,
                "unexplored_branches": unexplored_branches,
                "seen_digests": list(seen_digests or []),
                "semantic_replay_passed": semantic_replay_passed,
            },
        }
        encoded = canonical_request_bytes(request)
        if isinstance(encoded, Err):
            return encoded
        return self._run(["detect"], stdin_bytes=encoded.value)


class RustSandboxHost(RustSymbolGameHost):
    """Transport SandboxConfig to the native resource-control owner.

    This uses the same process seam as the Symbol Game host. Native sandbox
    refusals remain evidence; unavailable binaries never run the command in Python.
    """

    BINARY_NAME = "omega-sandbox-run"

    def execute(self, config: Mapping[str, Any], *, observe_resources: bool = False) -> Result[Mapping[str, Any], Refusal]:
        try:
            encoded = json.dumps(dict(config), allow_nan=False).encode("utf-8")
        except (TypeError, ValueError, UnicodeError) as exc:
            return _refuse(
                "SANDBOX_CONFIG_INVALID", "sandbox configuration is not JSON", reason=exc
            )
        if len(encoded) > MAX_REQUEST_BYTES:
            return _refuse(
                "SANDBOX_CONFIG_TOO_LARGE", "sandbox configuration exceeds ingress limit"
            )
        return self._run(["--observe-resources"] if observe_resources else [], encoded)


def verify_exact_rational_witness(
    boundary_cochains: Mapping[str, Any],
    carrier_hash: str,
) -> tuple[bool, str, dict[str, Any]]:
    """Contract reference for Rust FFI rational witness verification.

    Bridges PROJECT.md line 124 interface contract to the Clean Architecture domain port.
    Unpacks Result[WitnessVerificationResult, Refusal] to (is_valid, residual_digest, details).
    AuthorityEffect: None.
    """
    from anomalon.omega_engine.operations.domain.ports.witness_port import (
        ExactRational,
        FloatForbiddenError,
        WitnessVerificationRequest,
    )
    from anomalon.omega_engine.operations.infrastructure.rust_host.witness_adapter import (
        RustWitnessAdapter,
    )

    if not isinstance(boundary_cochains, Mapping):
        return (
            False,
            "",
            {
                "error": f"boundary_cochains must be a mapping, got {type(boundary_cochains).__name__}"
            },
        )

    parsed: dict[str, ExactRational] = {}
    for edge, val in boundary_cochains.items():
        if isinstance(val, float):
            return (
                False,
                "",
                {"error": f"Float forbidden for {edge}: {val}", "refusal_code": "FLOAT_FORBIDDEN"},
            )
        if not isinstance(val, (str, int, ExactRational)):
            return (False, "", {"error": f"Invalid coefficient type for {edge}: {type(val)}"})
        try:
            if isinstance(val, ExactRational):
                parsed[edge] = val
            elif isinstance(val, int):
                parsed[edge] = ExactRational(val, 1)
            else:
                parsed[edge] = ExactRational.from_str(val)
        except FloatForbiddenError as exc:
            return (False, "", {"error": str(exc), "refusal_code": "FLOAT_FORBIDDEN"})
        except (ValueError, ZeroDivisionError) as exc:
            return (False, "", {"error": f"Invalid rational representation for {edge}: {exc}"})

    try:
        req = WitnessVerificationRequest(
            boundary_cochains=parsed,
            carrier_hash=carrier_hash,
            authority_effect="None",
        )
    except (TypeError, ValueError) as exc:
        return (False, "", {"error": str(exc)})

    adapter = RustWitnessAdapter()
    result = adapter.verify_witness(req)
    if result.is_ok:
        val = result.unwrap()
        return (val.is_valid, val.residual_digest, dict(val.details))
    refusal = result.unwrap_err()
    return (False, "", {"error": refusal.message, "refusal_code": refusal.code})
