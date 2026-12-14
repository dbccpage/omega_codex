"""Wave 1 OEOS contracts for the operating_system component.

Defines the runtime boundary request/outcome/refusal contracts, the OEOS FFI
seam catalog (3 subprocess FFI paths + 2 PyO3 modules), the Windows ``_ic/``
path/symlink safety validator, and the fail-closed World B sandbox posture.

AuthorityEffect: None.
GenesisEffect: None.
"""

from __future__ import annotations

import hashlib
import re
from collections.abc import Sequence
from dataclasses import dataclass
from pathlib import Path
from typing import Final, Literal

RUNTIME_REQUEST_SCHEMA_V2: Final[str] = "omega.runtime.request.v2"
RUNTIME_OUTCOME_SCHEMA_V2: Final[str] = "omega.runtime.outcome.v2"
SANDBOX_POSTURE_SCHEMA_V1: Final[str] = "omega.sandbox.posture.v1"
FFI_CATALOG_SCHEMA_V1: Final[str] = "omega.oeos.ffi_seam_catalog.v1"

MAX_REQUEST_BYTES: Final[int] = 1_048_576
RUNTIME_MAX_REQUEST_BYTES: Final[int] = 65_536
DAG_RUNTIME_MAX_REQUEST_BYTES: Final[int] = 256 * 1024 + 4096
WOLAND_BOUT_RUNTIME_MAX_REQUEST_BYTES: Final[int] = 1_048_576
LOCAL_CI_RUNTIME_MAX_REQUEST_BYTES: Final[int] = 8 * 1024 * 1024 + 4096
PROMPT_ARTIFACT_RUNTIME_MAX_REQUEST_BYTES: Final[int] = 12 * 1024 * 1024

DispatchPhase = Literal["PRE_DISPATCH_REFUSED", "POST_DISPATCH_UNKNOWN"]
VALID_DISPATCH_PHASES: Final[frozenset[str]] = frozenset(
    {"PRE_DISPATCH_REFUSED", "POST_DISPATCH_UNKNOWN"}
)

ALLOWED_RUNTIME_ACTIONS: Final[frozenset[str]] = frozenset(
    {
        "provider_http_file",
        "woland_support_file",
        "symbol_host_runtime",
        "provider_http",
        "woland_support",
        "woland_bout",
        "architecture_dag_verify",
        "local_ci_gate_evaluate",
        "prompt_artifact",
        "pfp_fail_closed_gate",
        "validate_reply_residual",
        "prompt_workbench",
        "prompt_civilization",
        "llm_turn_rules_evaluate",
        "llm_turn_reply_block_parse",
        "canonical_wire",
        "canonical_unwire",
        "canonical_json",
        "canonical_bytes_hex",
        "domain_digest",
        "parse_unified_diff",
    }
)

_PROMPT_ARTIFACT_BOUND_ACTIONS: Final[frozenset[str]] = frozenset(
    {
        "prompt_artifact",
        "pfp_fail_closed_gate",
        "validate_reply_residual",
        "prompt_workbench",
        "prompt_civilization",
        "llm_turn_rules_evaluate",
        "llm_turn_reply_block_parse",
    }
)

_SHA256_HEX_RE: Final[re.Pattern[str]] = re.compile(r"^[0-9a-f]{64}\Z")
_WINDOWS_RESERVED_RE: Final[re.Pattern[str]] = re.compile(
    r"^(CON|PRN|AUX|NUL|COM[1-9]|LPT[1-9])(?:\..*)?\Z",
    re.IGNORECASE,
)
_REPARSE_POINT_ATTR: Final[int] = 0x400


def runtime_request_byte_limit(action: str) -> int:
    """Return the intake byte ceiling for ``action`` matching OEOS ``ffi.py``."""
    if action == "architecture_dag_verify":
        return DAG_RUNTIME_MAX_REQUEST_BYTES
    if action == "woland_bout":
        return WOLAND_BOUT_RUNTIME_MAX_REQUEST_BYTES
    if action == "local_ci_gate_evaluate":
        return LOCAL_CI_RUNTIME_MAX_REQUEST_BYTES
    if action in _PROMPT_ARTIFACT_BOUND_ACTIONS:
        return PROMPT_ARTIFACT_RUNTIME_MAX_REQUEST_BYTES
    return RUNTIME_MAX_REQUEST_BYTES


def _require_non_empty_str(value: object, field_name: str) -> str:
    if type(value) is not str or not value.strip():
        raise ValueError(f"{field_name} must be a non-empty string")
    return value


@dataclass(frozen=True)
class RuntimeRefusalV1:
    """Typed refusal returned at the OEOS runtime boundary.

    ``dispatch_phase`` distinguishes pre-dispatch refusals (zero external
    spend) from post-dispatch unknown states (spend held pending receipt).
    """

    code: str
    dispatch_phase: DispatchPhase
    detail: str
    authority_effect: Literal["None"] = "None"

    def __post_init__(self) -> None:
        _require_non_empty_str(self.code, "code")
        if self.dispatch_phase not in VALID_DISPATCH_PHASES:
            raise ValueError(
                f"dispatch_phase must be one of {sorted(VALID_DISPATCH_PHASES)}, "
                f"got {self.dispatch_phase!r}"
            )
        _require_non_empty_str(self.detail, "detail")
        if self.authority_effect != "None":
            raise ValueError("authority_effect must remain 'None'")

    @property
    def is_budget_chargeable(self) -> bool:
        """Return False when refused prior to dispatch, True when dispatch state is unknown."""
        return self.dispatch_phase == "POST_DISPATCH_UNKNOWN"


class RuntimeContractError(ValueError):
    """Contract validation error carrying a pre-dispatch ``RuntimeRefusalV1``."""

    def __init__(self, refusal: RuntimeRefusalV1) -> None:
        self.refusal = refusal
        super().__init__(f"{refusal.code} [{refusal.dispatch_phase}]: {refusal.detail}")


def validate_runtime_request_fields(
    *,
    schema: object,
    action: object,
    request_id: object,
    canonical_payload: object,
    terms_ref: object,
) -> RuntimeRefusalV1 | None:
    """Validate ``RuntimeRequestV2`` inputs, returning a pre-dispatch refusal on failure."""
    if schema != RUNTIME_REQUEST_SCHEMA_V2:
        return RuntimeRefusalV1(
            code="HOST_RUNTIME_REQUEST_INVALID",
            dispatch_phase="PRE_DISPATCH_REFUSED",
            detail=f"schema must equal {RUNTIME_REQUEST_SCHEMA_V2!r}",
        )
    if type(action) is not str or action not in ALLOWED_RUNTIME_ACTIONS:
        return RuntimeRefusalV1(
            code="HOST_RUNTIME_ACTION_DISALLOWED",
            dispatch_phase="PRE_DISPATCH_REFUSED",
            detail=f"action {action!r} is not in the OEOS runtime allowlist",
        )
    if type(request_id) is not str or not request_id.strip():
        return RuntimeRefusalV1(
            code="HOST_RUNTIME_REQUEST_INVALID",
            dispatch_phase="PRE_DISPATCH_REFUSED",
            detail="request_id must be a non-empty string",
        )
    if type(terms_ref) is not str or not terms_ref.strip():
        return RuntimeRefusalV1(
            code="HOST_RUNTIME_REQUEST_INVALID",
            dispatch_phase="PRE_DISPATCH_REFUSED",
            detail="terms_ref must be a non-empty string",
        )
    if type(canonical_payload) is not bytes:
        return RuntimeRefusalV1(
            code="HOST_RUNTIME_REQUEST_INVALID",
            dispatch_phase="PRE_DISPATCH_REFUSED",
            detail="canonical_payload must be bytes",
        )
    if len(canonical_payload) == 0:
        return RuntimeRefusalV1(
            code="HOST_RUNTIME_REQUEST_INVALID",
            dispatch_phase="PRE_DISPATCH_REFUSED",
            detail="canonical_payload must be non-empty bytes",
        )
    limit = runtime_request_byte_limit(action)
    if len(canonical_payload) > limit:
        return RuntimeRefusalV1(
            code="HOST_RUNTIME_REQUEST_TOO_LARGE",
            dispatch_phase="PRE_DISPATCH_REFUSED",
            detail=f"canonical_payload size {len(canonical_payload)} exceeds {limit} bytes for {action}",
        )
    return None


@dataclass(frozen=True)
class RuntimeRequestV2:
    """Greenfield v2 runtime request envelope bound to declared ``Terms``."""

    action: str
    request_id: str
    canonical_payload: bytes
    terms_ref: str
    schema: Literal["omega.runtime.request.v2"] = "omega.runtime.request.v2"

    def __post_init__(self) -> None:
        refusal = validate_runtime_request_fields(
            schema=self.schema,
            action=self.action,
            request_id=self.request_id,
            canonical_payload=self.canonical_payload,
            terms_ref=self.terms_ref,
        )
        if refusal is not None:
            raise RuntimeContractError(refusal)

    @property
    def payload_byte_limit(self) -> int:
        return runtime_request_byte_limit(self.action)

    @property
    def payload_sha256(self) -> str:
        return hashlib.sha256(self.canonical_payload).hexdigest()


@dataclass(frozen=True)
class RuntimeOutcomeV2:
    """Railway outcome returned by OEOS runtime dispatch crossings."""

    status: Literal["OK", "REFUSED"]
    canonical_result: bytes | None = None
    receipt_sha256: str | None = None
    refusal: RuntimeRefusalV1 | None = None
    schema: Literal["omega.runtime.outcome.v2"] = "omega.runtime.outcome.v2"
    authority_effect: Literal["None"] = "None"

    def __post_init__(self) -> None:
        if self.schema != RUNTIME_OUTCOME_SCHEMA_V2:
            raise ValueError(f"schema must equal {RUNTIME_OUTCOME_SCHEMA_V2!r}")
        if self.authority_effect != "None":
            raise ValueError("authority_effect must remain 'None'")
        if self.status == "OK":
            if type(self.canonical_result) is not bytes:
                raise ValueError("OK outcome requires bytes canonical_result")
            if type(self.receipt_sha256) is not str or not _SHA256_HEX_RE.fullmatch(
                self.receipt_sha256
            ):
                raise ValueError("OK outcome requires 64-char lowercase hex receipt_sha256")
            if self.refusal is not None:
                raise ValueError("OK outcome must not carry a refusal")
        elif self.status == "REFUSED":
            if not isinstance(self.refusal, RuntimeRefusalV1):
                raise ValueError("REFUSED outcome requires RuntimeRefusalV1")
            if self.canonical_result is not None or self.receipt_sha256 is not None:
                raise ValueError("REFUSED outcome must not carry canonical_result or receipt_sha256")
        else:
            raise ValueError(f"invalid status {self.status!r}")

    @property
    def is_ok(self) -> bool:
        return self.status == "OK"

    @property
    def is_refused(self) -> bool:
        return self.status == "REFUSED"

    @classmethod
    def from_result(
        cls,
        canonical_result: bytes,
        receipt_sha256: str | None = None,
    ) -> RuntimeOutcomeV2:
        if type(canonical_result) is not bytes:
            raise ValueError("canonical_result must be bytes")
        digest = (
            hashlib.sha256(canonical_result).hexdigest()
            if receipt_sha256 is None
            else receipt_sha256
        )
        return cls(
            status="OK",
            canonical_result=canonical_result,
            receipt_sha256=digest,
            refusal=None,
        )

    @classmethod
    def from_refusal(cls, refusal: RuntimeRefusalV1) -> RuntimeOutcomeV2:
        return cls(
            status="REFUSED",
            canonical_result=None,
            receipt_sha256=None,
            refusal=refusal,
        )


def build_runtime_request_outcome(
    *,
    action: object,
    request_id: object,
    canonical_payload: object,
    terms_ref: object,
    schema: object = RUNTIME_REQUEST_SCHEMA_V2,
) -> tuple[RuntimeRequestV2 | None, RuntimeOutcomeV2 | None]:
    """Validate request inputs into either a ``RuntimeRequestV2`` or a ``PRE_DISPATCH_REFUSED`` outcome."""
    refusal = validate_runtime_request_fields(
        schema=schema,
        action=action,
        request_id=request_id,
        canonical_payload=canonical_payload,
        terms_ref=terms_ref,
    )
    if refusal is not None:
        return None, RuntimeOutcomeV2.from_refusal(refusal)
    assert type(action) is str
    assert type(request_id) is str
    assert type(canonical_payload) is bytes
    assert type(terms_ref) is str
    return (
        RuntimeRequestV2(
            action=action,
            request_id=request_id,
            canonical_payload=canonical_payload,
            terms_ref=terms_ref,
        ),
        None,
    )


@dataclass(frozen=True)
class SubprocessFfiPathSpecV1:
    """Specification of one subprocess/file FFI crossing path."""

    path_id: str
    host_class: str
    binary_name: str
    transport_mode: str
    byte_limit: int


@dataclass(frozen=True)
class PyO3ModuleSpecV1:
    """Specification of one in-process PyO3 extension module."""

    module_name: str
    crate_path: str
    role: str


@dataclass(frozen=True)
class OeosFfiSeamCatalogV1:
    """Inventory of OEOS Python-to-Rust crossings (3 subprocess paths + 2 PyO3 modules)."""

    subprocess_paths: tuple[SubprocessFfiPathSpecV1, ...]
    pyo3_modules: tuple[PyO3ModuleSpecV1, ...]
    schema: Literal["omega.oeos.ffi_seam_catalog.v1"] = "omega.oeos.ffi_seam_catalog.v1"
    seam_owner: str = "experiments/anomalon/operating_system"
    authority_effect: Literal["None"] = "None"

    def __post_init__(self) -> None:
        if len(self.subprocess_paths) != 3:
            raise ValueError(
                f"OeosFfiSeamCatalogV1 requires 3 subprocess FFI paths, got {len(self.subprocess_paths)}"
            )
        if len(self.pyo3_modules) != 2:
            raise ValueError(
                f"OeosFfiSeamCatalogV1 requires 2 PyO3 modules, got {len(self.pyo3_modules)}"
            )
        if len({item.path_id for item in self.subprocess_paths}) != 3:
            raise ValueError("subprocess FFI path_ids must be distinct")
        if {item.module_name for item in self.pyo3_modules} != {
            "omega_operad_theory_rs",
            "omega_mub",
        }:
            raise ValueError("pyo3_modules must enumerate omega_operad_theory_rs and omega_mub")
        if self.authority_effect != "None":
            raise ValueError("authority_effect must remain 'None'")

    @classmethod
    def default(cls) -> OeosFfiSeamCatalogV1:
        return cls(
            subprocess_paths=(
                SubprocessFfiPathSpecV1(
                    path_id="woland_support_file",
                    host_class="RustSymbolGameHost",
                    binary_name="core_symbol_game / omega_symbol_game",
                    transport_mode="runtime_file_handoff",
                    byte_limit=RUNTIME_MAX_REQUEST_BYTES,
                ),
                SubprocessFfiPathSpecV1(
                    path_id="provider_http_file",
                    host_class="RustSymbolGameHost",
                    binary_name="core_symbol_game / omega_symbol_game",
                    transport_mode="zero_socket_env_secret_relay",
                    byte_limit=RUNTIME_MAX_REQUEST_BYTES,
                ),
                SubprocessFfiPathSpecV1(
                    path_id="symbol_host_runtime",
                    host_class="RustSymbolGameHost / SymgamHost / RustSandboxHost",
                    binary_name="core_symbol_game / symgam / omega_sandbox",
                    transport_mode="stdin_stdout_or_runtime_file",
                    byte_limit=PROMPT_ARTIFACT_RUNTIME_MAX_REQUEST_BYTES,
                ),
            ),
            pyo3_modules=(
                PyO3ModuleSpecV1(
                    module_name="omega_operad_theory_rs",
                    crate_path="code/rust/math/operad_theory",
                    role="Operad composition and kernel canonicalization bindings",
                ),
                PyO3ModuleSpecV1(
                    module_name="omega_mub",
                    crate_path="code/rust/anomalon/crates_rs/omega_mub",
                    role="Mutually unbiased basis exact algebraic bindings",
                ),
            ),
        )


class IcCustodyPathRefusal(ValueError):
    """Fail-closed refusal for unsafe Windows ``_ic/`` relative paths or reparse points."""

    def __init__(self, code: str, detail: str) -> None:
        self.code = code
        self.detail = detail
        super().__init__(f"{code}: {detail}")


def safe_relative_ic_path(
    relative: str,
    *,
    repo_root: Path | None = None,
    require_ic_prefix: bool = True,
) -> Path:
    """Validate a Windows-safe POSIX relative ``_ic/`` custody path and optional ancestor reparse points.

    Rejects:
    - non-strings, empty paths, backslashes (``\\``), leading/trailing/empty slashes
    - ``.`` or ``..`` traversal segments
    - colons (``:``), ASCII control characters (``< 0x20``), UTF-16 surrogates
    - segments ending in a space (``' '``) or dot (``'.'``)
    - Windows reserved device names (``CON``, ``PRN``, ``AUX``, ``NUL``, ``COM1``-``COM9``, ``LPT1``-``LPT9``)
      with or without extensions
    - non-``_ic/`` roots when ``require_ic_prefix=True``
    - existing symlinks or Windows reparse points/junctions (``0x400``) under ``repo_root``
    """
    if type(relative) is not str or not relative or "\\" in relative:
        raise IcCustodyPathRefusal("UNSAFE_PATH", "relative POSIX path required")

    parts = tuple(relative.split("/"))
    for part in parts:
        if (
            not part
            or part in {".", ".."}
            or ":" in part
            or any(ord(ch) < 32 or 0xD800 <= ord(ch) <= 0xDFFF for ch in part)
            or part[-1] in (" ", ".")
            or _WINDOWS_RESERVED_RE.fullmatch(part) is not None
        ):
            raise IcCustodyPathRefusal("UNSAFE_PATH", f"unsafe path segment in {relative!r}")

    if require_ic_prefix and parts[0] != "_ic":
        raise IcCustodyPathRefusal("UNSAFE_PATH", f"path must live under _ic/: {relative!r}")

    if repo_root is None:
        return Path(*parts)

    candidate = repo_root.absolute()
    for component in ("", *parts):
        if component:
            candidate = candidate / component
        try:
            stat_result = candidate.lstat()
        except FileNotFoundError:
            continue
        attrs = getattr(stat_result, "st_file_attributes", 0)
        if candidate.is_symlink() or (attrs & _REPARSE_POINT_ATTR) != 0:
            raise IcCustodyPathRefusal("REPARSE_REFUSED", str(candidate))
    return candidate


@dataclass(frozen=True)
class SandboxPostureV1:
    """Fail-closed World B ``omega_sandbox`` posture until W-05 verification passes."""

    schema: Literal["omega.sandbox.posture.v1"] = "omega.sandbox.posture.v1"
    outcome: Literal["IsolationUnavailable"] = "IsolationUnavailable"
    code: Literal["ISOLATION_UNAVAILABLE"] = "ISOLATION_UNAVAILABLE"
    posix_posture: Literal["IsolationUnavailable"] = "IsolationUnavailable"
    windows_posture: Literal["IsolationUnavailable"] = "IsolationUnavailable"
    job_objects_are_security_boundary: Literal[False] = False
    allows_child_spawn: Literal[False] = False
    authority_effect: Literal["None"] = "None"
    detail: str = (
        "World B omega_sandbox refuses execution before spawning any child process "
        "on both POSIX and Windows; Job Objects alone do not isolate host "
        "filesystem, registry, credential, or network access."
    )

    def __post_init__(self) -> None:
        if self.schema != SANDBOX_POSTURE_SCHEMA_V1:
            raise ValueError(f"schema must equal {SANDBOX_POSTURE_SCHEMA_V1!r}")
        if self.outcome != "IsolationUnavailable":
            raise ValueError("World B SandboxPostureV1 outcome must remain 'IsolationUnavailable'")
        if self.code != "ISOLATION_UNAVAILABLE":
            raise ValueError("World B SandboxPostureV1 code must remain 'ISOLATION_UNAVAILABLE'")
        if self.posix_posture != "IsolationUnavailable":
            raise ValueError("posix_posture must remain 'IsolationUnavailable'")
        if self.windows_posture != "IsolationUnavailable":
            raise ValueError("windows_posture must remain 'IsolationUnavailable'")
        if self.job_objects_are_security_boundary is not False:
            raise ValueError("job_objects_are_security_boundary must remain False")
        if self.allows_child_spawn is not False:
            raise ValueError("allows_child_spawn must remain False")
        if self.authority_effect != "None":
            raise ValueError("authority_effect must remain 'None'")
        _require_non_empty_str(self.detail, "detail")

    def evaluate_launch(self, command: Sequence[str]) -> RuntimeOutcomeV2:
        """Fail closed before spawning any child process."""
        if not command:
            return RuntimeOutcomeV2.from_refusal(
                RuntimeRefusalV1(
                    code=self.code,
                    dispatch_phase="PRE_DISPATCH_REFUSED",
                    detail=f"{self.detail} (empty command)",
                )
            )
        return RuntimeOutcomeV2.from_refusal(
            RuntimeRefusalV1(
                code=self.code,
                dispatch_phase="PRE_DISPATCH_REFUSED",
                detail=self.detail,
            )
        )
