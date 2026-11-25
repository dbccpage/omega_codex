"""One-shot native transport for the paper rules.

The v1 request, outcome, and bound-file forms follow Anomalon's rust_host/ffi.py
at 51f0d235a9a1eabeedc4f47f89e36cf5359de505.
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path
from typing import Any

from ...domain.rop import Err, Ok, Refusal, Result

REQUEST_SCHEMA = "omega.symbol-game.runtime-request.v1"
OUTCOME_SCHEMA = "omega.symbol-game.runtime-outcome.v1"
OUTCOME_FIELDS = {"schema_version", "action", "success", "result", "error", "authority_effect"}
HOST_VARIABLE = "OMEGA_SYMBOL_GAME_HOST"


def _encode(value: Any) -> bytes:
    return json.dumps(value, allow_nan=False, ensure_ascii=False, separators=(",", ":")).encode("utf-8")


def _unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    decoded: dict[str, Any] = {}
    for key, value in pairs:
        if key in decoded:
            raise ValueError(f"Duplicate native JSON field {key}")
        decoded[key] = value
    return decoded


def _reject_constant(token: str) -> None:
    raise ValueError(f"Invalid native JSON number {token}")


class SymbolGameHost:
    def invoke_runtime(self, action: str, payload: dict[str, Any]) -> Result[dict[str, Any], Refusal]:
        configured = os.environ.get(HOST_VARIABLE)
        binary = Path(configured) if configured else None
        if binary is None or not binary.is_absolute() or not binary.is_file():
            return Err(Refusal("PAPER_RULES_HOST_UNAVAILABLE", f"Set {HOST_VARIABLE} to an absolute path to the prebuilt omega_symbol_game executable."))
        request = {
            "schema_version": REQUEST_SCHEMA,
            "action": action,
            "payload": payload,
        }
        try:
            raw = _encode(request)
            if len(raw) > 65_536:
                return Err(Refusal("HOST_RUNTIME_REQUEST_TOO_LARGE", "Runtime request exceeds 65536 bytes."))
            process = subprocess.run(
                [str(binary), "invoke"], input=raw, capture_output=True, timeout=300, check=True,
            )
            outcome = json.loads(
                process.stdout.decode("utf-8"), object_pairs_hook=_unique_object,
                parse_constant=_reject_constant,
            )
        except (OSError, subprocess.SubprocessError) as error:
            return Err(Refusal("PAPER_RULES_HOST_UNAVAILABLE", str(error)))
        except (ValueError, TypeError, RecursionError) as error:
            return Err(Refusal("HOST_RUNTIME_OUTCOME_INVALID", str(error)))

        if (
            not isinstance(outcome, dict)
            or set(outcome) != OUTCOME_FIELDS
            or outcome["schema_version"] != OUTCOME_SCHEMA
            or outcome["action"] != action
            or outcome["authority_effect"] != "None"
            or type(outcome["success"]) is not bool
        ):
            return Err(Refusal("HOST_RUNTIME_OUTCOME_INVALID", "Unexpected native paper-rules outcome envelope."))
        if outcome["success"]:
            if outcome["error"] is not None or not isinstance(outcome["result"], dict):
                return Err(Refusal("HOST_RUNTIME_OUTCOME_INVALID", "Expected a native result object."))
        elif outcome["result"] is not None or not isinstance(outcome["error"], str):
            return Err(Refusal("HOST_RUNTIME_OUTCOME_INVALID", "Expected a native refusal string."))
        return Ok(outcome)

    def invoke_runtime_with_file(
        self, action: str, payload: dict[str, Any], *, file_action: str,
    ) -> Result[dict[str, Any], Refusal]:
        try:
            raw = _encode(payload)
            if len(raw) <= 60_000:
                return self.invoke_runtime(action, payload)
            if len(raw) > 64 * 1024 * 1024:
                return Err(Refusal("HOST_RUNTIME_REQUEST_TOO_LARGE", "Bound request exceeds 64 MiB."))
            with tempfile.TemporaryDirectory(prefix="omega-paper-rules-") as directory:
                request_file = Path(directory) / "request.json"
                request_file.write_bytes(raw)
                return self.invoke_runtime(file_action, {
                    "request_file": str(request_file),
                    "size": len(raw),
                    "sha256": f"sha256:{hashlib.sha256(raw).hexdigest()}",
                })
        except (OSError, ValueError, TypeError, RecursionError) as error:
            return Err(Refusal("RUNTIME_ARTIFACT_UNAVAILABLE", str(error)))
