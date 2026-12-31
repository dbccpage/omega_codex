"""The only path to the Rust engine: one JSON request per process."""
from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path
from typing import Any

CODE_DIR = Path(__file__).resolve().parents[2]
# The slowest request found within the engine's limits took 18 seconds.
TIMEOUT_SECONDS = 120


class EngineError(Exception):
    """The request was malformed or over a limit. A refused move is not this."""


class EngineUnavailable(Exception):
    """The engine could not be run, so nothing was checked."""


def binary() -> Path:
    override = os.environ.get("SG_ENGINE")
    if override:
        return Path(override)
    # The newest build, so a stale release binary never shadows a fresh debug one.
    built = [p for profile in ("release", "debug") if (p := CODE_DIR / "target" / profile / "sg").is_file()]
    if built:
        return max(built, key=lambda p: p.stat().st_mtime)
    raise EngineUnavailable(f"engine not built: run `cargo build --release` in {CODE_DIR}")


def call_raw(payload: bytes) -> dict[str, Any]:
    try:
        done = subprocess.run([str(binary())], input=payload, capture_output=True, timeout=TIMEOUT_SECONDS, check=True)
        return json.loads(done.stdout)
    except (OSError, subprocess.SubprocessError, ValueError) as error:
        raise EngineUnavailable(f"engine failed: {type(error).__name__}") from error


def call(command: str, **arguments: Any) -> Any:
    response = call_raw(json.dumps({"command": command, **arguments}).encode())
    if not response["ok"]:
        raise EngineError(response["error"])
    return response["result"]
