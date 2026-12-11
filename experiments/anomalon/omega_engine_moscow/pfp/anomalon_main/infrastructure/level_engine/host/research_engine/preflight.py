# Research-grade adapter; AuthorityEffect: None; not a production verifier.
"""Pre-flight against a target checker.  Never the replay of record.

* ``pin``: a checker file is used only at its pinned SHA-256 (``RR-PIN``).
* ``bar``: a checker that accepts an empty or a flag-only payload is refused
  before use (``CHECKER_BELOW_BAR``).
* ``run``: the checker runs in a subprocess, JSON on stdin and stdout.  An
  exception, a timeout or unreadable output is ``ERROR``, never a refusal.
* ``agreement``: each fixture's native verdict must equal the checker's.
  A difference is a named row (``DISAGREEMENT:<fixture>``).

With no pinned checker, the row waits: ``NEEDS_TARGET_CHECKER``, never a pass.

The pin, the bar, the reading of the checker's answer and the agreement rows
are decided by the native engine (``omega_lifts::level_engine::checks``);
this module runs the checker subprocess.

AuthorityEffect: None
"""

from __future__ import annotations

import json
import subprocess
import sys
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path

from omega_engine_pfp.infrastructure.level_engine.host.native_port import NativeRefusal, check

from .errors import IntakeRefusal

TIMEOUT_S = 30


@dataclass(frozen=True)
class CheckerPin:
    path: Path
    sha256: str


def _intake(op: str, **payload: object) -> object:
    try:
        return check(op, **payload)
    except NativeRefusal as error:
        raise IntakeRefusal(error.code, error.detail) from error


def load_checker(pin: CheckerPin) -> Path:
    _intake("checker_pin", path=str(pin.path), sha256=pin.sha256)
    return pin.path


def run_checker(path: Path, obj: object) -> tuple[str, str | None]:
    """Run the checker; its answer is read by the native engine (``ERROR`` when unreadable)."""
    try:
        proc = subprocess.run(
            [sys.executable, str(path)], input=json.dumps(obj).encode("utf-8"),
            capture_output=True, timeout=TIMEOUT_S, check=False,
        )
    except (subprocess.TimeoutExpired, OSError):
        return ("ERROR", None)
    verdict, code = check("checker_output", stdout_hex=proc.stdout.hex(), returncode=proc.returncode)
    return (str(verdict), None if code is None else str(code))


def bar(path: Path) -> None:
    verdicts = [[name, run_checker(path, obj)[0]]
                for name, obj in (("empty", {}), ("flag-only", {"is_valid": True, "passes": True}))]
    _intake("checker_bar", verdicts=verdicts)


def preflight(checker_input: Mapping[str, object], pin: CheckerPin | None) -> dict[str, object]:
    if pin is None:
        answer = check("preflight_rows", pinned=False)
    else:
        path = load_checker(pin)
        bar(path)
        fixtures = checker_input["fixtures"]
        if not isinstance(fixtures, list):
            raise TypeError("checker input fixtures must be a list")
        answer = check("preflight_rows", pinned=True, fixtures=[
            {"id": f["id"], "verdict": run_checker(path, f["input"])[0], "native_verdict": f["native_verdict"]}
            for f in fixtures])
    return {"rows": list(answer["rows"]), "target": str(answer["target"])}
