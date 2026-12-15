"""W-015 retinue gates. AuthorityEffect: None.

The transition check is IntergateEvaluator over the existing omega_woland
intergate kernel. This module does not reimplement a receipt or a gate.
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
import tempfile
import types
from pathlib import Path

import pytest
import yaml

MOSCOW = Path(__file__).resolve().parents[1]
RETINUE = MOSCOW / "woland" / "anomalon_main" / "the_master_and_margarita"
GATES = RETINUE / "gates"
INTEGRATION = MOSCOW / "woland" / "anomalon_main" / "documentation" / "retinue_gate_integration.md"
TARGET_DIR = Path(tempfile.gettempdir()) / "woland-target-w015"
IG10 = "PFP-IG-10-TERMINAL-REALITY-TETHER"
RAW_MASTER = "PFP-07-MASTER"
RESOLVED_MASTER = "PFP-07-THE-MASTER"
STRAVINSKY = "PFP-11-STRAVINSKY"


def _package(name: str, directory: Path) -> types.ModuleType:
    module = types.ModuleType(name)
    module.__path__ = [str(directory)]
    module.__package__ = name
    module.__file__ = str(directory / "__init__.py")
    sys.modules[name] = module
    return module


def _mount_packages() -> None:
    """Load the retinue modules without executing relocated package initializers."""
    woland = MOSCOW / "woland" / "anomalon_main"
    operations = MOSCOW / "operations"
    _package("omega_engine_woland", woland)
    _package("omega_engine_woland.domain", woland / "domain")
    _package("omega_engine_woland.domain.intergates", woland / "domain" / "intergates")
    _package("omega_engine_woland.infrastructure", woland / "infrastructure")
    _package("omega_engine_operations", operations)
    _package("omega_engine_operations.domain", operations / "domain")
    _package("omega_engine_operations.domain.rop", operations / "domain" / "rop")
    ports = types.ModuleType("omega_engine_woland.domain.ports")
    ports.SourceFileReaderPort = object
    ports.get_source_file_reader_port = lambda: None
    sys.modules["omega_engine_woland.domain.ports"] = ports


_mount_packages()

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal  # noqa: E402
from omega_engine_woland.domain.intergates.cogwar_shield import (  # noqa: E402
    FOUR_PART_SUMMARY_HEADERS,
)
from omega_engine_woland.domain.intergates.evaluator import IntergateEvaluator  # noqa: E402
from omega_engine_woland.domain.intergates.intergate_loader import (  # noqa: E402
    load_intergate_specs,
)
from omega_engine_woland.domain.intergates.payload_contract import (  # noqa: E402
    validate_payload,
)
from omega_engine_woland.infrastructure.source_file_reader import (  # noqa: E402
    FilesystemSourceFileReaderAdapter,
)


def _none_effect(value: object) -> bool:
    return value is None or value == "None"


def _load_register() -> dict:
    return yaml.safe_load((GATES / "gate_register.yaml").read_text(encoding="utf-8"))


def _gate_rows(register: dict) -> list[dict]:
    return [*register["primary_gates"], *register["intergates"], *register["empirical_gates"]]


def _summary() -> str:
    return "\n".join(f"{header}\nfinite local observation" for header in FOUR_PART_SUMMARY_HEADERS)


def _receipt(candidate: str) -> bytes:
    digest = hashlib.sha256(candidate.encode("utf-8")).hexdigest()
    body = {
        "verdict": "ACCEPTED",
        "candidate_content_sha256": f"sha256:{digest}",
        "checker_id": "w015-retinue-checker",
    }
    return json.dumps(body, separators=(",", ":")).encode("utf-8")


def _ig10_payload(candidate: str) -> dict:
    return {
        "candidate_summary_text": _summary(),
        "checker_receipt_verdict": "ACCEPTED",
        "candidate_content": candidate,
        "checker_receipt_hex": _receipt(candidate).hex(),
    }


def _edge_cell(intergate_id: str) -> str:
    for line in INTEGRATION.read_text(encoding="utf-8").splitlines():
        if intergate_id not in line or "->" not in line:
            continue
        start = 0
        while True:
            open_tick = line.find("`", start)
            if open_tick < 0:
                break
            close_tick = line.find("`", open_tick + 1)
            if close_tick < 0:
                break
            cell = line[open_tick + 1 : close_tick]
            if "->" in cell:
                return cell
            start = close_tick + 1
    raise AssertionError(f"missing integration edge for {intergate_id}")


_GATE_BINARY: Path | None = None


def _gate_binary() -> Path:
    """Ask Cargo once per pytest session. Cargo decides whether to rebuild."""
    global _GATE_BINARY
    if _GATE_BINARY is not None:
        return _GATE_BINARY
    suffix = ".exe" if os.name == "nt" else ""
    exe = TARGET_DIR / "debug" / f"w015_gate_eval{suffix}"
    harness = MOSCOW / "tests" / "w015_intergate_harness" / "Cargo.toml"
    env = os.environ.copy()
    env["CARGO_TARGET_DIR"] = str(TARGET_DIR)
    subprocess.run(
        [
            "cargo",
            "build",
            "--locked",
            "--offline",
            "--manifest-path",
            str(harness),
            "-p",
            "w015_gate_eval",
            "--bin",
            "w015_gate_eval",
        ],
        check=True,
        env=env,
    )
    _GATE_BINARY = exe
    return exe


@pytest.fixture(scope="session", autouse=True)
def _w015_gate_session() -> Path:
    return _gate_binary()


class _KernelPort:
    """Carry gate_evaluate to the existing intergate kernel."""

    def invoke_runtime_with_file(self, action: str, payload: dict, *, file_action: str):
        if action != "woland_support" or file_action != "woland_support_file" or payload.get("operation") != "gate_evaluate":
            return Err(Refusal("INTERGATE_NATIVE_UNAVAILABLE", f"unexpected {action}", __name__))
        request = {
            "gate_id": payload["gate_id"],
            "payload": payload["payload"],
            "history_edges": payload["history_edges"],
        }
        completed = subprocess.run(
            [str(_gate_binary())],
            input=json.dumps(request),
            text=True,
            capture_output=True,
            check=False,
        )
        if completed.returncode != 0:
            detail = completed.stderr.strip() or completed.stdout.strip()
            return Err(Refusal("INTERGATE_NATIVE_UNAVAILABLE", detail, __name__))
        outcome = json.loads(completed.stdout)
        return Ok({"success": True, "result": {"refusal": None, "outcome": outcome}})


def _evaluator() -> IntergateEvaluator:
    specs = load_intergate_specs(
        GATES / "intergates",
        source_reader=FilesystemSourceFileReaderAdapter(),
    )
    return IntergateEvaluator(specs=specs, native_support=_KernelPort())


def test_t_w015_002_roster_and_gates_stay_authority_effect_none():
    retinue = yaml.safe_load((RETINUE / "wolands_retinue.yaml").read_text(encoding="utf-8"))
    names = [row["name"] for row in retinue["characters"]]
    assert len(names) == 22
    assert len(set(names)) == 22
    assert _none_effect(retinue["authority_effect_ceiling"])
    register = _load_register()
    rows = _gate_rows(register)
    assert len(rows) == 35
    assert _none_effect(register["authority_effect"])
    for row in rows:
        gate_file = GATES / row["file"]
        loaded = yaml.safe_load(gate_file.read_text(encoding="utf-8"))
        assert _none_effect(loaded.get("authority_effect")), gate_file.name


def test_t_w015_003_ig10_bezdomny_to_woland_matches_payload_contract():
    candidate = "bezdomny-to-woland"
    payload = _ig10_payload(candidate)
    assert validate_payload(IG10, payload) is None
    register = _load_register()
    edge = next(row for row in register["intergates"] if row["intergate_id"] == IG10)
    result = _evaluator().evaluate_transition(IG10, payload)
    assert result.status == "PASS", result
    assert result.refusal_code is None
    assert result.transition_from == edge["transition_from"] == "PFP-08-BEZDOMNY"
    assert result.transition_to == edge["transition_to"] == "PFP-13-WOLAND"


def test_t_w015_004_ig10_rejects_one_byte_candidate_edit():
    candidate = "bezdomny-to-woland"
    payload = _ig10_payload(candidate)
    edited = candidate[:-1] + ("x" if candidate[-1] != "x" else "y")
    assert len(edited.encode("utf-8")) == len(candidate.encode("utf-8"))
    payload["candidate_content"] = edited
    result = _evaluator().evaluate_transition(IG10, payload)
    assert result.status == "BLOCKED"
    assert result.refusal_code == "CHECKER_RECEIPT_CANDIDATE_MISMATCH"


def test_t_w015_005_ig10_rejects_omitted_receipt():
    payload = _ig10_payload("bezdomny-to-woland")
    del payload["checker_receipt_hex"]
    result = _evaluator().evaluate_transition(IG10, payload)
    assert result.status == "BLOCKED"
    assert result.refusal_code == "CHECKER_RECEIPT_REQUIRED"


def test_t_w015_006_ig10_rejects_pass_string_in_place_of_receipt():
    payload = _ig10_payload("bezdomny-to-woland")
    payload["checker_receipt_hex"] = b"PASS".hex()
    result = _evaluator().evaluate_transition(IG10, payload)
    assert result.status != "PASS"
    assert result.refusal_code == "CHECKER_RECEIPT_MALFORMED"


def test_t_w015_007_ig10_rejects_dropped_summary():
    payload = _ig10_payload("bezdomny-to-woland")
    del payload["candidate_summary_text"]
    defect = validate_payload(IG10, payload)
    assert defect is not None and "candidate_summary_text" in defect
    result = _evaluator().evaluate_transition(IG10, payload)
    assert result.status == "BLOCKED"
    assert result.refusal_code == "INTERGATE_PAYLOAD_INVALID"
    assert "candidate_summary_text" in result.diagnostics


@pytest.mark.parametrize(
    ("intergate_id", "edge"),
    (
        ("PFP-IG-07-MANUFACTURED-CONSENSUS", "PFP-06-MARGARITA->PFP-07-MASTER"),
        ("PFP-IG-08-QUARANTINE-RECOVERY", "PFP-11-STRAVINSKY->PFP-07-MASTER"),
    ),
)
def test_t_w015_008_master_tie_out_and_repeated_edge_does_not_descend(intergate_id, edge):
    recorded = _edge_cell(intergate_id)
    raw_left, raw_right = [part.strip() for part in recorded.split("->")]
    assert raw_right == RAW_MASTER
    assert f"{raw_left}->{raw_right}" == edge
    register = _load_register()
    master = next(row for row in register["primary_gates"] if row["gate_id"] == RESOLVED_MASTER)
    assert master["file"] == "07_the_master_manuscript_truth.yaml"
    assert RESOLVED_MASTER in INTEGRATION.read_text(encoding="utf-8")
    result = _evaluator().evaluate_transition(
        intergate_id,
        {"residual_descent_observed": False},
        history_edges=(edge, edge),
    )
    assert result.status == "DIVERTED", result
    assert result.refusal_code == "CURVATURE_OBSTRUCTION_DETECTED"
    assert result.transition_to == STRAVINSKY
    assert result.transition_to not in {RAW_MASTER, RESOLVED_MASTER}
    assert result.curvature_obstruction.detected is True
