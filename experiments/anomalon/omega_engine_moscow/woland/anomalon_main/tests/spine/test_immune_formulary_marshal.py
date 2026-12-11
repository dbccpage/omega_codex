"""The spine forwards a formulary path and digest. Python does not open the file.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
from pathlib import Path

from omega_engine_operations.domain.rop.result import Err, Refusal
from omega_engine_woland.domain.specialization import PortName
from omega_engine_woland.infrastructure import native_bout
from omega_engine_woland.infrastructure.native_bout import ImmuneFormularyRefV1
from omega_engine_woland.runtime import build_woland_spine
from omega_engine_woland.tests.spine.test_connection_matrix import _research_woland

REPO = Path(__file__).resolve().parents[3]


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _recording_host(seen: dict):
    class Host:
        def __init__(self, *, process_environ=None):
            seen["environ"] = process_environ

        def invoke_runtime(self, command, payload):
            seen["command"] = command
            seen["payload"] = payload
            return Err(Refusal("FIXTURE_SENTINEL", "recorded", "test"))

    return Host


def test_spine_passes_formulary_path_and_digest_to_native_payload(monkeypatch, tmp_path):
    seen: dict = {}
    monkeypatch.setattr(native_bout, "RustSymbolGameHost", _recording_host(seen))
    spec = tmp_path / "formulary.json"
    spec.write_bytes(b'{"schema":"omega.woland.immune-formulary.v1","entries":[]}')
    spine = build_woland_spine(
        repo_root=REPO,
        immune_formulary=ImmuneFormularyRefV1(spec, sha256_file(spec)),
    )
    _research_woland(spine=spine).run_bout(objective="o", task_key="immune-formulary")
    assert seen["payload"]["immune_formulary"] == {"path": str(spec), "sha256": sha256_file(spec)}


def test_spine_without_formulary_sends_no_key(monkeypatch):
    seen: dict = {}
    monkeypatch.setattr(native_bout, "RustSymbolGameHost", _recording_host(seen))
    spine = build_woland_spine(repo_root=REPO)
    _research_woland(spine=spine).run_bout(objective="o", task_key="immune-formulary-absent")
    assert "immune_formulary" not in seen["payload"]


def test_spine_drops_formulary_when_immune_port_is_unlicensed(monkeypatch, tmp_path):
    seen: dict = {}
    monkeypatch.setattr(native_bout, "RustSymbolGameHost", _recording_host(seen))
    spec = tmp_path / "formulary.json"
    spec.write_bytes(b'{"schema":"omega.woland.immune-formulary.v1","entries":[]}')
    spine = build_woland_spine(
        repo_root=REPO,
        immune_formulary=ImmuneFormularyRefV1(spec, sha256_file(spec)),
        disconnected_ports=frozenset({PortName.IMMUNE_ANTIBODIES}),
    )
    _research_woland(spine=spine).run_bout(objective="o", task_key="immune-formulary-unlicensed")
    assert "immune_formulary" not in seen["payload"]
