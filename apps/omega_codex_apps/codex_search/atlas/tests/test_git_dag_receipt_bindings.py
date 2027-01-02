"""Hostile controls retain valid byte hashes while changing receipt meaning."""

from __future__ import annotations

import json
import re
from copy import deepcopy
from pathlib import Path

import pytest

from omega_engine_applications.omega_codex_apps.codex_search.atlas.infrastructure.git_dag_projection import (
    GitDagProjection,
    _f2_manifest_paths,
    canonical_bytes,
    sha256,
)

CHECK = "code/rust/checks/checks_g09/tests/test_f2_fundamental_calculus.rs"
RECORDER = "code/rust/checks/checks_g07/gated_execution.rs"
CANONICAL = "dag/derivations/09_information/f2_fundamental_calculus/sources.json"
LEAN_RECEIPT = "dag/derivations/09_information/f2_fundamental_calculus/lean.json"
HELPER = "code/rust/checks/checks_g09/tests/support/current_custody.rs"
RECEIPT = "dag/receipts/current.json"
COMMIT = "a" * 40
NEXT_COMMIT = "b" * 40
ROOT = Path(__file__).resolve().parents[5]
# Take the expected manifest from the check consuming it, independently of the recorder.
(MANIFEST,) = re.findall(
    r'const REPLAY_MANIFEST: &str = "([^"]+)";', (ROOT / CHECK).read_text(encoding="utf-8")
)


@pytest.mark.parametrize(("binding", "arms", "directory", "expected"), [
    ("family", '"first" => "alpha",', "", {"first": "alpha.json"}),
    ("family", '"first" => "alpha",', "v2/", {"first": "v2/alpha.json"}),
    ("(edition, family)", '"first" => (11, "alpha"),\n"second" => (12, "beta"),', "v{edition}/",
     {"first": "v11/alpha.json", "second": "v12/beta.json"}),
])
def test_committed_manifest_formats(binding, arms, directory, expected):
    root = "dag/v2/receipts/f2_replay_sources/"
    declaration = (
        f"let {binding} = match check {{\n{arms}\n_ => return None,\n}};\n"
        f'Some(format!("{root}{directory}{{family}}.json"))'
    )
    assert _f2_manifest_paths(declaration) == {check: root + path for check, path in expected.items()}


class BoundFixture:
    def __init__(self) -> None:
        source = (ROOT / RECORDER).read_bytes()
        body = source.decode().split("pub fn bound_files(", 1)[1].split("pub fn expected_command", 1)[0]
        declared = re.search(r"for file in\s*\[(.*?)\]\s*\{", body, re.DOTALL)
        assert declared is not None
        wiring = set(re.findall(r'"([^"\\]+)"', declared[1]))
        assert len(wiring) == 11 and "code/rust/Cargo.lock" in wiring
        self.files = dict.fromkeys(wiring, b"tracked recorder support\n")
        self.files.update({RECORDER: source, CHECK: b"gated check\n", HELPER: b"raw byte checker\n",
                           "lean-toolchain": b"leanprover/lean4:v4.33.0\n", "lean4/Fixture.lean": b"theorem finite : True := trivial\n",
                           CANONICAL: b'{"preserved":true}', LEAN_RECEIPT: b'{"verified":true}'})
        manifest = {
            "inputs": [{"path": path, "sha256": sha256(self.files[path])}
                       for path in [CHECK, HELPER, "lean-toolchain", "lean4/Fixture.lean"]],
            "current_replay_sources": {"canonical_manifest_path": CANONICAL,
                                       "canonical_manifest_sha256": sha256(self.files[CANONICAL])},
        }
        self.files[MANIFEST] = canonical_bytes(manifest)
        self.receipt = {
            "schema": "omega_codex.gated_execution_receipt/2", "check": CHECK, "nodes": ["DER-9702"],
            "result": "PASS", "exit_code": 0, "tests_run": 5, "failures": 0, "errors": 0, "skipped": 0,
            "worktree_clean_for_bound_files": True, "commit": COMMIT,
            "lean_version": "Lean (version 4.33.0, test)", "rustc_version": "1.99.0",
            "command": ["cargo", "test", "--offline", "--manifest-path", "code/rust/checks/checks_g09/Cargo.toml",
                        "--test", "test_f2_fundamental_calculus", "--", "--nocapture", "--include-ignored"],
            "environment": {"OMEGA_TEST_LEAN_MUTATIONS": "1"},
            "bound_sha256": {path: sha256(raw) for path, raw in self.files.items()},
        }
        self.history = {COMMIT: deepcopy(self.files)}
        self.projection = object.__new__(GitDagProjection)
        p = self.projection
        p.moves = {}
        p._f2_specs = None
        p.recorded_gate_environments = {CHECK: {"OMEGA_TEST_LEAN_MUTATIONS": "1"}}
        p.nodes = {"DER-9702": {"id": "DER-9702", "artifacts": {
            "rust_checks": [CHECK], "lean_file": "lean4/Fixture.lean", "receipt_json": LEAN_RECEIPT,
        }}}
        p.read_count = p.max_read_bytes = 0
        p._read = self.files.__getitem__
        p.optional_json = lambda path: json.loads(self.files[path]) if path in self.files else None
        p.digest = lambda path: sha256(self.files[path])
        p.historical_digest = lambda revision, path: (
            sha256(self.history[revision][path]) if revision in self.history and path in self.history[revision] else None
        )

    def valid(self) -> bool:
        """Rehash the candidate receipt and locator on every call, including attacks."""
        self.files[RECEIPT] = canonical_bytes(self.receipt)
        self.projection.entries = {path: ("100644", "unused", len(raw)) for path, raw in self.files.items()}
        return self.projection.rust_receipt_matches("DER-9702", {
            "kind": "rust_check", "file": CHECK, "receipt_path": RECEIPT,
            "bound_sha256": sha256(self.files[RECEIPT]),
        })

    def commit_changed_manifest(self, value: dict) -> None:
        self.files[MANIFEST] = canonical_bytes(value)
        self.receipt["bound_sha256"][MANIFEST] = sha256(self.files[MANIFEST])
        self.receipt["commit"] = NEXT_COMMIT
        self.history[NEXT_COMMIT] = deepcopy(self.files)


@pytest.mark.parametrize("environment", [None, {}, {"OMEGA_TEST_LEAN_MUTATIONS": "0"},
                                         {"UNUSED_GATE": "1"}, {"OMEGA_TEST_LEAN_MUTATIONS": 1},
                                         {"OMEGA_TEST_LEAN_MUTATIONS": "1", "EXTRA_GATE": "1"}])
def test_disabled_missing_or_substituted_gate_cannot_claim_executed_mutations(environment: object) -> None:
    fixture = BoundFixture()
    assert fixture.valid()
    fixture.receipt["environment"] = environment
    assert not fixture.valid()


@pytest.mark.parametrize("missing", [MANIFEST, CANONICAL, HELPER, RECORDER, LEAN_RECEIPT, "code/rust/Cargo.lock"])
def test_complete_f2_binding_cannot_be_replaced_by_a_coherently_rehashed_subset(missing: str) -> None:
    fixture = BoundFixture()
    assert fixture.valid()
    del fixture.receipt["bound_sha256"][missing]
    assert not fixture.valid()


def test_check_plus_manifest_alone_does_not_imply_helper_and_recorder_scope() -> None:
    fixture = BoundFixture()
    assert fixture.valid()
    fixture.receipt["bound_sha256"] = {path: fixture.receipt["bound_sha256"][path] for path in [CHECK, MANIFEST]}
    assert not fixture.valid()


@pytest.mark.parametrize("change", ["wrong_input_digest", "duplicate_input", "wrong_canonical_digest", "non_object_input"])
def test_manifest_contract_is_checked_even_when_all_current_and_historical_hashes_are_rebuilt(change: str) -> None:
    fixture = BoundFixture()
    assert fixture.valid()
    manifest = json.loads(fixture.files[MANIFEST])
    if change == "wrong_input_digest":
        manifest["inputs"][0]["sha256"] = "0" * 64
    elif change == "duplicate_input":
        manifest["inputs"].append(deepcopy(manifest["inputs"][0]))
    elif change == "non_object_input":
        manifest["inputs"].append(None)
    else:
        manifest["current_replay_sources"]["canonical_manifest_sha256"] = "0" * 64
    fixture.commit_changed_manifest(manifest)
    assert not fixture.valid()


@pytest.mark.parametrize("source", [None, b"fn recorder_without_a_supported_f2_declaration() {}"])
def test_known_f2_check_cannot_downgrade_to_generic_binding_when_recorder_is_missing_or_unparseable(source: bytes | None) -> None:
    fixture = BoundFixture()
    assert fixture.valid()
    fixture.projection._f2_specs = None
    if source is None:
        del fixture.files[RECORDER]
        del fixture.receipt["bound_sha256"][RECORDER]
    else:
        fixture.files[RECORDER] = source
        fixture.receipt["bound_sha256"][RECORDER] = sha256(source)
        fixture.receipt["commit"] = NEXT_COMMIT
        fixture.history[NEXT_COMMIT] = deepcopy(fixture.files)
    assert not fixture.valid()


def test_expected_gates_come_from_native_audit_and_conflicts_are_not_silently_merged() -> None:
    fixture = BoundFixture()
    native = [{"facets": {"mechanization": {"gated_checks": [
        {"check": CHECK, "gate_env": ["OMEGA_TEST_LEAN_MUTATIONS"]},
    ]}}}]
    expected = fixture.projection._recorded_gate_environments(native)
    assert expected == {CHECK: {"OMEGA_TEST_LEAN_MUTATIONS": "1"}}
    native[0]["facets"]["mechanization"]["gated_checks"].append({"check": CHECK, "gate_env": ["OMEGA_TEST_OTHER"]})
    with pytest.raises(ValueError, match="conflicting gate environments"):
        fixture.projection._recorded_gate_environments(native)
