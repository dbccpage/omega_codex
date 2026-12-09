"""Independent Git populations and native-output binding falsifiers."""

from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import subprocess

import pytest

from anomalon.omega_engine.operations.use_cases.verification import omega_rust_binding_audit as audit

SOURCE = "omega_engine/crates_rs/omega_fixture/src/lib.rs"
EXTERNAL = "external/unbound.rs"
DOCUMENT = audit.GOVERNANCE + "fixture/source.contract.yaml"
OTHER = audit.GOVERNANCE + "fixture/packet.contract.yaml"
BINDINGS = audit.GOVERNANCE + "fixture/reviewed.json"
RAW_SOURCE = b"pub fn value() -> u8 { 7 }\n"
RAW_DOCUMENT = b"schema_version: omega.file_contract.v1\ncontract_id: urn:test:v1\ncrate: omega_fixture\nfile: crates_rs/omega_fixture/src/lib.rs\nrole: fixture\nstatus: active\nauthority_effect: none\nrequired_tests: [returns_seven]\n"


def _git(root, *args, raw=None):
    return subprocess.run(["git", *args], cwd=root, input=raw, capture_output=True, check=True).stdout


def _commit_files(root, files, modes=None):
    modes = modes or {}
    root.mkdir(exist_ok=True)
    if not (root / ".git").exists():
        _git(root, "init", "--initial-branch=main")
    nested = {}
    for path, raw in files.items():
        oid = _git(root, "hash-object", "-w", "--stdin", raw=raw).strip()
        current = nested
        for part in path.split("/")[:-1]:
            current = current.setdefault(part, {})
        current[path.split("/")[-1]] = (modes.get(path, "100644").encode() + b" blob " + oid)

    def tree(items):
        rows = []
        for name, value in sorted(items.items()):
            metadata = b"040000 tree " + tree(value) if isinstance(value, dict) else value
            rows.append(metadata + b"\t" + name.encode() + b"\0")
        return _git(root, "mktree", "-z", raw=b"".join(rows)).strip()

    commit = _git(root, "-c", "user.name=Binding fixture", "-c", "user.email=fixture@example.invalid",
                  "-c", "commit.gpgsign=false", "commit-tree", tree(nested).decode(), raw=b"fixture\n").decode().strip()
    _git(root, "update-ref", "HEAD", commit)
    return commit


@pytest.fixture
def git_fixture(tmp_path):
    files = {
        SOURCE: RAW_SOURCE, EXTERNAL: b"pub fn external() {}\n", DOCUMENT: RAW_DOCUMENT,
        OTHER: b"schema_version: omega.contract.v2\ncontract_id: urn:test:packet:v2\n",
        "omega_engine/crates_rs/omega_fixture/Cargo.toml": b'[package]\nname = "omega_fixture"\nversion = "0.1.0"\n',
        BINDINGS: audit.canonical_bytes([{
            "document": DOCUMENT, "contract_id": "urn:test:v1", "source": SOURCE,
            "declared_file": "crates_rs/omega_fixture/src/lib.rs", "owner": "omega_fixture",
            "document_sha256": audit.sha256(RAW_DOCUMENT), "source_sha256": audit.sha256(RAW_SOURCE),
        }]),
    }
    root = tmp_path / "repo"
    return root, _commit_files(root, files), files


def test_complete_population_is_not_inferred_from_reviewed_rows(git_fixture):
    root, commit, files = git_fixture
    inventory, raw = audit.prepare_input(root, commit, BINDINGS)
    request = json.loads(raw)
    assert {row["path"] for row in request["sources"]} == {SOURCE, EXTERNAL}
    assert {row["path"] for row in inventory["governance_documents"]} == {DOCUMENT, OTHER}
    assert [row["path"] for row in request["documents"]] == [DOCUMENT]
    assert len(request["bindings"]) == 1
    assert inventory["counts"] == {"rust_sources": 2, "governance_yaml": 2, "native_documents": 1, "bindings": 1}
    assert inventory["input_sha256"] == hashlib.sha256(raw).hexdigest()
    assert inventory["source_tree"] == _git(root, "rev-parse", f"{commit}^{{tree}}").decode().strip()
    for row in [*inventory["sources"], *inventory["governance_documents"]]:
        assert row["sha256"] == hashlib.sha256(files[row["path"]]).hexdigest()
        assert row["blob_oid"] == _git(root, "hash-object", "--stdin", raw=files[row["path"]]).decode().strip()
    assert request["sources"][0]["owner"] == ""
    assert request["sources"][1]["owner"] == "omega_fixture"


def test_dirty_and_untracked_checkout_contents_cannot_change_git_inputs(git_fixture):
    root, commit, _ = git_fixture
    original = audit.prepare_input(root, commit, BINDINGS)
    path = root / SOURCE
    path.parent.mkdir(parents=True)
    path.write_bytes(b"not the committed bytes")
    (root / "untracked.rs").write_bytes(b"not part of the committed population")
    assert audit.prepare_input(root, commit, BINDINGS) == original


def test_nul_tree_enumeration_retains_windows_uncheckoutable_names(git_fixture):
    root, _, files = git_fixture
    path = "external/tab\tnewline\n.rs"
    files[path] = b"pub fn unusual() {}"
    commit = _commit_files(root, files)
    inventory, raw = audit.prepare_input(root, commit, BINDINGS)
    assert {row["path"] for row in inventory["sources"]} == {SOURCE, EXTERNAL, path}
    assert any(row["path"] == path for row in json.loads(raw)["sources"])


@pytest.mark.parametrize("removed", ["rust", "governance", "bindings"])
def test_missing_scope_is_not_a_smaller_success(git_fixture, removed):
    root, _, files = git_fixture
    if removed == "rust":
        files = {key: value for key, value in files.items() if not key.endswith(".rs")}
    elif removed == "governance":
        files = {key: value for key, value in files.items() if not key.endswith(".yaml")}
    else:
        del files[BINDINGS]
    commit = _commit_files(root, files)
    expected = "BINDINGS_MANIFEST_MISSING" if removed == "bindings" else "EMPTY_RUST_OR_GOVERNANCE_SCOPE"
    with pytest.raises(audit.BindingAuditError, match=expected):
        audit.prepare_input(root, commit, BINDINGS)


@pytest.mark.parametrize("revision", ["HEAD", "main", "abc123", "-x"])
def test_symbolic_or_abbreviated_source_is_refused(git_fixture, revision):
    with pytest.raises(audit.BindingAuditError, match="EXACT_SOURCE_COMMIT_REQUIRED"):
        audit.prepare_input(git_fixture[0], revision, BINDINGS)


def test_symlink_source_is_not_followed(git_fixture):
    root, _, files = git_fixture
    files[EXTERNAL] = b"../../outside.rs"
    commit = _commit_files(root, files, {EXTERNAL: "120000"})
    with pytest.raises(audit.BindingAuditError, match="REGULAR_GIT_BLOB_REQUIRED"):
        audit.prepare_input(root, commit, BINDINGS)


@pytest.mark.parametrize("raw,code", [(b"schema_version: [broken", "DOCUMENT_PARSE_REFUSED"),
                                     (b"schema_version: omega.file_contract.v99", "OPERATIONAL_SCHEMA_UNSUPPORTED"),
                                     (b"schema_version: omega.contract.v99", "OPERATIONAL_SCHEMA_UNSUPPORTED")])
def test_malformed_and_unknown_operational_documents_remain_named(git_fixture, raw, code):
    root, _, files = git_fixture
    files[OTHER] = raw
    commit = _commit_files(root, files)
    inventory, _ = audit.prepare_input(root, commit, BINDINGS)
    assert any(row["path"] == OTHER and row["code"] == code for row in inventory["selection_findings"])
    assert {row["path"] for row in inventory["governance_documents"]} == {DOCUMENT, OTHER}


def _native_observation(inventory):
    def records(rows, binding_key):
        return [{"input_index": index, "path": row["path"], "byte_count": row["bytes"],
                 "observed_sha256": row["sha256"], "reviewed_binding_count": sum(
                     binding[binding_key] == row["path"] for binding in inventory["reviewed_bindings"])}
                for index, row in enumerate(rows)]
    return {
        "schema_version": "omega.source-binding.command-outcome.v1", "authority_effect": "None",
        "input_sha256": inventory["input_sha256"], "static_bindings_complete": False,
        "audit": {"schema": "omega.static-source-binding-audit.v1",
                  "scope": "CALLER_SUPPLIED_RUST_SOURCE_INVENTORY",
                  "authority_effect": "None", "supplied_sources": 2, "supplied_documents": 1,
                  "supplied_bindings": 1, "sources": records(inventory["sources"], "source"),
                  "documents": records([row for row in inventory["governance_documents"] if row["binding_selection"] == "SUPPLIED_TO_NATIVE"], "document"),
                  "findings": [{"code": "UNBOUND_SOURCE", "path": EXTERNAL, "detail": "unbound"}],
                  "checked_bindings": [], "behavioral_validation": "NOT_PERFORMED",
                  "execution_obligations": [{"document_index": 0, "document": DOCUMENT,
                                             "test": "returns_seven", "state": "EXECUTION_EVIDENCE_NOT_SUPPLIED"}],
                  "relationship_validation": "NOT_PERFORMED"},
    }


def test_authentic_incomplete_audit_is_valid_transport_not_static_success(git_fixture):
    inventory, raw = audit.prepare_input(git_fixture[0], git_fixture[1], BINDINGS)
    expected = _native_observation(inventory)
    assert audit.validate_native_output(inventory, raw, audit.canonical_bytes(expected), 1) == expected


@pytest.mark.parametrize("attack,code", [
    ("digest", "NATIVE_OUTPUT_BINDING_REFUSED"), ("omit_source", "NATIVE_POPULATION_MISMATCH"),
    ("wrong_hash", "NATIVE_ACCOUNTING_MISMATCH"), ("wrong_exit", "NATIVE_EXIT_VERDICT_MISMATCH"),
    ("claim_behavior", "NATIVE_SCOPE_OVERCLAIM"), ("empty_complete", "NATIVE_COVERAGE_VERDICT_MISMATCH"),
])
def test_native_receipt_binding_falsifiers(git_fixture, attack, code):
    inventory, raw = audit.prepare_input(git_fixture[0], git_fixture[1], BINDINGS)
    result = copy.deepcopy(_native_observation(inventory))
    exit_code = 1
    if attack == "digest":
        result["input_sha256"] = "0" * 64
    elif attack == "omit_source":
        result["audit"]["sources"].pop()
    elif attack == "wrong_hash":
        result["audit"]["sources"][0]["observed_sha256"] = "0" * 64
    elif attack == "wrong_exit":
        exit_code = 0
    elif attack == "claim_behavior":
        result["audit"]["behavioral_validation"] = "ALL_TESTS_PASSED"
    else:
        result["static_bindings_complete"] = True
        result["audit"]["findings"] = []
        exit_code = 0
    with pytest.raises(audit.BindingAuditError, match=code):
        audit.validate_native_output(inventory, raw, audit.canonical_bytes(result), exit_code)


@pytest.mark.parametrize("attack,code", [
    ("remove", "NATIVE_EXECUTION_OBLIGATION_POPULATION_MISMATCH"),
    ("erase", "NATIVE_AUDIT_SCHEMA_REFUSED"),
    ("null", "NATIVE_EXECUTION_OBLIGATIONS_REQUIRED"),
    ("claim_pass", "NATIVE_EXECUTION_OBLIGATION_REFUSED"),
    ("wrong_document", "NATIVE_EXECUTION_OBLIGATION_REFUSED"),
    ("boolean_index", "NATIVE_EXECUTION_OBLIGATION_REFUSED"),
    ("duplicate", "NATIVE_EXECUTION_OBLIGATION_POPULATION_MISMATCH"),
])
def test_unexecuted_obligations_cannot_disappear_or_be_promoted(git_fixture, attack, code):
    inventory, raw = audit.prepare_input(git_fixture[0], git_fixture[1], BINDINGS)
    result = _native_observation(inventory)
    obligations = result["audit"]["execution_obligations"]
    if attack == "remove":
        obligations.clear()
    elif attack == "erase":
        del result["audit"]["execution_obligations"]
    elif attack == "null":
        result["audit"]["execution_obligations"] = None
    elif attack == "claim_pass":
        obligations[0]["state"] = "PASSED"
    elif attack == "wrong_document":
        obligations[0]["document"] = OTHER
    elif attack == "boolean_index":
        obligations[0]["document_index"] = False
    else:
        obligations.append(copy.deepcopy(obligations[0]))
    with pytest.raises(audit.BindingAuditError, match=code):
        audit.validate_native_output(inventory, raw, audit.canonical_bytes(result), 1)


@pytest.mark.parametrize("replacement", [[None], [{}], [{"source": SOURCE}], {"bindings": []}])
def test_malformed_reviewed_rows_have_named_refusals(git_fixture, replacement):
    root, _, files = git_fixture
    files[BINDINGS] = audit.canonical_bytes(replacement)
    commit = _commit_files(root, files)
    with pytest.raises(audit.BindingAuditError, match="REVIEWED_BINDING_SHAPE_REFUSED|BINDINGS_ARRAY_REQUIRED"):
        audit.prepare_input(root, commit, BINDINGS)


@pytest.mark.parametrize("field,value,code", [
    ("checked_bindings", [None], "NATIVE_CHECKED_BINDING_SHAPE_REFUSED"),
    ("findings", ["passed"], "NATIVE_FINDING_SHAPE_REFUSED"),
    ("supplied_bindings", True, "NATIVE_DECLARED_COUNTS_MISMATCH"),
    ("scope", "ENTIRE_CAMPAIGN", "NATIVE_AUDIT_SCHEMA_REFUSED"),
])
def test_malformed_native_fields_do_not_crash_or_coerce(git_fixture, field, value, code):
    inventory, raw = audit.prepare_input(git_fixture[0], git_fixture[1], BINDINGS)
    result = _native_observation(inventory)
    result["audit"][field] = value
    with pytest.raises(audit.BindingAuditError, match=code):
        audit.validate_native_output(inventory, raw, audit.canonical_bytes(result), 1)


def test_binary_digest_failure_precedes_population_read(git_fixture, tmp_path, monkeypatch):
    native = tmp_path / "untrusted.exe"
    native.write_bytes(b"never executed")
    def forbidden(*args, **kwargs):
        pytest.fail("wrong binary must refuse before inventory or dispatch")
    monkeypatch.setattr(audit, "prepare_input", forbidden)
    with pytest.raises(audit.BindingAuditError, match="NATIVE_BINARY_DIGEST_MISMATCH"):
        audit.run(git_fixture[0], git_fixture[1], BINDINGS, native, "0" * 64, tmp_path / "receipt")


@pytest.mark.parametrize("failure", ["timeout", "unavailable", "tamper"])
def test_producer_failure_retains_raw_outputs_and_never_passes(git_fixture, tmp_path, monkeypatch, failure):
    root, commit, _ = git_fixture
    native = tmp_path / "fixture.exe"
    native.write_bytes(b"fixture process double, not a real native verification")
    original_run = subprocess.run
    def invoke(argv, *args, **kwargs):
        if argv[0] != str(native.resolve()):
            return original_run(argv, *args, **kwargs)
        if failure == "timeout":
            raise subprocess.TimeoutExpired(argv, 300, output=b"partial output", stderr=b"partial error")
        if failure == "unavailable":
            raise OSError("fixture process unavailable")
        native.write_bytes(b"tampered")
        inventory, _ = audit.prepare_input(root, commit, BINDINGS)
        return subprocess.CompletedProcess(argv, 1, audit.canonical_bytes(_native_observation(inventory)), b"")
    monkeypatch.setattr(subprocess, "run", invoke)
    destination = tmp_path / "external-receipt"
    assert audit.run(root, commit, BINDINGS, native, audit.sha256(native.read_bytes()), destination) == 2
    receipt = json.loads((destination / "receipt.json").read_bytes())
    assert receipt["status"] == "INTEGRITY_REFUSED"
    assert receipt["stdout_sha256"] == audit.sha256((destination / "native.stdout.log").read_bytes())
    assert receipt["stderr_sha256"] == audit.sha256((destination / "native.stderr.log").read_bytes())
    if failure == "timeout":
        assert receipt["producer_failure"] == "TIMEOUT"
        assert (destination / "native.stdout.log").read_bytes() == b"partial output"
    elif failure == "unavailable":
        assert receipt["producer_failure"] == "PRODUCER_UNAVAILABLE"
    else:
        assert receipt["error"] == "NATIVE_BINARY_CHANGED_DURING_EXECUTION"
