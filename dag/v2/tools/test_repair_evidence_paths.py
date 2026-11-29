"""Regression checks for active-path repair without rewriting source statements."""

import pytest

from dag.v2.tools.repair_evidence_paths import current_path, rewrite_artifact_paths


def test_relocation_chain_reaches_current_path():
    moves = {"code/rust/old.rs": "code/rust/intermediate.rs", "code/rust/intermediate.rs": "code/rust/current.rs"}
    assert current_path("code/rust/old.rs", moves) == "code/rust/current.rs"
    assert current_path("lean4/Unchanged.lean", moves) == "lean4/Unchanged.lean"


def test_relocation_cycle_refuses():
    with pytest.raises(ValueError, match="Relocation cycle"):
        current_path("a", {"a": "b", "b": "a"})


def test_nested_artifacts_keep_diagnostic_symbol_and_note():
    original = {"rust_checks": ["code/rust/old.rs"], "rust_diagnostics": ["code/rust/old.rs::counterexample"], "note": "See code/rust/old.rs for its historical result"}
    changed = rewrite_artifact_paths(original, {"code/rust/old.rs": "code/rust/current.rs"})
    assert original["rust_checks"] == ["code/rust/old.rs"]
    assert changed == {"rust_checks": ["code/rust/current.rs"], "rust_diagnostics": ["code/rust/current.rs::counterexample"], "note": original["note"]}


def test_diagnostic_fragment_is_preserved():
    assert rewrite_artifact_paths("old.rs#theorem (counterexample)", {"old.rs": "new.rs"}) == "new.rs#theorem (counterexample)"


def test_receipt_replacement_requires_old_bytes_and_clean_complete_execution(tmp_path):
    import copy
    import hashlib
    import json

    from dag.v2.tools.repair_evidence_paths import digest, verify_receipt_update

    (tmp_path / "check.rs").write_bytes(b"// current check\n")
    (tmp_path / "another.rs").write_bytes(b"// other valid check\n")
    (tmp_path / "previous.json").write_bytes(b'{"historical": true}\n')
    previous_sha = hashlib.sha256((tmp_path / "previous.json").read_bytes()).hexdigest()
    source_sha = hashlib.sha256((tmp_path / "check.rs").read_bytes()).hexdigest()
    import subprocess

    subprocess.run(["git", "init", "-q", str(tmp_path)], check=True)
    subprocess.run(["git", "-C", str(tmp_path), "add", "--", "check.rs", "another.rs"], check=True)
    subprocess.run(["git", "-C", str(tmp_path), "-c", "user.name=Fixture",
                    "-c", "user.email=fixture@example.invalid", "commit",
                    "--no-gpg-sign", "-qm", "Record fixture source"], check=True)
    commit = subprocess.check_output(["git", "-C", str(tmp_path), "rev-parse", "HEAD"], text=True).strip()
    candidate = {
        "schema": "omega_codex.gated_execution_receipt/2", "check": "check.rs", "nodes": ["DER-T"],
        "result": "PASS", "exit_code": 0, "tests_run": 2,
        "failures": 0, "errors": 0, "skipped": 0,
        "worktree_clean_for_bound_files": True,
        "bound_sha256": {"check.rs": source_sha}, "commit": commit,
    }
    entry = {"kind": "rust_check", "artifact_index": 0, "current_path": "check.rs",
             "hash_path": "previous.json", "current_sha256": previous_sha}
    node = {"id": "DER-T"}

    def validate(body, check_file="check.rs", replace_after_hash=False):
        (tmp_path / "current.json").write_text(json.dumps(body), encoding="utf-8")
        current_sha = hashlib.sha256((tmp_path / "current.json").read_bytes()).hexdigest()
        artifact = {"kind": "rust_check", "file": check_file,
                    "receipt_path": "current.json", "bound_sha256": current_sha}
        update = {"node_id": "DER-T", "artifact_index": 0,
                  "previous_receipt_path": "previous.json", "previous_receipt_sha256": previous_sha,
                  "current_receipt_path": "current.json", "current_receipt_sha256": current_sha}
        digest.cache_clear()
        if replace_after_hash:
            assert digest(tmp_path / "current.json") == current_sha
            (tmp_path / "current.json").write_text(json.dumps({**body, "recorded_at": "changed after hashing"}), encoding="utf-8")
        verify_receipt_update(tmp_path, node, artifact, entry, [update])

    validate(candidate)
    with pytest.raises(ValueError, match="Current receipt binding differs"):
        validate(candidate, replace_after_hash=True)
    for field, value, error in [
        ("result", "FAIL", "did not pass"),
        ("skipped", 1, "has skipped"),
        ("tests_run", True, "no executed tests"),
        ("worktree_clean_for_bound_files", False, "clean source revision"),
        ("bound_sha256", {"check.rs": "a" * 64}, "execution source differs"),
        ("check", "another.rs", "another check"),
        ("nodes", ["DER-OTHER"], "does not cover"),
    ]:
        bad = copy.deepcopy(candidate)
        bad[field] = value
        with pytest.raises(ValueError, match=error):
            validate(bad)
    substitute = copy.deepcopy(candidate)
    substitute["check"] = "another.rs"
    substitute["bound_sha256"] = {"another.rs": hashlib.sha256((tmp_path / "another.rs").read_bytes()).hexdigest()}
    with pytest.raises(ValueError, match="original check identity"):
        validate(substitute, check_file="another.rs")
    (tmp_path / "check.rs").write_bytes(b"// uncommitted check\n")
    uncommitted = copy.deepcopy(candidate)
    uncommitted["bound_sha256"]["check.rs"] = hashlib.sha256((tmp_path / "check.rs").read_bytes()).hexdigest()
    with pytest.raises(ValueError, match="Replacement Git source differs"):
        validate(uncommitted)
    (tmp_path / "check.rs").write_bytes(b"// current check\n")
    (tmp_path / "previous.json").write_bytes(b"historical drift\n")
    with pytest.raises(ValueError, match="Historical receipt bytes differ"):
        validate(candidate)
