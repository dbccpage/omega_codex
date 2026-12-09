"""Regression checks for active-path repair without rewriting source statements."""

import pytest

from anomalon.omega_engine.operations.operations.dag.v2_tools.repair_evidence_paths import current_path, rewrite_artifact_paths


def _retry_fixture(root, *, missing_later=False):
    import hashlib
    import json
    import subprocess

    def put(relative, value):
        path = root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(value, indent=2) + "\n", encoding="utf-8")

    directories = root / "code/rust/math/directory_moves.tsv"
    directories.parent.mkdir(parents=True)
    directories.write_text("previous_directory\tcurrent_directory\nold\tcurrent\n", encoding="utf-8")
    (root / "current").mkdir()
    (root / "current/a.txt").write_bytes(b"changed A source\n")
    if not missing_later:
        (root / "current/b.txt").write_bytes(b"changed B source\n")
    graph = {"nodes": [{"id": f"DER-{letter.upper()}", "artifacts": {"doc_refs": [f"old/{letter}.txt"]}} for letter in "ab"]}
    put("dag/derivation_dag.json", graph)
    put("dag/build_dag_inputs.json", {"artifacts": ["old/a.txt", "old/b.txt"]})
    for letter in "ab":
        statement = f"The {letter} claim remains unchanged."
        put(f"dag/v2/nodes/test/DER-{letter.upper()}.json", {
            "id": f"DER-{letter.upper()}", "statement": statement,
            "statement_sha256": hashlib.sha256(statement.encode()).hexdigest(),
            "artifacts": [{"kind": "local_disk", "path": f"old/{letter}.txt", "content_sha256": hashlib.sha256(f"original {letter}".encode()).hexdigest()}],
            "gate_status": "APPROVED", "revision": 1,
        })
    put("dag/v2/manifest.json", {"snapshot_seq": 7, "migrated_from_v1_sha256": hashlib.sha256((root / "dag/derivation_dag.json").read_bytes()).hexdigest()})
    (root / "dag/v2/receipts").mkdir()
    subprocess.run(["git", "init", "-q", str(root)], check=True)
    subprocess.run(["git", "-C", str(root), "add", "--", "dag", "code/rust/math/directory_moves.tsv", "current"], check=True)
    subprocess.run(["git", "-C", str(root), "-c", "user.name=Fixture", "-c", "user.email=fixture@example.invalid",
                    "commit", "--no-gpg-sign", "-qm", "Original repair inputs"], check=True)
    paths = ["dag/derivation_dag.json", "dag/build_dag_inputs.json", "dag/v2/manifest.json",
             "dag/v2/nodes/test/DER-A.json", "dag/v2/nodes/test/DER-B.json"]
    return {relative: (root / relative).read_bytes() for relative in paths}


def test_missing_later_destination_leaves_every_live_repair_output_untouched(tmp_path, monkeypatch):
    import sys

    from anomalon.omega_engine.operations.operations.dag.v2_tools import repair_evidence_paths as repair

    original = _retry_fixture(tmp_path, missing_later=True)
    monkeypatch.setattr(repair, "ROOT", tmp_path)
    monkeypatch.setattr(sys, "argv", ["repair_evidence_paths", "--apply"])
    with pytest.raises(ValueError, match="DER-B: unresolved"):
        repair.main()
    assert {relative: (tmp_path / relative).read_bytes() for relative in original} == original
    assert not (tmp_path / repair.RECORD).exists()


def test_retry_after_later_destination_is_fixed_keeps_all_original_bindings(tmp_path):
    import hashlib

    from anomalon.omega_engine.operations.operations.dag.v2_tools import repair_evidence_paths as repair

    _retry_fixture(tmp_path, missing_later=True)
    with pytest.raises(ValueError, match="DER-B: unresolved"):
        repair.repair(tmp_path)
    (tmp_path / "current/b.txt").write_bytes(b"changed B source\n")
    record = repair.repair(tmp_path)
    assert {(entry["node_id"], entry["previous_path"], entry["previous_sha256"]) for entry in record["entries"]} == {
        (f"DER-{letter.upper()}", f"old/{letter}.txt", hashlib.sha256(f"original {letter}".encode()).hexdigest()) for letter in "ab"
    }
    assert repair.check(tmp_path) == record


def test_interrupted_partial_application_resumes_the_prepared_original_ledger(tmp_path, monkeypatch):
    import hashlib
    import json

    from anomalon.omega_engine.operations.operations.dag.v2_tools import repair_evidence_paths as repair

    _retry_fixture(tmp_path)
    install = repair._install_payload

    def interrupt_after_first_node(target, raw, staging):
        install(target, raw, staging)
        if target.name == "DER-A.json":
            raise KeyboardInterrupt("simulated interruption after applying DER-A")

    with monkeypatch.context() as injected:
        injected.setattr(repair, "_install_payload", interrupt_after_first_node)
        with pytest.raises(KeyboardInterrupt, match="DER-A"):
            repair.repair(tmp_path)
    assert json.loads((tmp_path / "dag/v2/nodes/test/DER-A.json").read_text())["revision"] == 2
    assert json.loads((tmp_path / "dag/v2/nodes/test/DER-B.json").read_text())["revision"] == 1
    assert not (tmp_path / repair.RECORD).exists()
    record = repair.repair(tmp_path)
    assert record["changed_nodes"] == ["DER-A", "DER-B"]
    assert len(record["entries"]) == 2
    for entry in record["entries"]:
        letter = entry["node_id"][-1].lower()
        assert entry["previous_path"] == f"old/{letter}.txt"
        assert entry["previous_sha256"] == hashlib.sha256(f"original {letter}".encode()).hexdigest()
    assert json.loads((tmp_path / "dag/v2/manifest.json").read_text())["snapshot_seq"] == 8
    assert repair.check(tmp_path) == record
    recorded_bytes = (tmp_path / repair.RECORD).read_bytes()
    with pytest.raises(ValueError, match="Repair already recorded"):
        repair.repair(tmp_path)
    assert (tmp_path / repair.RECORD).read_bytes() == recorded_bytes


def test_versioned_receipt_ledgers_are_preserved_and_duplicate_current_bindings_refuse(tmp_path):
    import copy
    import json

    from anomalon.omega_engine.operations.operations.dag.v2_tools.repair_evidence_paths import _receipt_updates

    directory = tmp_path / "dag/v2/receipts"
    directory.mkdir(parents=True)
    old = {"node_id": "DER-A", "artifact_index": 0, "previous_receipt_path": "original.json",
           "previous_receipt_sha256": "a" * 64, "current_receipt_path": "current/v2/a.json",
           "current_receipt_sha256": "b" * 64}
    new = {**old, "current_receipt_path": "current/v3/a.json", "current_receipt_sha256": "c" * 64,
           "superseded_receipt_path": old["current_receipt_path"]}
    base = directory / "receipt_binding_updates.json"
    versioned = directory / "receipt_binding_updates_v2.json"
    base.write_text(json.dumps({"schema_version": "omega_codex.receipt_binding_updates/1", "updates": [old]}), encoding="utf-8")
    original_bytes = base.read_bytes()
    versioned.write_text(json.dumps({"schema_version": "omega_codex.receipt_binding_updates/1", "updates": [new]}), encoding="utf-8")
    (directory / "receipt_binding_updates_backup.json").write_text("not a ledger", encoding="utf-8")
    assert _receipt_updates(tmp_path) == [old, new]
    assert base.read_bytes() == original_bytes
    duplicate = directory / "receipt_binding_updates_v3.json"
    duplicate.write_text(json.dumps({"schema_version": "omega_codex.receipt_binding_updates/1", "updates": [copy.deepcopy(new)]}), encoding="utf-8")
    with pytest.raises(ValueError, match="Duplicate current receipt replacement"):
        _receipt_updates(tmp_path)
    conflicting = {**new, "node_id": "DER-B", "current_receipt_sha256": "d" * 64}
    duplicate.write_text(json.dumps({"schema_version": "omega_codex.receipt_binding_updates/1", "updates": [conflicting]}), encoding="utf-8")
    with pytest.raises(ValueError, match="Ambiguous current receipt path"):
        _receipt_updates(tmp_path)


def test_known_preimage_reversion_cannot_publish_a_completed_repair_ledger(tmp_path, monkeypatch):
    import hashlib

    from anomalon.omega_engine.operations.operations.dag.v2_tools import repair_evidence_paths as repair

    before = _retry_fixture(tmp_path)
    install = repair._install_payload

    def revert_first_node_during_second_install(target, raw, staging):
        install(target, raw, staging)
        if target.name == "DER-B.json":
            (tmp_path / "dag/v2/nodes/test/DER-A.json").write_bytes(before["dag/v2/nodes/test/DER-A.json"])

    with monkeypatch.context() as injected:
        injected.setattr(repair, "_install_payload", revert_first_node_during_second_install)
        with pytest.raises(ValueError, match="not fully applied: dag/v2/nodes/test/DER-A.json"):
            repair.repair(tmp_path)
    assert not (tmp_path / repair.RECORD).exists()
    record = repair.repair(tmp_path)
    assert len(record["entries"]) == 2
    assert record["entries"][0]["previous_sha256"] == hashlib.sha256(b"original a").hexdigest()
    assert repair.check(tmp_path) == record


def test_corrupted_prepared_payload_refuses_before_retry_changes_live_files(tmp_path, monkeypatch):
    import json

    from anomalon.omega_engine.operations.operations.dag.v2_tools import repair_evidence_paths as repair

    _retry_fixture(tmp_path)
    install = repair._install_payload

    def interrupt(target, raw, staging):
        install(target, raw, staging)
        raise KeyboardInterrupt("interrupted")

    with monkeypatch.context() as injected:
        injected.setattr(repair, "_install_payload", interrupt)
        with pytest.raises(KeyboardInterrupt):
            repair.repair(tmp_path)
    staging = tmp_path / repair.JOURNAL_DIRECTORY
    journal = json.loads((staging / "journal.json").read_text())
    last = len(journal["writes"]) - 1
    (staging / f"{last:06d}.after").write_bytes(b"corrupted planned record")
    live = {row["path"]: (tmp_path / row["path"]).read_bytes() if (tmp_path / row["path"]).is_file() else None for row in journal["writes"]}
    with pytest.raises(ValueError, match="Repair recovery payload differs"):
        repair.repair(tmp_path)
    assert {path: (tmp_path / path).read_bytes() if (tmp_path / path).is_file() else None for path in live} == live


def test_file_relocation_can_end_in_a_moved_directory():
    from anomalon.omega_engine.operations.operations.dag.v2_tools.repair_evidence_paths import current_path

    moves = {"old.rs": "code/rust/spine/t.rs", "code/rust/spine/": "code/rust/math/information_theory/"}
    assert current_path("old.rs", moves) == "code/rust/math/information_theory/t.rs"
    assert current_path("code/rust/spine_extra/t.rs", moves) == "code/rust/spine_extra/t.rs"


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

    from anomalon.omega_engine.operations.operations.dag.v2_tools.repair_evidence_paths import digest, verify_receipt_update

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


@pytest.mark.parametrize(("change", "error"), [
    ("none", None),
    ("predecessor", "Raw source predecessor differs"),
    ("successor", "Raw source successor differs"),
    ("file_bytes", "Evidence binding differs"),
    ("promote", "review status differs"),
    ("receipt", "identity or review status differs"),
    ("target", "identity or review status differs"),
    ("duplicate", "Duplicate raw source binding"),
    ("extra_slot", "missing historical entries"),
    ("duplicate_edition", "Duplicate raw source binding"),
    ("later_edition", None),
    ("missing_record", "Missing unique receipt replacement"),
])
@pytest.mark.parametrize("kind", ["rust_check", "local_disk"])
def test_raw_source_binding_transition(tmp_path, change, error, kind):
    import hashlib

    from anomalon.omega_engine.operations.operations.dag.v2_tools import repair_evidence_paths as repair

    file = "code/rust/wrapper.rs"
    wrapper = tmp_path / file
    wrapper.parent.mkdir(parents=True)
    wrapper.write_bytes(b"// moved module path\n")
    old = hashlib.sha256(b"// original module path\n").hexdigest()
    new = hashlib.sha256(wrapper.read_bytes()).hexdigest()
    slot = {"node_id": "DER-T", "artifact_index": 0}
    artifact = {"kind": "rust_check", "role": "rust_check", "file": file,
                "crate": "integration_tests", "target": "test:wrapper", "bound_sha256": new}
    node = {"id": "DER-T", "gate_status": "LEGACY_UNATTESTED", "statement": "",
            "statement_sha256": hashlib.sha256(b"").hexdigest(), "artifacts": [artifact]}
    entry = {**slot, "kind": "rust_check", "current_path": file, "hash_path": file,
             "hash_field": "bound_sha256", "current_sha256": old,
             "review_status": "SOURCE_CHANGED_RE_REVIEW_REQUIRED"}
    source = {"file": file, "crate": artifact["crate"], "target": artifact["target"],
              "previous_sha256": old, "current_sha256": new, "bindings": [slot]}
    if kind == "local_disk":
        node["artifacts"][0] = artifact = {"kind": kind, "role": "tfq_primary_rust_module",
                                           "path": file, "content_sha256": new}
        entry.update(kind=kind, hash_field="content_sha256")
        source.pop("crate")
        source.pop("target")
        source["kind"] = kind
    if change == "predecessor":
        source["previous_sha256"] = "0" * 64
    elif change == "successor":
        source["current_sha256"] = "0" * 64
    elif change == "file_bytes":
        wrapper.write_bytes(b"unrecorded change")
    elif change == "promote":
        node["gate_status"] = "APPROVED"
    elif change == "receipt":
        artifact["receipt_path"] = file
    elif change == "target":
        if kind == "local_disk":
            artifact["role"] = "document_reference"
        else:
            artifact["target"] = "test:other"
    elif change == "duplicate":
        source["bindings"].append(slot.copy())
    elif change == "extra_slot":
        source["bindings"].append({"node_id": "DER-OTHER", "artifact_index": 0})

    node_path = tmp_path / "dag/v2/nodes/01/der-t.json"
    node_path.parent.mkdir(parents=True)
    repair.write(node_path, node)
    (tmp_path / repair.RECORD).parent.mkdir()
    repair.write(tmp_path / repair.RECORD, {"entries": [entry]})
    if change != "missing_record":
        repair.write(tmp_path / repair.SOURCE_UPDATES, {
            "schema_version": "omega_codex.raw_source_binding_updates/1",
            "authority_effect": "None", "preserved_gate_status": "LEGACY_UNATTESTED",
            "sources": [source],
        })
    first = tmp_path / repair.SOURCE_UPDATES
    second = first.with_name("raw_source_binding_updates_v2.json")
    if change == "duplicate_edition":
        second.write_bytes(first.read_bytes())
    elif change == "later_edition":
        first.rename(second)
    if error:
        with pytest.raises(ValueError, match=error):
            repair.check(tmp_path)
    else:
        assert repair.check(tmp_path)["entries"] == [entry]


def test_historical_lean_binding_reads_the_registered_file(tmp_path):
    from anomalon.omega_engine.operations.operations.dag.v2_tools import repair_evidence_paths as repair

    old = "lean4/Example.lean"
    current = "fm/lean/Math/Example.lean"
    source = tmp_path / current
    source.parent.mkdir(parents=True)
    source.write_bytes(b"def x := 1\n")
    node = {"id": "DER-T", "statement": "", "statement_sha256": repair._sha(b""),
            "artifacts": [{"kind": "lean_decl", "file": old, "source_sha256": repair._sha(source.read_bytes())}]}
    node_file = tmp_path / "dag/v2/nodes/01/der-t.json"
    node_file.parent.mkdir(parents=True)
    repair.write(node_file, node)
    record = tmp_path / repair.RECORD
    record.parent.mkdir()
    repair.write(record, {"entries": []})
    registry = tmp_path / "dag/derivations/lean_receipt_relocations.json"
    registry.parent.mkdir()
    repair.write(registry, {old: current})
    assert repair.check(tmp_path)["entries"] == []

    # A matching stale copy must not hide drift in the registered implementation.
    stale = tmp_path / old
    stale.parent.mkdir()
    stale.write_bytes(source.read_bytes())
    source.write_bytes(b"def x := 2\n")
    with pytest.raises(ValueError, match="Evidence binding differs"):
        repair.check(tmp_path)
    repair.write(registry, {old: "../outside.lean"})
    with pytest.raises(ValueError, match="Invalid repair path"):
        repair.check(tmp_path)
