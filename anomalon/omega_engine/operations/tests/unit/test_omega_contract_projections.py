"""Projection integrity is distinct from operational-contract acceptance."""

from __future__ import annotations

from copy import deepcopy
import hashlib
import json
from pathlib import Path
import subprocess

import pytest

from anomalon.omega_engine.operations.use_cases.verification import omega_contract_projections as gate


RAW = b"schema_version: omega.contract.v1\ncontract_id: urn:test:projection:v1\n"
SOURCE = gate.GOVERNANCE + "contract_governance/projection.contract.yaml"
TARGET = gate.PROJECTIONS + "core/projection.contract.yaml"
PENDING = gate.PROJECTIONS + "reference.yaml"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def write(root, path, raw):
    destination = root / path
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(raw)


def save(root, manifest):
    write(root, gate.MANIFEST, (json.dumps(manifest, indent=2) + "\n").encode())


@pytest.fixture
def corpus(tmp_path):
    manifest = {
        "schema": gate.SCHEMA, "authority_effect": "None",
        "entries": [{"contract_id": "urn:test:projection:v1", "schema_version": "omega.contract.v1",
                     "source": SOURCE, "projection": TARGET, "source_sha256": digest(RAW),
                     "review": {"baseline_commit": "1" * 40, "previous_projection_sha256": digest(RAW), "decision": "IDENTICAL_DEFINITION"}}],
        "unreconciled": [{"projection": PENDING, "sha256": digest(b"unreviewed: true\n"), "disposition": "RECONCILIATION_REQUIRED"}],
    }
    write(tmp_path, SOURCE, RAW)
    write(tmp_path, TARGET, RAW)
    write(tmp_path, PENDING, b"unreviewed: true\n")
    save(tmp_path, manifest)
    return tmp_path, manifest


def test_generator_repairs_only_reviewed_targets_without_claiming_completion(corpus, capsys):
    root, manifest = corpus
    write(root, TARGET, b"stale projection\n")
    untouched = {p: (root / p).read_bytes() for p in (SOURCE, PENDING, gate.MANIFEST)}
    with pytest.raises(gate.ProjectionError, match="PROJECTION_STALE"):
        gate.inspect(root)
    assert gate.main(["generate", "--root", str(root)]) == 0
    result = json.loads(capsys.readouterr().out)
    assert result == {"authority_effect": "None", "integrity": "PASS", "operational_validation": "NOT_PERFORMED", "reconciliation": "INCOMPLETE", "reviewed_projections": 1, "unreconciled": 1}
    assert (root / TARGET).read_bytes() == RAW
    assert all((root / p).read_bytes() == raw for p, raw in untouched.items())
    assert gate.inspect(root)[0] == manifest
    assert gate.main(["check", "--root", str(root), "--require-complete"]) == 2
    assert "PROJECTION_RECONCILIATION_INCOMPLETE" in capsys.readouterr().err


def test_all_inputs_are_validated_before_any_projection_write(corpus):
    root, manifest = corpus
    write(root, TARGET, b"stale\n")
    write(root, PENDING, b"drift\n")
    before = (root / TARGET).read_bytes()
    assert gate.main(["generate", "--root", str(root)]) == 2
    assert (root / TARGET).read_bytes() == before


@pytest.mark.parametrize("mutation", ["omit-reviewed", "omit-pending", "extra", "missing", "rename-case"])
def test_population_cannot_shrink_by_omission_or_drift(corpus, mutation):
    root, manifest = corpus
    expected = "PROJECTION_POPULATION_MISMATCH"
    if mutation == "omit-reviewed":
        manifest["entries"] = []
        expected = "PROJECTION_POPULATION_INVALID"
    elif mutation == "omit-pending":
        manifest["unreconciled"] = []
    elif mutation == "extra":
        write(root, gate.PROJECTIONS + "extra.yaml", b"unexpected: true\n")
    elif mutation == "missing":
        (root / PENDING).unlink()
    else:
        manifest["unreconciled"][0]["projection"] = PENDING.replace("reference", "REFERENCE")
    save(root, manifest)
    with pytest.raises(gate.ProjectionError, match=expected):
        gate.inspect(root)


@pytest.mark.parametrize("target,code", [(SOURCE, "PROJECTION_SOURCE_DIGEST_MISMATCH"), (TARGET, "PROJECTION_STALE"), (PENDING, "PROJECTION_UNRECONCILED_INPUT_CHANGED")])
def test_byte_change_is_rejected_at_its_actual_boundary(corpus, target, code):
    root, _ = corpus
    write(root, target, (root / target).read_bytes() + b"# a one-byte-semantic-neutral change\n")
    with pytest.raises(gate.ProjectionError, match=code):
        gate.inspect(root)


@pytest.mark.parametrize("path", ["../outside.yaml", gate.PROJECTIONS + "../outside.yaml", gate.PROJECTIONS + "a\\b.yaml", gate.PROJECTIONS + "a//b.yaml", gate.PROJECTIONS + "a./b.yaml", gate.PROJECTIONS + "x:y.yaml", gate.PROJECTIONS + "CON.contract.yaml", "C:/outside.yaml"])
def test_explicit_portable_paths_refuse_escape_and_windows_aliases(corpus, path):
    _, manifest = corpus
    manifest["entries"][0]["projection"] = path
    with pytest.raises(gate.ProjectionError, match="PROJECTION_PATH_INVALID"):
        gate.parse_manifest(json.dumps(manifest).encode())


@pytest.mark.parametrize("mutation", ["unknown", "duplicate-target", "duplicate-source", "case-collision", "duplicate-id", "bad-schema", "schema-list", "decision-list", "bad-hash", "bool-hash", "bad-baseline", "promoted", "waiver", "unsorted"])
def test_manifest_has_no_unknown_duplicate_or_grandfathered_rows(corpus, mutation):
    _, manifest = corpus
    first = manifest["entries"][0]
    second = deepcopy(first)
    second["source"] = SOURCE.replace("projection", "second")
    second["projection"] = TARGET.replace("projection", "second")
    second["contract_id"] = "urn:test:second:v1"
    if mutation in {"duplicate-target", "duplicate-source", "case-collision", "duplicate-id", "unsorted"}:
        if mutation == "duplicate-target": second["projection"] = TARGET
        if mutation == "duplicate-source": second["source"] = SOURCE
        if mutation == "case-collision": second["projection"] = TARGET.replace("projection", "PROJECTION")
        if mutation == "duplicate-id": second["contract_id"] = first["contract_id"]
        manifest["entries"].append(second)
        if mutation == "unsorted": manifest["entries"].reverse()
    elif mutation == "unknown": manifest["pass"] = True
    elif mutation == "bad-schema": first["schema_version"] = "omega.contract.v999"
    elif mutation == "schema-list": first["schema_version"] = []
    elif mutation == "decision-list": first["review"]["decision"] = []
    elif mutation == "bad-hash": first["source_sha256"] = "0" * 63
    elif mutation == "bool-hash": first["source_sha256"] = True
    elif mutation == "bad-baseline": first["review"]["baseline_commit"] = "HEAD"
    elif mutation == "promoted": manifest["authority_effect"] = "Certified"
    elif mutation == "waiver": manifest["unreconciled"][0]["disposition"] = "GRANDFATHERED_PASS"
    with pytest.raises(gate.ProjectionError):
        gate.parse_manifest(json.dumps(manifest).encode())


@pytest.mark.parametrize("raw", [b'{}', b'{"schema": "a", "schema": "b"}', b'\xff', b'\xef\xbb\xbf{}', b'schema: omega.contract-projections.v1', b'[' * 2000])
def test_manifest_syntax_is_strict_json(corpus, raw):
    with pytest.raises(gate.ProjectionError):
        gate.parse_manifest(raw)


@pytest.mark.parametrize("raw,code", [(b"[not, a, contract]", "PROJECTION_SOURCE_INVALID"), (RAW + b"contract_id: duplicate\n", "PROJECTION_SOURCE_INVALID"), (b"items: &a [*a]\n", "PROJECTION_YAML_CYCLE_REFUSED"), (b"{1: value}", "PROJECTION_YAML_KEY_INVALID"), (b"value: !!python/object:os.system {}", "PROJECTION_SOURCE_INVALID"), (b"\xef\xbb\xbf" + RAW, "PROJECTION_SOURCE_INVALID")])
def test_review_parser_is_bounded_and_not_an_execution_path(raw, code):
    with pytest.raises(gate.ProjectionError, match=code):
        gate._document(raw, "fixture.yaml")


def test_old_prose_aliases_are_classified_but_not_operationally_validated():
    document = gate._document(RAW + b"first: &names [a, b]\nsecond: *names\n", "fixture.yaml")
    assert document["first"] == document["second"] == ["a", "b"]
    from omega_engine_governance.contracts.contract_corpus import corpus_item_from_bytes
    strict = corpus_item_from_bytes(Path("fixture.yaml"), RAW + b"first: &names [a, b]\nsecond: *names\n", display_root=Path("."))
    assert "YAML_ALIAS_ANCHOR_OR_TAG_REFUSED" in strict.parse_error


def test_hash_rebinding_cannot_hide_the_wrong_contract_identity(corpus):
    root, manifest = corpus
    raw = RAW.replace(b"urn:test:projection:v1", b"urn:test:other:v1")
    write(root, SOURCE, raw)
    write(root, TARGET, raw)
    manifest["entries"][0]["source_sha256"] = digest(raw)
    save(root, manifest)
    with pytest.raises(gate.ProjectionError, match="PROJECTION_SOURCE_IDENTITY_MISMATCH"):
        gate.inspect(root)


def test_review_decision_replays_git_baseline_and_rejects_weakened_law(corpus):
    root, manifest = corpus
    def git(*args):
        result = subprocess.run(["git", *args], cwd=root, capture_output=True, check=True)
        return result.stdout.decode().strip()
    git("init", "--quiet")
    git("-c", "core.autocrlf=false", "add", "--", SOURCE, TARGET, PENDING)
    git("-c", "user.name=Projection fixture", "-c", "user.email=fixture@example.invalid", "-c", "core.hooksPath=", "commit", "-qm", "fixture baseline")
    entry = manifest["entries"][0]
    entry["review"]["baseline_commit"] = git("rev-parse", "HEAD")
    save(root, manifest)
    assert gate.verify_review(root) == 1
    after = RAW + b"relationships:\n  extends: [urn:test:base:v1]\n"
    entry["source_sha256"] = digest(after)
    entry["review"]["decision"] = "GOVERNANCE_ADDS_RELATIONSHIPS"
    write(root, SOURCE, after)
    write(root, TARGET, after)
    save(root, manifest)
    assert gate.verify_review(root) == 1
    weakened = after + b"runtime_enforcement: false\n"
    entry["source_sha256"] = digest(weakened)
    write(root, SOURCE, weakened)
    write(root, TARGET, weakened)
    save(root, manifest)
    with pytest.raises(gate.ProjectionError, match="PROJECTION_REVIEW_DECISION_MISMATCH"):
        gate.verify_review(root)


def test_checked_in_registry_accounts_for_current_local_inputs():
    root = Path(__file__).resolve().parents[5]
    manifest, outputs = gate.inspect(root)
    assert len(outputs) == len(manifest["entries"]) > 0
    assert len(outputs) + len(manifest["unreconciled"]) == len(gate._population(root))
    assert gate.verify_review(root) == len(outputs)


@pytest.mark.parametrize("mutation", ["none", "missing-label", "false-label", "authority", "weaken-law", "retain-debate"])
def test_noncanonical_debate_review_cannot_remove_or_weaken_contract_law(corpus, mutation):
    root, manifest = corpus
    original = RAW + b"laws:\n  boundary: always refuse an unbound claim\n"
    debate = {"not_part_of_contract_law": True, "authority_effect": "none", "banner": "NON-CANONICAL DEBATE ONLY"}
    if mutation == "missing-label": debate.pop("not_part_of_contract_law")
    if mutation == "false-label": debate["not_part_of_contract_law"] = False
    if mutation == "authority": debate["authority_effect"] = "state_transition"
    before = original + ("nomos_debate_NOT_CANONICAL: " + json.dumps(debate) + "\n").encode()
    write(root, TARGET, before)
    def git(*args):
        return subprocess.run(["git", *args], cwd=root, capture_output=True, check=True).stdout.decode().strip()
    git("init", "--quiet")
    git("-c", "core.autocrlf=false", "add", "--", TARGET)
    git("-c", "user.name=Projection fixture", "-c", "user.email=fixture@example.invalid", "-c", "core.hooksPath=", "commit", "-qm", "pinned noncanonical debate")
    entry = manifest["entries"][0]
    entry["review"] = {"baseline_commit": git("rev-parse", "HEAD"), "previous_projection_sha256": digest(before), "decision": "GOVERNANCE_OMITS_NONCANONICAL_DEBATE"}
    after = original
    if mutation == "weaken-law": after = RAW
    if mutation == "retain-debate": after = before
    write(root, SOURCE, after)
    write(root, TARGET, after)
    entry["source_sha256"] = digest(after)
    save(root, manifest)
    if mutation == "none":
        assert gate.verify_review(root) == 1
        assert subprocess.check_output(["git", "cat-file", "blob", "HEAD:" + TARGET], cwd=root) == before
    else:
        with pytest.raises(gate.ProjectionError, match="PROJECTION_REVIEW_DECISION_MISMATCH"):
            gate.verify_review(root)


def test_restored_math_sources_bind_the_actual_historical_blobs():
    root = Path(__file__).resolve().parents[5]
    receipt = json.loads((root / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/math_definition_restoration_001/provenance.json").read_bytes())
    assert receipt["authority_effect"] == "None"
    manifest, _ = gate.inspect(root)
    entries = {e["projection"]: e for e in manifest["entries"]}
    assert len(receipt["entries"]) == 2
    for row in receipt["entries"]:
        before = subprocess.check_output(["git", "cat-file", "blob", row["baseline"] + ":" + row["projection"]], cwd=root)
        assert digest(before) == row["old_sha256"] and len(before) == row["old_bytes"]
        assert subprocess.check_output(["git", "hash-object", "--stdin"], input=before, cwd=root).decode().strip() == row["old_blob"]
        source = (root / row["source"]).read_bytes()
        assert digest(source) == row["source_sha256"] == entries[row["projection"]]["source_sha256"]
        assert (root / row["projection"]).read_bytes() == source
        if row["name"] == "closed_sector":
            assert source == before
            assert gate._document(source, row["source"])["status"] == "mathematical_wip"
        else:
            old = gate._document(before, row["projection"])
            debate = old.pop("nomos_debate_NOT_CANONICAL")
            assert debate["not_part_of_contract_law"] is True and debate["authority_effect"] == "none"
            assert old == gate._document(source, row["source"])


def test_generation_creates_only_missing_reviewed_outputs_and_check_remains_strict(corpus):
    root, manifest = corpus
    (root / TARGET).unlink()
    with pytest.raises(gate.ProjectionError, match="PROJECTION_POPULATION_MISMATCH"):
        gate.inspect(root)
    untouched = {p: (root / p).read_bytes() for p in (SOURCE, PENDING, gate.MANIFEST)}
    assert gate.main(["generate", "--root", str(root)]) == 0
    assert (root / TARGET).read_bytes() == RAW
    assert gate.inspect(root)[0] == manifest
    assert all((root / p).read_bytes() == raw for p, raw in untouched.items())


@pytest.mark.parametrize("bad_input", ["source", "pending", "unexpected", "directory-target", "missing-parent"])
def test_generation_validates_every_input_before_creating_any_output(corpus, bad_input, capsys):
    root, manifest = corpus
    (root / TARGET).unlink()
    if bad_input == "source":
        write(root, SOURCE, RAW + b"# changed source\n")
    elif bad_input == "pending":
        (root / PENDING).unlink()
        other = gate.PROJECTIONS + "reference2.yaml"
        write(root, other, b"another pending input\n")
        manifest["unreconciled"].append({"projection": other, "sha256": digest(b"another pending input\n"), "disposition": "RECONCILIATION_REQUIRED"})
        save(root, manifest)
    elif bad_input == "unexpected":
        write(root, gate.PROJECTIONS + "rogue.yaml", b"unaccounted: true\n")
    elif bad_input == "directory-target":
        (root / TARGET).mkdir()
    else:
        (root / TARGET).parent.rmdir()
    assert gate.main(["generate", "--root", str(root)]) == 2
    assert not (root / TARGET).is_file()
    expected = {
        "source": "PROJECTION_SOURCE_DIGEST_MISMATCH",
        "pending": "PROJECTION_POPULATION_MISMATCH",
        "unexpected": "PROJECTION_POPULATION_MISMATCH",
        "directory-target": "PROJECTION_INPUT_MISSING_OR_ESCAPED",
        "missing-parent": "PROJECTION_INPUT_MISSING_OR_ESCAPED",
    }[bad_input]
    assert json.loads(capsys.readouterr().err)["error"].startswith(expected + ":")


def test_dependency_restoration_preserves_historical_identity_and_all_governance_law():
    root = Path(__file__).resolve().parents[5]
    receipt = json.loads((root / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/math_definition_restoration_002/provenance.json").read_bytes())
    assert receipt["authority_effect"] == "None" and len(receipt["entries"]) == 14
    assert receipt["projection_population_after"] - receipt["projection_population_before"] == 14
    assert len(receipt["open_definition_obligations"]) == 6
    assert all(r["status"] == "MISSING_BEHAVIORAL_DEFINITION_AND_ENFORCEMENT" for r in receipt["open_definition_obligations"])
    assert receipt["unreconciled_after"] == receipt["unreconciled_before"] == 258
    manifest, _ = gate.inspect(root)
    entries = {e["projection"]: e for e in manifest["entries"]}
    for row in receipt["entries"]:
        before = subprocess.check_output(["git", "cat-file", "blob", row["baseline"] + ":" + row["projection"]], cwd=root)
        assert digest(before) == row["old_sha256"] and len(before) == row["old_bytes"]
        assert subprocess.check_output(["git", "hash-object", "--stdin"], input=before, cwd=root).decode().strip() == row["old_blob"]
        source = (root / row["source"]).read_bytes()
        assert digest(source) == row["source_sha256"] == entries[row["projection"]]["source_sha256"]
        assert (root / row["projection"]).read_bytes() == source
        current = gate._document(source, row["source"])
        assert current["status"] == "mathematical_wip"
        assert current["descriptor"]["runtime_enforcement"] is False
        assert current["descriptor"]["authority_effect"] == "none"
        if row["decision"] == "IDENTICAL_DEFINITION":
            assert source == before
        else:
            historical = gate._document(before, row["projection"])
            debate = historical.pop("nomos_debate_NOT_CANONICAL")
            assert debate["not_part_of_contract_law"] is True and debate["authority_effect"] == "none"
            assert current == historical


def test_residual_projection_recovery_only_adds_missing_structures_and_nonclaims():
    root = Path(__file__).resolve().parents[5]
    receipt = json.loads((root / "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/math_definition_restoration_002/provenance.json").read_bytes())
    row = next(r for r in receipt["entries"] if r["name"] == "residual_projection")
    old = subprocess.check_output(["git", "cat-file", "blob", receipt["source_commit_before_changes"] + ":" + row["source"]], cwd=root)
    assert digest(old) == row["prior_governance_sha256"]
    before = gate._document(old, row["source"])
    after = gate._document((root / row["source"]).read_bytes(), row["source"])
    assert "nomos_debate_NOT_CANONICAL" not in before
    debate = after.pop("nomos_debate_NOT_CANONICAL")
    assert debate["not_part_of_contract_law"] is True and debate["authority_effect"] == "none"
    for key in ("math", "requirements", "laws", "negative_tests"):
        assert key not in before and after.pop(key)
    assert "non_role" not in before["doctrine"]
    non_roles = after["doctrine"].pop("non_role")
    assert non_roles and "Runtime enforcement as proof of mathematical truth" in non_roles
    suffix = " Nonclaim fence: does not claim PROVED; does not claim GlobalGreen; does not claim HoTT/Univalence discharge from this contract alone."
    assert after["doctrine"]["summary"] == before["doctrine"]["summary"] + suffix
    after["doctrine"]["summary"] = before["doctrine"]["summary"]
    assert after == before

@pytest.mark.parametrize("mutation", ["none", "empty-before", "remove", "reorder", "duplicate", "self", "non-urn", "non-string", "same", "law", "authority", "proofs", "missing-descriptor", "missing-contracts", "not-list"])
def test_dependency_addition_review_preserves_every_other_law_and_old_edge(corpus, mutation):
    root, manifest = corpus
    original = gate._document(RAW, TARGET)
    original["contract_id"] = "urn:omega:test:projection:v1"
    original["descriptor"] = {
        "authority_effect": "none", "runtime_enforcement": False,
        "dependencies": {"contracts": ["urn:omega:math:a:v1", "urn:omega:math:b:v1"], "proof_obligations": []},
    }
    original["laws"] = ["always refuse unbound claims"]
    if mutation == "empty-before":
        original["descriptor"]["dependencies"]["contracts"] = []
    before = (json.dumps(original) + "\n").encode()
    write(root, TARGET, before)
    def git(*args):
        return subprocess.run(["git", *args], cwd=root, capture_output=True, check=True).stdout.decode().strip()
    git("init", "--quiet")
    git("-c", "core.autocrlf=false", "add", "--", TARGET)
    git("-c", "user.name=Projection fixture", "-c", "user.email=fixture@example.invalid", "-c", "core.hooksPath=", "commit", "-qm", "pinned dependency law")
    entry = manifest["entries"][0]
    entry["contract_id"] = original["contract_id"]
    entry["review"] = {"baseline_commit": git("rev-parse", "HEAD"), "previous_projection_sha256": digest(before), "decision": "GOVERNANCE_ADDS_DEPENDENCIES"}
    after = deepcopy(original)
    edges = after["descriptor"]["dependencies"]["contracts"]
    edges.append("urn:omega:math:c:v1")
    if mutation == "remove": edges.remove("urn:omega:math:a:v1")
    elif mutation == "reorder": edges[0], edges[1] = edges[1], edges[0]
    elif mutation == "duplicate": edges.append(edges[-1])
    elif mutation == "self": edges.append(original["contract_id"])
    elif mutation == "non-urn": edges.append("arbitrary module label")
    elif mutation == "non-string": edges.append([])
    elif mutation == "same": edges.pop()
    elif mutation == "law": after["laws"] = []
    elif mutation == "authority": after["descriptor"]["authority_effect"] = "state_transition"
    elif mutation == "proofs": after["descriptor"]["dependencies"]["proof_obligations"] = ["declared-satisfied"]
    elif mutation == "missing-descriptor": after.pop("descriptor")
    elif mutation == "missing-contracts": after["descriptor"]["dependencies"].pop("contracts")
    elif mutation == "not-list": after["descriptor"]["dependencies"]["contracts"] = {}
    raw = (json.dumps(after) + "\n").encode()
    write(root, SOURCE, raw)
    write(root, TARGET, raw)
    entry["source_sha256"] = digest(raw)
    save(root, manifest)
    if mutation in {"none", "empty-before"}:
        assert gate.verify_review(root) == 1
        assert subprocess.check_output(["git", "cat-file", "blob", "HEAD:" + TARGET], cwd=root) == before
    else:
        with pytest.raises(gate.ProjectionError, match="PROJECTION_REVIEW_DECISION_MISMATCH"):
            gate.verify_review(root)
