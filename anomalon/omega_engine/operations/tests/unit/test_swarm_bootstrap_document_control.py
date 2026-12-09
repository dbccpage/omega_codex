from __future__ import annotations

import copy
import hashlib
import json
import os
import subprocess
from pathlib import Path

import pytest

from omega_engine_governance.infrastructure.swarm_control import (
    swarm_bootstrap_document_control as control,
)
from omega_engine_governance.infrastructure.swarm_control.swarm_bootstrap_document_control import (
    ACTIVE_T0_ENTRYPOINTS,
    CLAIM_REGISTRY_SCHEMA,
    MANIFEST_DOMAIN,
    OWNERSHIP_SCHEMA,
    PLANNING_MANIFEST_SCHEMA,
    REQUIRED_PROTECTED_PATHS,
    DocumentControlError,
    load_exact_json_object,
    validate_claim_registry,
    validate_planning_packet_manifest,
    validate_protected_path_ownership,
    validate_swarm_identifier_registry,
)

REPOSITORY = Path(__file__).resolve().parents[5]
PRODUCTION_SOURCE_HASHES = dict(control.SOURCE_SNAPSHOT_SHA256)


def test_planning_entrypoint_is_a_live_marked_epic_index() -> None:
    path = "anomalon/omega_engine/ppo/plans/epics/README.md"
    assert path in ACTIVE_T0_ENTRYPOINTS
    text = (REPOSITORY / path).read_text(encoding="utf-8")
    for term in (
        "OMEGA-T0-CONDITIONAL-V1",
        "PROPOSED_PENDING_EXTERNAL_ACCEPTANCE",
        "one repository writer",
        "isolated worktree",
        "explicit pathspec staging",
        "no shared stash",
        "PR-only serial landing",
        "exact-head rereview",
        "preserve foreign dirt",
    ):
        assert term in text


@pytest.fixture(autouse=True)
def _remove_test_harness_safe_directory_overrides(monkeypatch) -> None:
    """Codex injects Git safe.directory config; it is not candidate input."""
    count = os.environ.get("GIT_CONFIG_COUNT")
    if count is not None:
        assert count.isdigit()
        indexes = range(int(count))
        assert all(os.environ.get(f"GIT_CONFIG_KEY_{i}") == "safe.directory" for i in indexes)
        monkeypatch.delenv("GIT_CONFIG_COUNT")
        for index in indexes:
            monkeypatch.delenv(f"GIT_CONFIG_KEY_{index}", raising=False)
            monkeypatch.delenv(f"GIT_CONFIG_VALUE_{index}", raising=False)
    monkeypatch.setattr(control, "SOURCE_SNAPSHOT_SHA256", SYNTHETIC_SOURCE_HASHES)
IDENTIFIERS_PATH = REPOSITORY / "anomalon/omega_engine/ppo/plans/sprints/swarm_integration_id_registry.md"
# These bytes and hashes belong only to this synthetic test repository. The
# production source bindings remain unchanged and are checked separately below.
SOURCE_PATHS = tuple(control.SOURCE_SNAPSHOT_SHA256)
SOURCE_FIXTURE_BYTES = {path: f"synthetic source {index}\n".encode() for index, path in enumerate(SOURCE_PATHS)}
SYNTHETIC_SOURCE_HASHES = {path: hashlib.sha256(blob).hexdigest() for path, blob in SOURCE_FIXTURE_BYTES.items()}
SELF_PATH = "anomalon/omega_engine/ppo/_master_documents/swarm_design_docs/swarm_v2_k0/0_planning_documents/planning_packet_manifest.json"


def _source_fixture_bytes(relative: str) -> bytes:
    return SOURCE_FIXTURE_BYTES[relative]


def _git(repository: Path, *args: str, stdin: bytes | None = None) -> bytes:
    result = subprocess.run(
        ["git", *args],
        cwd=repository,
        input=stdin,
        capture_output=True,
        check=False,
    )
    assert result.returncode == 0, result.stderr.decode(errors="replace")
    return result.stdout


def _init_manifest_repository(
    tmp_path: Path, *, extra_bytes: bytes = b"candidate\n"
) -> tuple[Path, dict[str, object]]:
    repository = tmp_path / "repo"
    repository.mkdir()
    _git(repository, "init", "-b", "main")
    _git(repository, "config", "user.name", "K0 Test")
    _git(repository, "config", "user.email", "k0@example.invalid")
    _git(repository, "commit", "--allow-empty", "-m", "base")
    base_oid = _git(repository, "rev-parse", "HEAD").decode().strip()

    (repository / ".gitattributes").write_bytes(b"* -text\n")
    for relative in SOURCE_PATHS:
        destination = repository / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(_source_fixture_bytes(relative))
    (repository / "extra.txt").write_bytes(extra_bytes)
    _git(repository, "add", "--", ".gitattributes", *SOURCE_PATHS, "extra.txt")
    _git(repository, "commit", "-m", "candidate")
    candidate_oid = _git(repository, "rev-parse", "HEAD").decode().strip()

    paths = sorted((".gitattributes", *SOURCE_PATHS, "extra.txt"), key=str.encode)
    entries: list[dict[str, object]] = []
    for path in paths:
        tree_row = _git(repository, "ls-tree", "-z", candidate_oid, "--", path)
        metadata, actual_path = tree_row.rstrip(b"\0").split(b"\t", 1)
        assert actual_path.decode() == path
        _, object_type, oid = metadata.decode().split(" ")
        assert object_type == "blob"
        blob = _git(repository, "cat-file", "blob", oid)
        entries.append(
            {
                "path": path,
                "bytes": len(blob),
                "sha256": hashlib.sha256(blob).hexdigest(),
            }
        )
    domain_bytes = (
        MANIFEST_DOMAIN.encode()
        + b"\n"
        + b"".join(
            f"{entry['path']}\t{entry['sha256']}\n".encode() for entry in entries
        )
    )
    manifest: dict[str, object] = {
        "schema": PLANNING_MANIFEST_SCHEMA,
        "authority_effect": None,
        "creates_execution_authority": False,
        "repository": "fixture/repository",
        "base_oid": base_oid,
        "branch": "main",
        "algorithm": "sha256(utf8(domain) || LF || ordered rows)",
        "domain": MANIFEST_DOMAIN,
        "entry_byte_domain": "sha256(exact candidate-tree blob bytes)",
        "path_order": "ordinal unsigned UTF-8 byte order",
        "row_format": "path<TAB>lowercase_sha256<LF>",
        "domain_termination": "exactly one LF before the first row",
        "terminal_lf": True,
        "aggregate_sha256": hashlib.sha256(domain_bytes).hexdigest(),
        "self_path_excluded": SELF_PATH,
        "entries": entries,
    }
    return repository, manifest


def _claims() -> dict[str, object]:
    return {
        "schema": CLAIM_REGISTRY_SCHEMA,
        "status": "ACTIVE_K0_A_SERIAL_IMPLEMENTATION",
        "authority_effect": None,
        "creates_execution_authority": False,
        "repository": "dbccpage/anomalonpy",
        "base_ref": "refs/heads/main",
        "base_oid": "cc8750d05ccfcc9f29fea379a9da0d07419d18ca",
        "branch": "codex/swarm-v2-k0-a",
        "maximum_repository_writers": 1,
        "source_snapshots": [
            {"path": path, "sha256": digest, "mode": "IMPORT_EXACT_BYTES_ONLY", "authority_effect": None, "creates_execution_authority": False}
            for path, digest in sorted(SYNTHETIC_SOURCE_HASHES.items())
        ],
        "claims": [{
            "claim_id": "SWARM-V2-K0-A-FIXTURE", "owner_role": "fixture_writer", "status": "ACTIVE",
            "authority_effect": None, "creates_execution_authority": False,
            "write_paths": sorted(REQUIRED_PROTECTED_PATHS, key=str.encode),
            "exclusive_resources": [], "read_only_resources": [],
        }],
        "independent_reviewer_owned_paths": ["fixture/review.md"],
        "forbidden_paths": [],
    }


def _ownership() -> dict[str, object]:
    return {
        "schema": OWNERSHIP_SCHEMA,
        "status": "ACTIVE_K0_A_SERIAL_IMPLEMENTATION",
        "authority_effect": None, "creates_execution_authority": False,
        "repository": "dbccpage/anomalonpy", "base_ref": "refs/heads/main",
        "base_oid": "cc8750d05ccfcc9f29fea379a9da0d07419d18ca",
        "branch": "codex/swarm-v2-k0-a",
        "protected_paths": [
            {"path": path, "owner_role": "fixture_maintainer", "classification": "CLAIM_CONTROL",
             "mutation_rule": "SEPARATE_PR_PRIOR_FLOOR_REVIEW", "authority_effect": None,
             "creates_execution_authority": False}
            for path in sorted(REQUIRED_PROTECTED_PATHS, key=str.encode)
        ],
    }


def _claim_paths(record: dict[str, object]) -> frozenset[str]:
    return validate_claim_registry(
        record,
        expected_repository="dbccpage/anomalonpy",
        expected_base_ref="refs/heads/main",
        expected_base_oid="cc8750d05ccfcc9f29fea379a9da0d07419d18ca",
        expected_branch="codex/swarm-v2-k0-a",
    )


def _add_claim_paths(record: dict[str, object], *paths: str) -> None:
    claims = record["claims"]
    assert isinstance(claims, list)
    first = claims[0]
    assert isinstance(first, dict)
    current = first["write_paths"]
    assert isinstance(current, list)
    first["write_paths"] = sorted((*current, *paths), key=str.encode)


def test_document_control_accepts_synthetic_k0_a_fixture() -> None:
    claims = _claims()
    paths = _claim_paths(claims)
    ownership = _ownership()
    protected = validate_protected_path_ownership(
        ownership,
        claim_paths=paths,
        expected_repository="dbccpage/anomalonpy",
        expected_base_ref="refs/heads/main",
        expected_base_oid="cc8750d05ccfcc9f29fea379a9da0d07419d18ca",
        expected_branch="codex/swarm-v2-k0-a",
    )
    identifiers = validate_swarm_identifier_registry(IDENTIFIERS_PATH)

    assert claims["schema"] == CLAIM_REGISTRY_SCHEMA
    assert paths == REQUIRED_PROTECTED_PATHS
    assert protected == REQUIRED_PROTECTED_PATHS
    assert identifiers["SWARM-CAP-075"][1] == "NOT_IMPLEMENTED"


def test_synthetic_sources_do_not_satisfy_production_bindings(monkeypatch) -> None:
    monkeypatch.setattr(control, "SOURCE_SNAPSHOT_SHA256", PRODUCTION_SOURCE_HASHES)
    with pytest.raises(DocumentControlError, match="SOURCE_BINDING_MISMATCH"):
        validate_claim_registry(_claims())


def test_document_control_refuses_stale_head(tmp_path: Path) -> None:
    repository, manifest = _init_manifest_repository(tmp_path)

    with pytest.raises(DocumentControlError, match="STALE_HEAD"):
        validate_planning_packet_manifest(
            manifest,
            repository=repository,
            candidate_ref="HEAD",
            expected_head="HEAD^",
        )


def test_document_control_refuses_manifest_digest_mismatch(tmp_path: Path) -> None:
    repository, manifest = _init_manifest_repository(tmp_path)
    manifest["aggregate_sha256"] = "0" * 64

    with pytest.raises(DocumentControlError, match="MANIFEST_DIGEST_MISMATCH"):
        validate_planning_packet_manifest(manifest, repository=repository)


def test_document_control_refuses_unlisted_path() -> None:
    with pytest.raises(DocumentControlError, match="UNLISTED_PATH"):
        validate_claim_registry(_claims(), changed_paths={"outside/claim.txt"})


def test_document_control_refuses_missing_residual() -> None:
    text = IDENTIFIERS_PATH.read_text(encoding="utf-8")
    text = "\n".join(line for line in text.splitlines() if "`R-002-08`" not in line)

    with pytest.raises(DocumentControlError, match="IDENTIFIER_MISSING"):
        validate_swarm_identifier_registry(text.encode())


def test_document_control_refuses_75_76_namespace_collapse() -> None:
    text = IDENTIFIERS_PATH.read_text(encoding="utf-8")
    text = text.replace("`SWARM-001-IT-075`", "`SWARM-CAP-075`")

    with pytest.raises(DocumentControlError, match="IDENTIFIER_DUPLICATE"):
        validate_swarm_identifier_registry(text.encode())


def test_claim_registry_refuses_ancestor_descendant_overlap() -> None:
    record = copy.deepcopy(_claims())
    _add_claim_paths(record, "claimed", "claimed/child.py")

    with pytest.raises(DocumentControlError, match="PATH_ANCESTOR_DESCENDANT_OVERLAP"):
        validate_claim_registry(record)


def test_claim_registry_refuses_windows_casefold_collision() -> None:
    record = copy.deepcopy(_claims())
    _add_claim_paths(record, "Case/Path.py", "case/path.py")

    with pytest.raises(DocumentControlError, match="PATH_CASEFOLD_COLLISION"):
        validate_claim_registry(record)


def test_claim_registry_refuses_unc_drive_and_backslash_paths() -> None:
    for path in ("//server/share/file.py", "C:/repo/file.py", "dir\\file.py"):
        record = copy.deepcopy(_claims())
        _add_claim_paths(record, path)
        with pytest.raises(DocumentControlError, match="PATH_PLATFORM_ABSOLUTE"):
            validate_claim_registry(record)


def test_claim_registry_refuses_broad_wildcard() -> None:
    record = copy.deepcopy(_claims())
    _add_claim_paths(record, "anomalon/omega_engine/operations/**/*.py")

    with pytest.raises(DocumentControlError, match="PATH_BROAD_OR_ABSOLUTE"):
        validate_claim_registry(record)


def test_claim_registry_refuses_absolute_and_parent_escape_paths() -> None:
    for path in ("/absolute/file.py", "../escape.py", "safe/../escape.py"):
        record = copy.deepcopy(_claims())
        _add_claim_paths(record, path)
        with pytest.raises(
            DocumentControlError,
            match="PATH_BROAD_OR_ABSOLUTE|PATH_NOT_NORMALIZED",
        ):
            validate_claim_registry(record)


def test_claim_registry_refuses_tab_and_control_paths() -> None:
    for path in (
        "safe/tab\tpath.py",
        "safe/line\npath.py",
        "safe/nul\x00path.py",
        "safe/\u200epath.py",
    ):
        record = copy.deepcopy(_claims())
        _add_claim_paths(record, path)
        with pytest.raises(DocumentControlError, match="PATH_CONTROL_CHARACTER"):
            validate_claim_registry(record)


def test_claim_registry_refuses_boolean_writer_ceiling() -> None:
    record = copy.deepcopy(_claims())
    record["maximum_repository_writers"] = True

    with pytest.raises(DocumentControlError, match="WRITER_CEILING_INVALID"):
        validate_claim_registry(record)


def test_protected_ownership_refuses_unowned_shared_path() -> None:
    ownership = _ownership()
    values = ownership["protected_paths"]
    assert isinstance(values, list)
    ownership["protected_paths"] = values[1:]

    with pytest.raises(DocumentControlError, match="PROTECTED_PATH_UNOWNED"):
        validate_protected_path_ownership(
            ownership, claim_paths=_claim_paths(_claims())
        )


def test_document_control_refuses_authority_bearing_machine_record() -> None:
    record = copy.deepcopy(_claims())
    record["authority_effect"] = "MERGE"

    with pytest.raises(DocumentControlError, match="AUTHORITY_EFFECT_FORBIDDEN"):
        validate_claim_registry(record)


def test_document_control_refuses_execution_authority_true() -> None:
    record = copy.deepcopy(_claims())
    record["creates_execution_authority"] = True

    with pytest.raises(DocumentControlError, match="EXECUTION_AUTHORITY_FORBIDDEN"):
        validate_claim_registry(record)


def test_document_control_refuses_attribute_normalization_drift(tmp_path: Path) -> None:
    repository, manifest = _init_manifest_repository(
        tmp_path, extra_bytes=b"a\r\nb\r\n"
    )
    (repository / ".gitattributes").write_bytes(b"*.txt text eol=lf\n")

    with pytest.raises(DocumentControlError, match="ATTRIBUTE_NORMALIZATION_DRIFT"):
        validate_planning_packet_manifest(manifest, repository=repository)


def test_planning_manifest_hashes_exact_candidate_blob_bytes(tmp_path: Path) -> None:
    repository, manifest = _init_manifest_repository(tmp_path)
    (repository / "extra.txt").write_bytes(b"uncommitted replacement\n")

    report = validate_planning_packet_manifest(manifest, repository=repository)

    assert (
        report["candidate_oid"]
        == _git(repository, "rev-parse", "HEAD").decode().strip()
    )


def test_manifest_algorithm_uses_ordinal_paths_and_terminal_lf(tmp_path: Path) -> None:
    repository, manifest = _init_manifest_repository(tmp_path)
    reversed_manifest = copy.deepcopy(manifest)
    entries = reversed_manifest["entries"]
    assert isinstance(entries, list)
    reversed_manifest["entries"] = list(reversed(entries))
    with pytest.raises(DocumentControlError, match="MANIFEST_PATH_ORDER_INVALID"):
        validate_planning_packet_manifest(reversed_manifest, repository=repository)

    no_terminal_lf = copy.deepcopy(manifest)
    entries = no_terminal_lf["entries"]
    assert isinstance(entries, list)
    malformed_domain = (
        MANIFEST_DOMAIN.encode()
        + b"\n"
        + b"".join(
            f"{entry['path']}\t{entry['sha256']}\n".encode() for entry in entries
        ).removesuffix(b"\n")
    )
    no_terminal_lf["aggregate_sha256"] = hashlib.sha256(malformed_domain).hexdigest()
    with pytest.raises(DocumentControlError, match="MANIFEST_DIGEST_MISMATCH"):
        validate_planning_packet_manifest(no_terminal_lf, repository=repository)


def test_load_exact_json_object_refuses_duplicate_keys() -> None:
    with pytest.raises(DocumentControlError, match="JSON_DUPLICATE_KEY"):
        load_exact_json_object(b'{"authority_effect":null,"authority_effect":null}')


def test_claim_registry_machine_record_round_trips_as_json() -> None:
    record = _claims()
    encoded = json.dumps(record, sort_keys=True, separators=(",", ":")).encode()

    assert load_exact_json_object(encoded) == record
