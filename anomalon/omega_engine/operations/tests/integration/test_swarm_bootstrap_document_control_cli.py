from __future__ import annotations

import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

from omega_engine_governance.infrastructure.swarm_control.swarm_bootstrap_document_control import (
    ACTIVE_T0_ENTRYPOINTS,
    ADDENDUM_PATH,
    CANONICAL_LOCAL_CI_IMPLEMENTATION,
    CANONICAL_REVIEW_IMPLEMENTATION,
    CENSUS_PATH,
    CLAIM_REGISTRY_SCHEMA,
    CONTROL_BUNDLE_DOMAIN,
    CONTROL_BUNDLE_PATHS,
    GATE_SCOPE_A001,
    GATE_SCOPE_FULL_K0,
    IDENTIFIER_REGISTRY_PATH,
    MANIFEST_DOMAIN,
    OWNERSHIP_SCHEMA,
    PLANNING_MANIFEST_SCHEMA,
    PROVISIONAL_CLAIM_SCHEMA,
    REQUIRED_PROTECTED_PATHS,
    T0_MARKER,
    T0_PENDING_STATUS,
    _read_candidate_blob,
    compute_k0_a_control_bundle,
)
from anomalon.omega_engine.operations.tests.integration.swarm_bootstrap_fixture import (
    SOURCE_BYTES,
)
from anomalon.omega_engine.operations.tests.integration.swarm_bootstrap_fixture import (
    SOURCE_HASHES as SOURCE_SNAPSHOT_SHA256,
)

REPOSITORY = Path(__file__).resolve().parents[5]
FIXTURE_CLI = REPOSITORY / "anomalon/omega_engine/operations/tests/integration/swarm_bootstrap_fixture.py"


@pytest.fixture(autouse=True)
def _remove_test_harness_safe_directory_overrides(monkeypatch) -> None:
    """Codex injects Git safe.directory config; it is not candidate input."""
    count = os.environ.get("GIT_CONFIG_COUNT")
    if count is None:
        return
    assert count.isdigit()
    indexes = range(int(count))
    assert all(os.environ.get(f"GIT_CONFIG_KEY_{i}") == "safe.directory" for i in indexes)
    monkeypatch.delenv("GIT_CONFIG_COUNT")
    for index in indexes:
        monkeypatch.delenv(f"GIT_CONFIG_KEY_{index}", raising=False)
        monkeypatch.delenv(f"GIT_CONFIG_VALUE_{index}", raising=False)
WORK_UNIT = Path("anomalon/omega_engine/ppo/_master_documents/swarm_design_docs/swarm_v2_k0")
MANIFEST_PATH = WORK_UNIT / "0_planning_documents/planning_packet_manifest.json"
PROVISIONAL_PATH = (
    WORK_UNIT / "0_planning_documents/provisional_path_and_resource_claims.json"
)
CLAIMS_PATH = WORK_UNIT / "1_sprint_impl_documents/claim_registry_v1.json"
OWNERSHIP_PATH = WORK_UNIT / "1_sprint_impl_documents/protected_path_ownership_v1.json"
REVIEW_PATH = WORK_UNIT / "review.md"


def _git(repository: Path, *args: str) -> str:
    result = subprocess.run(
        ["git", *args],
        cwd=repository,
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    assert result.returncode == 0, result.stderr
    return result.stdout.strip()


def _write_bytes(repository: Path, relative: str | Path, content: bytes) -> None:
    destination = repository / relative
    destination.parent.mkdir(parents=True, exist_ok=True)
    destination.write_bytes(content)


def _write_json(repository: Path, relative: str | Path, value: object) -> None:
    encoded = (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()
    _write_bytes(repository, relative, encoded)


def _source_records() -> list[dict[str, object]]:
    return [
        {
            "path": path,
            "sha256": sha256,
            "mode": "IMPORT_EXACT_BYTES_ONLY",
            "authority_effect": None,
            "creates_execution_authority": False,
        }
        for path, sha256 in sorted(SOURCE_SNAPSHOT_SHA256.items())
    ]


def _t0_text(relative: str) -> bytes:
    canonical = ""
    if relative == "anomalon/omega_engine/operads/skills/techne-github/SKILL.md":
        canonical = f"{CANONICAL_LOCAL_CI_IMPLEMENTATION}\n"
    if relative == "anomalon/omega_engine/operads/skills/techne-qa-pr-reviewer/SKILL.md":
        canonical = f"{CANONICAL_REVIEW_IMPLEMENTATION}\n"
    return (
        f"# Fixture entry point\n\n{T0_MARKER}\n\n{T0_PENDING_STATUS}\n\n"
        "one repository writer\n\n"
        "isolated worktree\n\n"
        "explicit pathspec staging\n\n"
        "no shared stash\n\n"
        "PR-only serial landing\n\n"
        "exact-head rereview\n\n"
        "preserve foreign dirt\n\n"
        f"{canonical}"
    ).encode()


def _make_fixture_repository(
    tmp_path: Path,
    *,
    move_unclaimed_base_source: bool = False,
    include_t0: bool = False,
) -> tuple[Path, str, str, str]:
    repository = tmp_path / "candidate"
    repository.mkdir()
    _git(repository, "init", "-b", "main")
    _git(repository, "config", "user.name", "K0 CLI Test")
    _git(repository, "config", "user.email", "k0-cli@example.invalid")
    if move_unclaimed_base_source:
        _write_bytes(repository, "legacy/unclaimed-attributes", b"* -text\n")
        _git(repository, "add", "--", "legacy/unclaimed-attributes")
        _git(repository, "commit", "-m", "base with unclaimed tracked source")
    else:
        _git(repository, "commit", "--allow-empty", "-m", "base")
    base_oid = _git(repository, "rev-parse", "HEAD")
    _git(repository, "switch", "-c", "codex/swarm-v2-k0-a")

    claim_paths = sorted(
        {*REQUIRED_PROTECTED_PATHS, CENSUS_PATH}, key=lambda path: path.encode()
    )
    if move_unclaimed_base_source:
        _git(repository, "mv", "legacy/unclaimed-attributes", ".gitattributes")
    else:
        _write_bytes(repository, ".gitattributes", b"* -text\n")
    for source_path in SOURCE_SNAPSHOT_SHA256:
        _write_bytes(repository, source_path, SOURCE_BYTES[source_path])
    if include_t0:
        for entrypoint in ACTIVE_T0_ENTRYPOINTS:
            _write_bytes(repository, entrypoint, _t0_text(entrypoint))
    _write_bytes(
        repository,
        ADDENDUM_PATH,
        (
            "# Proposed addendum\n\n"
            f"{T0_PENDING_STATUS}\n\n"
            "ControlStateV1\n\nExternalEffectProfileV1\n\nCommandEnvelopeV1\n\n"
            "EventEnvelopeV1\n\nPolicyEvaluationReceiptV1\n"
        ).encode(),
    )
    _write_bytes(
        repository,
        CENSUS_PATH,
        (
            "# Census\n\n"
            f"{base_oid}\n\nREFUSE_UNTIL_WITNESSED\n\n"
            "ruleset `20601778`\n\ncredential identities without secrets\n\n"
            "omega_engine_woland\n\nomega_engine_policy_layer\n"
        ).encode(),
    )
    _write_bytes(
        repository,
        IDENTIFIER_REGISTRY_PATH,
        (REPOSITORY / IDENTIFIER_REGISTRY_PATH).read_bytes(),
    )

    provisional = {
        "schema": PROVISIONAL_CLAIM_SCHEMA,
        "authority_effect": None,
        "creates_execution_authority": False,
        "repository": "fixture/repository",
        "base_ref": "refs/heads/main",
        "base_oid": base_oid,
        "branch": "codex/swarm-v2-k0-a",
        "source_snapshots": [
            {
                "path": item["path"],
                "sha256": str(item["sha256"]).upper(),
                "mode": "IMPORT_EXACT_BYTES_ONLY",
            }
            for item in _source_records()
        ],
        "planning_write_paths": [],
        "implementation_write_paths": claim_paths,
        "independent_reviewer_owned_paths": [REVIEW_PATH.as_posix()],
    }
    _write_json(repository, PROVISIONAL_PATH, provisional)

    claim_registry = {
        "schema": CLAIM_REGISTRY_SCHEMA,
        "status": "ACTIVE_K0_A_SERIAL_IMPLEMENTATION",
        "authority_effect": None,
        "creates_execution_authority": False,
        "repository": "fixture/repository",
        "base_ref": "refs/heads/main",
        "base_oid": base_oid,
        "branch": "codex/swarm-v2-k0-a",
        "maximum_repository_writers": 1,
        "source_snapshots": _source_records(),
        "claims": [
            {
                "claim_id": "SWARM-V2-K0-A-FIXTURE",
                "owner_role": "fixture_serial_writer",
                "status": "ACTIVE",
                "authority_effect": None,
                "creates_execution_authority": False,
                "write_paths": claim_paths,
                "exclusive_resources": [],
                "read_only_resources": [],
            }
        ],
        "independent_reviewer_owned_paths": [REVIEW_PATH.as_posix()],
        "forbidden_paths": [],
    }
    _write_json(repository, CLAIMS_PATH, claim_registry)

    ownership = {
        "schema": OWNERSHIP_SCHEMA,
        "status": "ACTIVE_K0_A_SERIAL_IMPLEMENTATION",
        "authority_effect": None,
        "creates_execution_authority": False,
        "repository": "fixture/repository",
        "base_ref": "refs/heads/main",
        "base_oid": base_oid,
        "branch": "codex/swarm-v2-k0-a",
        "protected_paths": [
            {
                "path": path,
                "owner_role": "fixture_control_maintainer",
                "classification": "CLAIM_CONTROL",
                "mutation_rule": "SEPARATE_PR_PRIOR_FLOOR_REVIEW",
                "authority_effect": None,
                "creates_execution_authority": False,
            }
            for path in sorted(REQUIRED_PROTECTED_PATHS, key=lambda item: item.encode())
        ],
    }
    _write_json(repository, OWNERSHIP_PATH, ownership)

    manifest_paths = sorted(
        (".gitattributes", *SOURCE_SNAPSHOT_SHA256, PROVISIONAL_PATH.as_posix()),
        key=lambda path: path.encode(),
    )
    entries: list[dict[str, object]] = []
    for path in manifest_paths:
        blob = (repository / path).read_bytes()
        entries.append(
            {
                "path": path,
                "bytes": len(blob),
                "sha256": hashlib.sha256(blob).hexdigest(),
            }
        )
    aggregate_bytes = (
        MANIFEST_DOMAIN.encode()
        + b"\n"
        + b"".join(
            f"{entry['path']}\t{entry['sha256']}\n".encode() for entry in entries
        )
    )
    manifest = {
        "schema": PLANNING_MANIFEST_SCHEMA,
        "authority_effect": None,
        "creates_execution_authority": False,
        "repository": "fixture/repository",
        "base_oid": base_oid,
        "branch": "codex/swarm-v2-k0-a",
        "algorithm": "sha256(utf8(domain) || LF || ordered rows)",
        "domain": MANIFEST_DOMAIN,
        "entry_byte_domain": "sha256(exact candidate-tree blob bytes)",
        "path_order": "ordinal unsigned UTF-8 byte order",
        "row_format": "path<TAB>lowercase_sha256<LF>",
        "domain_termination": "exactly one LF before the first row",
        "terminal_lf": True,
        "aggregate_sha256": hashlib.sha256(aggregate_bytes).hexdigest(),
        "self_path_excluded": MANIFEST_PATH.as_posix(),
        "entries": entries,
    }
    _write_json(repository, MANIFEST_PATH, manifest)

    _git(repository, "add", "--all")
    _git(repository, "commit", "-m", "candidate")
    candidate_oid = _git(repository, "rev-parse", "HEAD")
    control_bundle = compute_k0_a_control_bundle(
        repository, candidate_oid=candidate_oid
    )
    return (
        repository,
        candidate_oid,
        base_oid,
        str(control_bundle["control_bundle_sha256"]),
    )


def _run_cli(
    repository: Path,
    candidate_oid: str,
    base_oid: str,
    expected_control_bundle_sha256: str,
    *,
    expected_repository: str = "fixture/repository",
    expected_base_ref: str = "refs/heads/main",
    expected_branch: str = "codex/swarm-v2-k0-a",
    work_unit: str = WORK_UNIT.as_posix(),
    claims: str = CLAIMS_PATH.as_posix(),
    ownership: str = OWNERSHIP_PATH.as_posix(),
    review_mode: str = "attached",
    git_environment: dict[str, str] | None = None,
    gate_scope: str | None = GATE_SCOPE_A001,
) -> subprocess.CompletedProcess[str]:
    environment = dict(os.environ)
    environment["PYTHONPATH"] = str(REPOSITORY)
    environment.update(git_environment or {})
    command = [
        sys.executable,
        str(FIXTURE_CLI),
        "--repository",
        str(repository),
        "--candidate-oid",
        candidate_oid,
        "--expected-repository",
        expected_repository,
        "--expected-base-ref",
        expected_base_ref,
        "--expected-base-oid",
        base_oid,
        "--expected-branch",
        expected_branch,
        "--expected-control-bundle-sha256",
        expected_control_bundle_sha256,
        "--review-mode",
        review_mode,
    ]
    if gate_scope is not None:
        command.extend(("--gate-scope", gate_scope))
    command.extend(
        [
            "--work-unit",
            work_unit,
            "--claims",
            claims,
            "--ownership",
            ownership,
        ]
    )
    return subprocess.run(
        command,
        cwd=repository,
        env=environment,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=60,
        check=False,
    )


def _run_source_cli(
    repository: Path,
    candidate_oid: str,
    base_oid: str,
    expected_control_bundle_sha256: str,
    *,
    review_mode: str = "attached",
) -> subprocess.CompletedProcess[str]:
    environment = dict(os.environ)
    environment["PYTHONPATH"] = str(REPOSITORY)
    return subprocess.run(
        [
            sys.executable,
            str(FIXTURE_CLI),
            "verify-source-blobs",
            "--repository",
            str(repository),
            "--candidate-oid",
            candidate_oid,
            "--expected-repository",
            "fixture/repository",
            "--expected-base-ref",
            "refs/heads/main",
            "--expected-base-oid",
            base_oid,
            "--expected-branch",
            "codex/swarm-v2-k0-a",
            "--expected-control-bundle-sha256",
            expected_control_bundle_sha256,
            "--review-mode",
            review_mode,
            "--work-unit",
            WORK_UNIT.as_posix(),
        ],
        cwd=repository,
        env=environment,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=60,
        check=False,
    )


def _commit_record_field(
    repository: Path, path: Path, field: str, value: object
) -> str:
    record = json.loads((repository / path).read_text(encoding="utf-8"))
    record[field] = value
    _write_json(repository, path, record)
    _git(repository, "add", "--", path.as_posix())
    _git(repository, "commit", "-m", f"mutate {path.name} {field}")
    return _git(repository, "rev-parse", "HEAD")


def _commit_coordinated_control_expansion(repository: Path) -> str:
    added_path = "coordinated/new_scope.txt"
    _write_bytes(repository, added_path, b"coordinated expansion\n")

    provisional = json.loads((repository / PROVISIONAL_PATH).read_text())
    provisional["implementation_write_paths"] = sorted(
        (*provisional["implementation_write_paths"], added_path), key=str.encode
    )
    _write_json(repository, PROVISIONAL_PATH, provisional)

    claim_registry = json.loads((repository / CLAIMS_PATH).read_text())
    claim = claim_registry["claims"][0]
    claim["write_paths"] = sorted((*claim["write_paths"], added_path), key=str.encode)
    _write_json(repository, CLAIMS_PATH, claim_registry)

    manifest = json.loads((repository / MANIFEST_PATH).read_text())
    entry_paths = {
        str(entry["path"]) for entry in manifest["entries"] if isinstance(entry, dict)
    }
    entry_paths.add(added_path)
    entries = []
    for path in sorted(entry_paths, key=str.encode):
        blob = (repository / path).read_bytes()
        entries.append(
            {
                "path": path,
                "bytes": len(blob),
                "sha256": hashlib.sha256(blob).hexdigest(),
            }
        )
    manifest["entries"] = entries
    manifest["aggregate_sha256"] = hashlib.sha256(
        MANIFEST_DOMAIN.encode()
        + b"\n"
        + b"".join(
            f"{entry['path']}\t{entry['sha256']}\n".encode() for entry in entries
        )
    ).hexdigest()
    _write_json(repository, MANIFEST_PATH, manifest)

    _git(
        repository,
        "add",
        "--",
        added_path,
        PROVISIONAL_PATH.as_posix(),
        CLAIMS_PATH.as_posix(),
        MANIFEST_PATH.as_posix(),
    )
    _git(repository, "commit", "-m", "coordinated control expansion")
    return _git(repository, "rev-parse", "HEAD")


def _commit_bad_addendum(repository: Path) -> tuple[str, str, str, bytes]:
    good_blob_oid = _git(repository, "rev-parse", f"HEAD:{ADDENDUM_PATH}")
    bad_bytes = b"# Candidate-controlled bad addendum\n"
    _write_bytes(repository, ADDENDUM_PATH, bad_bytes)
    _git(repository, "add", "--", ADDENDUM_PATH)
    _git(repository, "commit", "-m", "bad addendum candidate")
    candidate_oid = _git(repository, "rev-parse", "HEAD")
    bad_blob_oid = _git(repository, "rev-parse", f"HEAD:{ADDENDUM_PATH}")
    return candidate_oid, good_blob_oid, bad_blob_oid, bad_bytes


def test_document_control_cli_scoped_candidate_reports_nonterminal_a001_status(
    tmp_path: Path,
) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)

    result = _run_cli(repository, candidate_oid, base_oid, bundle)

    assert result.returncode == 0, result.stderr
    report = json.loads(result.stdout)
    assert report["status"] == "PASS_SCOPED_A001"
    assert report["gate_scope"] == GATE_SCOPE_A001
    assert report["terminal"] is False
    assert report["full_k0_admission"] is False
    assert report["pending_controls"] == ["A004_T0_ENTRYPOINTS"]
    assert report["t0_enforced"] is False
    assert report["candidate_oid"] == candidate_oid
    assert report["authority_effect"] is None
    assert report["creates_execution_authority"] is False


def test_scoped_a001_report_cannot_satisfy_full_k0_acceptance(tmp_path: Path) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)

    result = _run_cli(repository, candidate_oid, base_oid, bundle)

    assert result.returncode == 0, result.stderr
    report = json.loads(result.stdout)
    full_acceptance = (
        report["status"] == "PASS"
        and report["gate_scope"] == GATE_SCOPE_FULL_K0
        and report["terminal"] is True
        and report["full_k0_admission"] is True
        and report["pending_controls"] == []
    )
    assert full_acceptance is False


def test_document_control_cli_full_k0_refuses_candidate_without_t0(
    tmp_path: Path,
) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)

    result = _run_cli(
        repository,
        candidate_oid,
        base_oid,
        bundle,
        gate_scope=GATE_SCOPE_FULL_K0,
    )

    assert result.returncode == 2
    assert "T0_ENTRYPOINT_MISSING" in result.stderr


@pytest.mark.parametrize(
    ("gate_scope", "expected_token"),
    (
        (None, "--gate-scope"),
        ("candidate-selected", "GATE_SCOPE_INVALID"),
    ),
)
def test_document_control_cli_refuses_omitted_or_unknown_gate_scope(
    tmp_path: Path, gate_scope: str | None, expected_token: str
) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)

    result = _run_cli(
        repository,
        candidate_oid,
        base_oid,
        bundle,
        gate_scope=gate_scope,
    )

    assert result.returncode == 2
    assert expected_token in result.stderr


def test_document_control_cli_full_k0_passes_after_t0_fixture(tmp_path: Path) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(
        tmp_path, include_t0=True
    )

    result = _run_cli(
        repository,
        candidate_oid,
        base_oid,
        bundle,
        gate_scope=GATE_SCOPE_FULL_K0,
    )

    assert result.returncode == 0, result.stderr
    report = json.loads(result.stdout)
    assert report["status"] == "PASS"
    assert report["gate_scope"] == GATE_SCOPE_FULL_K0
    assert report["terminal"] is True
    assert report["full_k0_admission"] is True
    assert report["pending_controls"] == []
    assert report["t0_enforced"] is True


def test_control_bundle_digest_binds_candidate_blob_identity_size_and_hash(
    tmp_path: Path,
) -> None:
    repository, candidate_oid, _, bundle = _make_fixture_repository(tmp_path)
    rows = []
    for path in CONTROL_BUNDLE_PATHS:
        tree_row = subprocess.run(
            ["git", "ls-tree", "-z", candidate_oid, "--", path],
            cwd=repository,
            capture_output=True,
            check=True,
        ).stdout.rstrip(b"\0")
        metadata, actual_path = tree_row.split(b"\t", 1)
        _, object_type, blob_oid = metadata.decode("ascii").split(" ")
        assert object_type == "blob"
        assert actual_path.decode("utf-8") == path
        blob = subprocess.run(
            ["git", "cat-file", "blob", blob_oid],
            cwd=repository,
            capture_output=True,
            check=True,
        ).stdout
        rows.append(
            f"{path}\t{blob_oid}\t{hashlib.sha256(blob).hexdigest()}\t{len(blob)}\n".encode()
        )
    independent_digest = hashlib.sha256(
        CONTROL_BUNDLE_DOMAIN.encode() + b"\n" + b"".join(rows)
    ).hexdigest()

    assert bundle == independent_digest


def test_hardened_candidate_reader_ignores_blob_replacement_ref(
    tmp_path: Path,
) -> None:
    repository, _, _, _ = _make_fixture_repository(tmp_path)
    candidate_oid, good_blob_oid, bad_blob_oid, bad_bytes = _commit_bad_addendum(
        repository
    )
    _git(repository, "replace", bad_blob_oid, good_blob_oid)
    replacement_affected_bytes = subprocess.run(
        ["git", "cat-file", "blob", bad_blob_oid],
        cwd=repository,
        capture_output=True,
        check=True,
    ).stdout

    observed_blob_oid, observed_bytes = _read_candidate_blob(
        repository, candidate_oid, ADDENDUM_PATH
    )

    assert replacement_affected_bytes != bad_bytes
    assert observed_blob_oid == bad_blob_oid
    assert observed_bytes == bad_bytes


def test_document_control_and_source_cli_refuse_bad_addendum_blob_replacement(
    tmp_path: Path,
) -> None:
    repository, _, base_oid, _ = _make_fixture_repository(tmp_path)
    candidate_oid, good_blob_oid, bad_blob_oid, _ = _commit_bad_addendum(repository)
    bundle = str(
        compute_k0_a_control_bundle(repository, candidate_oid=candidate_oid)[
            "control_bundle_sha256"
        ]
    )
    _git(repository, "replace", bad_blob_oid, good_blob_oid)

    audit = _run_cli(repository, candidate_oid, base_oid, bundle)
    source = _run_source_cli(repository, candidate_oid, base_oid, bundle)

    assert audit.returncode == 2
    assert source.returncode == 2
    assert "GIT_REPLACEMENT_REFS_PRESENT" in audit.stderr
    assert "GIT_REPLACEMENT_REFS_PRESENT" in source.stderr


@pytest.mark.parametrize("object_kind", ("commit", "tree"))
def test_document_control_cli_refuses_candidate_commit_or_tree_replacement(
    tmp_path: Path, object_kind: str
) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)
    if object_kind == "commit":
        replaced_oid = candidate_oid
        replacement_oid = base_oid
    else:
        replaced_oid = _git(repository, "rev-parse", f"{candidate_oid}^{{tree}}")
        replacement_oid = _git(repository, "rev-parse", f"{base_oid}^{{tree}}")
    _git(repository, "replace", replaced_oid, replacement_oid)

    result = _run_cli(repository, candidate_oid, base_oid, bundle)

    assert result.returncode == 2
    assert "GIT_REPLACEMENT_REFS_PRESENT" in result.stderr


@pytest.mark.parametrize(
    ("variable", "value"),
    (
        ("GIT_REPLACE_REF_BASE", "refs/candidate-controlled-replacements/"),
        ("GIT_DIR", ".git"),
    ),
)
def test_document_control_cli_refuses_git_environment_context_override(
    tmp_path: Path, variable: str, value: str
) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)

    result = _run_cli(
        repository,
        candidate_oid,
        base_oid,
        bundle,
        git_environment={variable: value},
    )

    assert result.returncode == 2
    assert "GIT_ENVIRONMENT_OVERRIDE_REFUSED" in result.stderr


def test_document_control_cli_refuses_shallow_repository(tmp_path: Path) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)
    shallow = tmp_path / "shallow"
    _git(
        tmp_path,
        "clone",
        "--depth=1",
        "--branch=codex/swarm-v2-k0-a",
        repository.resolve().as_uri(),
        str(shallow),
    )

    result = _run_cli(shallow, candidate_oid, base_oid, bundle)

    assert result.returncode == 2
    assert "SHALLOW_REPOSITORY_REFUSED" in result.stderr


def test_document_control_cli_refuses_untracked_scope_expansion(tmp_path: Path) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)
    (repository / "outside-claim.txt").write_text("unclaimed\n", encoding="utf-8")

    result = _run_cli(repository, candidate_oid, base_oid, bundle)

    assert result.returncode == 2
    assert "UNLISTED_PATH" in result.stderr


def test_document_control_cli_refuses_unclaimed_tracked_source_moved_to_claimed_destination(
    tmp_path: Path,
) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(
        tmp_path, move_unclaimed_base_source=True
    )
    _git(repository, "config", "diff.renames", "true")

    result = _run_cli(repository, candidate_oid, base_oid, bundle)

    assert result.returncode == 2
    assert "UNLISTED_PATH" in result.stderr
    assert "legacy/unclaimed-attributes" in result.stderr


def test_document_control_cli_refuses_dirty_worktree_rename_porcelain(
    tmp_path: Path,
) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)
    _git(repository, "mv", ".gitattributes", "renamed-attributes")

    result = _run_cli(repository, candidate_oid, base_oid, bundle)

    assert result.returncode == 2
    assert "WORKTREE_NOT_CANDIDATE_EXACT" in result.stderr


def test_document_control_cli_refuses_changed_planning_bytes(tmp_path: Path) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)
    with (repository / PROVISIONAL_PATH).open("a", encoding="utf-8") as stream:
        stream.write(" \n")

    result = _run_cli(repository, candidate_oid, base_oid, bundle)

    assert result.returncode == 2
    assert "WORKTREE_NOT_CANDIDATE_EXACT" in result.stderr


@pytest.mark.parametrize(
    ("locator_name", "locator_value", "expected_code"),
    (
        ("work_unit", "../swarm_v2_k0", "PATH_NOT_NORMALIZED"),
        ("claims", "alternate/claim_registry_v1.json", "NONCANONICAL_CONTROL_LOCATOR"),
        (
            "ownership",
            f"./{OWNERSHIP_PATH.as_posix()}",
            "PATH_NOT_NORMALIZED",
        ),
    ),
)
def test_document_control_cli_refuses_noncanonical_locator_arguments(
    tmp_path: Path,
    locator_name: str,
    locator_value: str,
    expected_code: str,
) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)

    result = _run_cli(
        repository,
        candidate_oid,
        base_oid,
        bundle,
        **{locator_name: locator_value},
    )

    assert result.returncode == 2
    assert expected_code in result.stderr


def test_document_control_cli_refuses_external_control_file_substitution(
    tmp_path: Path,
) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)
    external_claim = tmp_path / "substituted-claim.json"
    external_claim.write_text("{}\n", encoding="utf-8")

    result = _run_cli(
        repository,
        candidate_oid,
        base_oid,
        bundle,
        claims=str(external_claim.resolve()),
    )

    assert result.returncode == 2
    assert "PATH_PLATFORM_ABSOLUTE" in result.stderr


def test_document_control_cli_refuses_worktree_control_substitution(
    tmp_path: Path,
) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)
    (repository / CLAIMS_PATH).write_text('{"substituted":true}\n', encoding="utf-8")

    result = _run_cli(repository, candidate_oid, base_oid, bundle)

    assert result.returncode == 2
    assert "WORKTREE_NOT_CANDIDATE_EXACT" in result.stderr


def test_document_control_cli_refuses_self_declared_candidate_as_base(
    tmp_path: Path,
) -> None:
    repository, candidate_oid, _, bundle = _make_fixture_repository(tmp_path)

    result = _run_cli(repository, candidate_oid, candidate_oid, bundle)

    assert result.returncode == 2
    assert "BASE_REF_OID_MISMATCH" in result.stderr


def test_document_control_cli_refuses_symbolic_candidate_revision(
    tmp_path: Path,
) -> None:
    repository, _, base_oid, bundle = _make_fixture_repository(tmp_path)

    result = _run_cli(repository, "HEAD", base_oid, bundle)

    assert result.returncode == 2
    assert "OID_INVALID" in result.stderr


@pytest.mark.parametrize(
    ("overrides", "expected_code"),
    (
        ({"expected_branch": "main"}, "BRANCH_REF_OID_MISMATCH"),
        ({"expected_base_ref": "refs/heads/trunk"}, "BASE_REF_INVALID"),
    ),
)
def test_document_control_cli_refuses_false_external_branch_and_base_ref(
    tmp_path: Path, overrides: dict[str, str], expected_code: str
) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)

    result = _run_cli(repository, candidate_oid, base_oid, bundle, **overrides)

    assert result.returncode == 2
    assert expected_code in result.stderr


def test_document_control_cli_refuses_mismatched_candidate_record_blob(
    tmp_path: Path,
) -> None:
    repository, candidate_oid, base_oid, _ = _make_fixture_repository(tmp_path)
    mutated_oid = _commit_record_field(
        repository, CLAIMS_PATH, "base_oid", candidate_oid
    )

    mutated_bundle = compute_k0_a_control_bundle(repository, candidate_oid=mutated_oid)[
        "control_bundle_sha256"
    ]
    result = _run_cli(repository, mutated_oid, base_oid, str(mutated_bundle))

    assert result.returncode == 2
    assert "CANDIDATE_RECORD_BINDING_MISMATCH" in result.stderr


@pytest.mark.parametrize(
    ("digest", "expected_code"),
    (
        ("not-a-digest", "SHA256_INVALID"),
        ("0" * 64, "CONTROL_BUNDLE_DIGEST_MISMATCH"),
    ),
)
def test_document_control_cli_refuses_invalid_external_control_bundle_digest(
    tmp_path: Path, digest: str, expected_code: str
) -> None:
    repository, candidate_oid, base_oid, _ = _make_fixture_repository(tmp_path)

    result = _run_cli(repository, candidate_oid, base_oid, digest)

    assert result.returncode == 2
    assert expected_code in result.stderr


def test_document_control_cli_refuses_coordinated_self_expansion_against_reviewed_bundle(
    tmp_path: Path,
) -> None:
    repository, _, base_oid, reviewed_bundle = _make_fixture_repository(tmp_path)
    expanded_oid = _commit_coordinated_control_expansion(repository)

    result = _run_cli(repository, expanded_oid, base_oid, reviewed_bundle)

    assert result.returncode == 2
    assert "CONTROL_BUNDLE_DIGEST_MISMATCH" in result.stderr


def test_document_control_cli_accepts_explicit_detached_review_mode(
    tmp_path: Path,
) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)
    _git(repository, "switch", "--detach", candidate_oid)

    result = _run_cli(
        repository,
        candidate_oid,
        base_oid,
        bundle,
        review_mode="detached",
    )

    assert result.returncode == 0, result.stderr
    assert json.loads(result.stdout)["review_mode"] == "detached"


def test_document_control_cli_refuses_detached_mode_for_attached_head(
    tmp_path: Path,
) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)

    result = _run_cli(
        repository,
        candidate_oid,
        base_oid,
        bundle,
        review_mode="detached",
    )

    assert result.returncode == 2
    assert "DETACHED_MODE_REQUIRES_DETACHED_HEAD" in result.stderr


def test_document_control_cli_refuses_invalid_review_mode(tmp_path: Path) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)

    result = _run_cli(
        repository,
        candidate_oid,
        base_oid,
        bundle,
        review_mode="candidate-decides",
    )

    assert result.returncode == 2
    assert "REVIEW_MODE_INVALID" in result.stderr


def test_document_control_cli_refuses_attached_mode_for_detached_head(
    tmp_path: Path,
) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)
    _git(repository, "switch", "--detach", candidate_oid)

    result = _run_cli(repository, candidate_oid, base_oid, bundle)

    assert result.returncode == 2
    assert "ATTACHED_BRANCH_MISMATCH" in result.stderr


def test_document_control_cli_refuses_expected_branch_ref_drift(
    tmp_path: Path,
) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)
    _git(repository, "switch", "--detach", candidate_oid)
    _git(
        repository,
        "update-ref",
        "refs/heads/codex/swarm-v2-k0-a",
        base_oid,
    )

    result = _run_cli(
        repository,
        candidate_oid,
        base_oid,
        bundle,
        review_mode="detached",
    )

    assert result.returncode == 2
    assert "BRANCH_REF_OID_MISMATCH" in result.stderr


def test_verify_source_cli_requires_reviewed_control_bundle(tmp_path: Path) -> None:
    repository, candidate_oid, base_oid, bundle = _make_fixture_repository(tmp_path)

    accepted = _run_source_cli(repository, candidate_oid, base_oid, bundle)
    refused = _run_source_cli(repository, candidate_oid, base_oid, "0" * 64)

    assert accepted.returncode == 0, accepted.stderr
    assert "authority_effect=null" in accepted.stdout
    assert refused.returncode == 2
    assert "CONTROL_BUNDLE_DIGEST_MISMATCH" in refused.stderr


@pytest.mark.parametrize(
    ("field", "value"),
    (
        ("branch", "codex/false-branch"),
        ("base_ref", "refs/heads/false-main"),
    ),
)
def test_document_control_cli_refuses_false_candidate_branch_and_base_ref(
    tmp_path: Path, field: str, value: str
) -> None:
    repository, _, base_oid, _ = _make_fixture_repository(tmp_path)
    mutated_oid = _commit_record_field(repository, OWNERSHIP_PATH, field, value)

    mutated_bundle = compute_k0_a_control_bundle(repository, candidate_oid=mutated_oid)[
        "control_bundle_sha256"
    ]
    result = _run_cli(repository, mutated_oid, base_oid, str(mutated_bundle))

    assert result.returncode == 2
    assert "CANDIDATE_RECORD_BINDING_MISMATCH" in result.stderr
