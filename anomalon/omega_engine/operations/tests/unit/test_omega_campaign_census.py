"""Discriminating Git-object tests and custody of the shipped M0 census."""

from __future__ import annotations

import copy
import hashlib
import json
import subprocess
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.verification import (
    omega_campaign_census as census,
)
from anomalon.omega_engine.operations.use_cases.verification import (
    symbol_game_attack_surface as original_census,
)
from anomalon.omega_engine.operations.use_cases.verification.symbol_game_attack_surface import (
    CensusError,
    Manifest,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
SHIPPED_CENSUS = Path(
    "anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/baseline_20260904.jsonl"
)
CAMPAIGN_BASELINE = "a85c7e13ea7411b7d6ecc1af2181e4301df6cd1e"


def _git(root: Path, *args: str, data: bytes | None = None) -> bytes:
    result = subprocess.run(
        ["git", *args],
        cwd=root,
        input=data,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=True,
    )
    return result.stdout


def _store(root: Path, path: str, data: bytes, mode: str = "100644") -> None:
    oid = _git(root, "hash-object", "-w", "--stdin", data=data).strip()
    # Ordinary fixture paths can use the index. Windows rejects control
    # characters there even with -z; that case uses mktree below.
    _git(
        root,
        "update-index",
        "-z",
        "--index-info",
        data=(
            mode.encode("ascii") + b" " + oid + b"\t"
            + path.encode("utf-8") + b"\0"
        ),
    )


def _commit(root: Path) -> str:
    _git(
        root,
        "-c", "user.name=Campaign census fixture",
        "-c", "user.email=campaign-census@example.invalid",
        "-c", "commit.gpgsign=false",
        "-c", f"core.hooksPath={root / 'disabled-fixture-hooks'}",
        "commit", "-m", "fixture objects",
    )
    return _git(root, "rev-parse", "HEAD").decode("ascii").strip()


def _tree_with_files(
    root: Path, parent: str, directory: str, files: dict[str, bytes],
) -> str:
    """Replace one top-level subtree without using the index or checkout."""

    def entries(revision: str) -> dict[bytes, bytes]:
        result = {}
        for row in _git(root, "ls-tree", "-z", revision).split(b"\0"):
            if row:
                metadata, name = row.split(b"\t", 1)
                result[name] = metadata
        return result

    def tree(rows: dict[bytes, bytes]) -> str:
        wire = b"".join(
            metadata + b"\t" + name + b"\0"
            for name, metadata in sorted(rows.items())
        )
        return _git(root, "mktree", "-z", data=wire).decode("ascii").strip()

    subtree = entries(f"{parent}:{directory}")
    for name, data in files.items():
        assert "/" not in name and chr(0) not in name
        oid = _git(root, "hash-object", "-w", "--stdin", data=data).strip()
        subtree[name.encode("utf-8")] = b"100644 blob " + oid
    top = entries(parent)
    top[directory.encode("utf-8")] = (
        b"040000 tree " + tree(subtree).encode("ascii")
    )
    return _git(
        root,
        "-c", "user.name=Campaign census fixture",
        "-c", "user.email=campaign-census@example.invalid",
        "-c", "commit.gpgsign=false",
        "commit-tree", tree(top), "-p", parent,
        data=b"Tree fixture with uncheckoutable names\n",
    ).decode("ascii").strip()


@pytest.fixture
def fixture_repo(tmp_path: Path) -> tuple[Path, str, dict[str, bytes]]:
    root = tmp_path / "repo"
    root.mkdir()
    _git(root, "init", "--initial-branch=main")
    files = {
        "omega_engine_governance/contracts/core.json": (
            b'{"authority_effect":"None"}\n'
        ),
        "omega_engine_governance/opaque.bin": b"\x00\xff\x80\r\n",
        "omega_engine/crates/legacy.rs": b"pub fn legacy() {}\n",
        "omega_engine/crates/legacy.py": b"VALUE = 1\n",
        "anomalon/omega_engine/pfp/core.py": b"from shared.helper import VALUE\n",
        "shared/helper.py": b"from shared.leaf import VALUE\n",
        "shared/leaf.py": b"VALUE = 7\n",
        "omega_engine_woland/core.py": b"from shared.helper import VALUE\n",
        "external/woland_caller.py": b"from omega_engine_woland.core import VALUE\n",
        "omega_engine_woland/stage/artifact.txt": (
            b"whole root, with no reference marker\n"
        ),
        "anomalon/omega_engine/os/artifact.txt": b"whole root\n",
        "anomalon/omega_engine/operads/artifact.txt": b"whole root\n",
        "omega_engine_agentic_research_swarm/infrastructure/providers/gateway.py": (
            b"from host_support.helpers import READY\n"
        ),
        "omega_engine_agentic_research_swarm/disconnected.txt": (
            b"standalone content with no dependency links\n"
        ),
        "host_support/helpers.py": b"READY = True\n",
        "external/provider_adapter.py": b"from host_support.helpers import READY\n",
        ".agents/AGENTS.md": b"Fixture governance.\n",
        ".github/workflows/campaign.yml": (
            b"jobs:\n  census:\n    steps:\n"
            b"      - run: python tools/generate_contract.py\n"
        ),
        "tools/generate_contract.py": (
            b'SOURCE = "omega_engine_governance/contracts/core.json"\n'
        ),
        "omega_engine/crates_rs/Cargo.toml": (
            b'[workspace]\nmembers = ["a", "b"]\n'
        ),
        "omega_engine/crates_rs/a/Cargo.toml": (
            b'[package]\nname = "a"\nversion = "0.1.0"\n'
            b'[dependencies]\nshared = { path = "../../../tools/shared" }\n'
        ),
        "omega_engine/crates_rs/a/src/lib.rs": (
            b'mod worker;\npub const SCHEMA: &str = include_str!("../schema.json");\n'
        ),
        "omega_engine/crates_rs/a/src/worker.rs": (
            b"pub const READY: bool = true;\n"
        ),
        "omega_engine/crates_rs/a/schema.json": b'{"type":"string"}\n',
        "omega_engine/crates_rs/a/build.rs": (
            b'include!("../contract_shapes_build.rs");\n'
        ),
        "omega_engine/crates_rs/contract_shapes_build.rs": b"fn main() {}\n",
        "omega_engine/crates_rs/b/Cargo.toml": (
            b'[package]\nname = "b"\nversion = "0.1.0"\n'
        ),
        "omega_engine/crates_rs/b/src/lib.rs": b"pub fn b() {}\n",
        "omega_engine/crates_rs/non_code_asset.dat": b"all workspace files\n",
        "tools/shared/Cargo.toml": (
            b'[package]\nname = "shared"\nversion = "0.1.0"\n'
        ),
        "tools/shared/src/lib.rs": b"pub fn shared() {}\n",
        "external/orphan.rs": b"pub fn unreferenced() {}\n",
        "unrelated.txt": b"outside the declared scope and dependency graph\n",
    }
    for path, data in files.items():
        _store(root, path, data)
    _store(
        root, "omega_engine_governance/contract-link", b"contracts/core.json",
        "120000",
    )
    return root, _commit(root), files


def _records(manifest: Manifest) -> dict[str, dict]:
    return {record["path"]: dict(record) for record in manifest.files}


def test_whole_roots_and_static_dependencies_are_included(fixture_repo) -> None:
    root, commit, files = fixture_repo
    manifest = census.build_manifest(root, commit)
    records = _records(manifest)
    assert set(files) - {"unrelated.txt"} <= records.keys()
    assert "unrelated.txt" not in records
    assert {"kind": "python_import", "target": "shared/leaf.py"} in records[
        "shared/helper.py"
    ]["dependency_edges"]
    workflow_edges = records[".github/workflows/campaign.yml"]["dependency_edges"]
    assert {
        "kind": "workflow_path", "target": "tools/generate_contract.py",
    } in workflow_edges
    assert {
        "kind": "generator_path",
        "target": "omega_engine_governance/contracts/core.json",
    } in records["tools/generate_contract.py"]["dependency_edges"]
    assert {
        "kind": "rust_include",
        "target": "omega_engine/crates_rs/a/schema.json",
    } in records["omega_engine/crates_rs/a/src/lib.rs"]["dependency_edges"]
    assert {
        "kind": "rust_module",
        "target": "omega_engine/crates_rs/a/src/worker.rs",
    } in records["omega_engine/crates_rs/a/src/lib.rs"]["dependency_edges"]
    assert {
        "kind": "rust_path_dependency", "target": "tools/shared/Cargo.toml",
    } in records["omega_engine/crates_rs/a/Cargo.toml"]["dependency_edges"]


def test_all_rust_and_workspace_counts_use_independent_tree_oracles(
    fixture_repo,
) -> None:
    root, commit, _ = fixture_repo
    manifest = census.build_manifest(root, commit)
    tree_bytes = _git(root, "ls-tree", "-r", "-z", "--name-only", commit)
    tree_paths = {
        token.decode("utf-8") for token in tree_bytes.split(b"\0")
        if token
    }
    rust_paths = {path for path in tree_paths if path.endswith(".rs")}
    recorded_rust = {
        record["path"] for record in manifest.files
        if record["path"].endswith(".rs")
    }
    assert recorded_rust == rust_paths
    external = {
        path for path in rust_paths
        if not path.startswith("omega_engine/crates_rs/")
    }
    counts = manifest.header["campaign_counts"]
    assert counts["repository_rust_files"] == len(rust_paths)
    assert manifest.header["campaign_counts"]["external_rust_files"] == len(external)
    assert manifest.header["workspace_member_counts"] == {
        "omega_engine/crates_rs/Cargo.toml": 2,
    }
    assert manifest.header["cargo_workspaces"][0]["resolved_declared_member_paths"] == [
        "omega_engine/crates_rs/a/Cargo.toml", "omega_engine/crates_rs/b/Cargo.toml",
    ]
    workspace = manifest.header["cargo_workspaces"][0]
    assert workspace["effective_cargo_membership_state"] == "NOT_EVALUATED"


def test_complete_oears_and_absent_future_roots_are_explicit(fixture_repo) -> None:
    root, commit, files = fixture_repo
    manifest = census.build_manifest(root, commit)
    records = _records(manifest)
    path = "omega_engine_agentic_research_swarm/disconnected.txt"
    assert records[path]["owner"] == "oears"
    assert manifest.header["scope_counts"]["oears"] == sum(
        path.startswith("omega_engine_agentic_research_swarm/") for path in files
    )
    assert manifest.header["scope_states"]["oears"] == "PRESENT"
    assert manifest.header["scope_states"]["providers"] == "ABSENT_AT_BASELINE"
    assert manifest.header["scope_states"]["bulgakov"] == "ABSENT_AT_BASELINE"
    absent_finding = next(
        finding for finding in manifest.header["findings"]
        if finding["finding_id"] == "PRIMARY_SCOPE_ABSENT"
    )
    assert absent_finding["state"] == "OPEN"


def test_new_unconnected_rust_file_is_included_and_old_baseline_is_refused(
    fixture_repo, tmp_path,
) -> None:
    root, before, _ = fixture_repo
    destination = tmp_path / "census.jsonl"
    original = census.write_manifest(root, before, destination)
    _store(root, "new_external/unconnected.rs", b"pub fn newly_arrived() {}\n")
    after = _commit(root)
    updated = census.build_manifest(root, after)
    assert "new_external/unconnected.rs" in _records(updated)
    previous_count = original.header["campaign_counts"]["external_rust_files"]
    assert updated.header["campaign_counts"]["external_rust_files"] == (
        previous_count + 1
    )
    with pytest.raises(CensusError, match="stale baseline"):
        census.check_manifest(root, after, destination)
    checked = census.check_manifest(root, before, destination)
    assert checked.header["baseline_commit"] == before


def test_raw_blob_hash_size_and_mode_ignore_dirty_or_absent_checkout(
    fixture_repo,
) -> None:
    root, commit, files = fixture_repo
    dirty = root / "shared/leaf.py"
    dirty.parent.mkdir(parents=True)
    dirty.write_bytes(b"VALUE = 999\r\n")
    (root / "untracked.rs").write_bytes(b"pub fn not_committed() {}\n")
    records = _records(census.build_manifest(root, commit))
    for path in ("shared/leaf.py", "omega_engine_governance/opaque.bin"):
        assert records[path]["sha256"] == hashlib.sha256(files[path]).hexdigest()
        assert records[path]["byte_count"] == len(files[path])
        expected_oid = _git(root, "rev-parse", f"{commit}:{path}")
        assert records[path]["blob_oid"] == expected_oid.decode("ascii").strip()
    assert records["omega_engine_governance/contract-link"]["mode"] == "120000"
    assert "untracked.rs" not in records


def test_nul_delimited_tree_retains_nonascii_spaces_tabs_and_newlines(
    fixture_repo,
) -> None:
    root, parent, _ = fixture_repo
    names = [
        "external/λ Ω.rs",
        f"external/tab{chr(9)}name.rs",
        f"external/line{chr(10)}break.rs",
    ]
    assert chr(9) in names[1] and chr(10) in names[2]
    commit = _tree_with_files(
        root, parent, "external",
        {
            path.removeprefix("external/"): b"pub fn named() {}\n"
            for path in names
        },
    )
    # Establish the subject independently before asking the census to read it.
    raw_paths = _git(root, "ls-tree", "-r", "-z", "--name-only", commit)
    git_paths = {
        path.decode("utf-8") for path in raw_paths.split(b"\0") if path
    }
    assert set(names) <= git_paths
    manifest = census.build_manifest(root, commit)
    assert set(names) <= _records(manifest).keys()
    paths = [record["path"] for record in manifest.files]
    assert paths == sorted(paths, key=lambda path: path.encode("utf-8"))
    encoded = census.render_manifest(manifest)
    assert b"\r\n" not in encoded
    assert not encoded.startswith(b"\xef\xbb\xbf")
    assert encoded.endswith(b"\n")
    assert len(encoded.splitlines()) == len(manifest.files) + 1


def test_byte_output_is_deterministic(fixture_repo) -> None:
    root, commit, _ = fixture_repo
    first = census.render_manifest(census.build_manifest(root, commit))
    second = census.render_manifest(census.build_manifest(root, commit))
    assert first == second


def test_optional_selection_preserves_original_defaults(fixture_repo) -> None:
    root, commit, _ = fixture_repo
    implicit = original_census.build_manifest(root, commit)
    explicit = original_census.build_manifest(
        root, commit,
        primary_scopes=original_census.PRIMARY_SCOPES,
        extra_seed_paths=(),
    )
    assert original_census.render_manifest(implicit) == (
        original_census.render_manifest(explicit)
    )
    assert "external/orphan.rs" not in _records(implicit)
    assert "external/orphan.rs" in _records(census.build_manifest(root, commit))
    with pytest.raises(CensusError, match="extra seed paths are missing"):
        original_census.build_manifest(
            root, commit, extra_seed_paths=("not-in-tree.rs",)
        )


@pytest.mark.parametrize(
    ("field", "value", "message"),
    [
        ("sha256", "", "SHA-256"),
        ("blob_oid", "", "blob OID"),
        ("mode", "100664", "mode is invalid"),
        ("owner", "", "owner is invalid"),
        (
            "behavioral_review_state", "PASSED",
            "behavioral_review_state is invalid",
        ),
        ("migration_disposition", "APPROVED", "migration_disposition is invalid"),
        ("finding_ids", [], "finding_ids is invalid"),
    ],
)
def test_missing_hashes_or_promoted_review_claims_are_rejected(
    fixture_repo, field, value, message,
) -> None:
    root, commit, _ = fixture_repo
    manifest = census.build_manifest(root, commit)
    rows = copy.deepcopy(list(manifest.files))
    rows[0][field] = value
    with pytest.raises(CensusError, match=message):
        census.validate_manifest(Manifest(manifest.header, tuple(rows)))


def test_duplicate_paths_and_invalid_edges_are_rejected(fixture_repo) -> None:
    root, commit, _ = fixture_repo
    manifest = census.build_manifest(root, commit)
    rows = copy.deepcopy(list(manifest.files))
    rows.insert(1, copy.deepcopy(rows[0]))
    with pytest.raises(CensusError, match="unique"):
        census.validate_manifest(Manifest(manifest.header, tuple(rows)))
    rows = copy.deepcopy(list(manifest.files))
    rows[0]["dependency_edges"].append({
        "kind": "python_import", "target": "missing.py",
    })
    with pytest.raises(CensusError, match="dependency target is missing"):
        census.validate_manifest(Manifest(manifest.header, tuple(rows)))
    rows = tuple(
        record for record in manifest.files if record["path"] != "shared/leaf.py"
    )
    with pytest.raises(CensusError, match="dependency target is missing"):
        census.validate_manifest(Manifest(manifest.header, rows))


def test_stale_file_bytes_and_workspace_counts_are_rejected(
    fixture_repo, tmp_path,
) -> None:
    root, commit, _ = fixture_repo
    manifest = census.build_manifest(root, commit)
    rows = copy.deepcopy(list(manifest.files))
    rows[0]["sha256"] = "0" * 64
    destination = tmp_path / "stale.jsonl"
    destination.write_bytes(
        census.render_manifest(Manifest(manifest.header, tuple(rows)))
    )
    with pytest.raises(CensusError, match="stale or non-canonical"):
        census.check_manifest(root, commit, destination)
    header = copy.deepcopy(manifest.header)
    header["workspace_member_counts"]["omega_engine/crates_rs/Cargo.toml"] += 1
    with pytest.raises(CensusError, match="workspace summary counts disagree"):
        census.validate_manifest(Manifest(header, manifest.files))


def test_missing_baseline_census_and_zero_corpus_refuse(fixture_repo, tmp_path) -> None:
    root, commit, _ = fixture_repo
    with pytest.raises(CensusError, match="baseline commit is missing"):
        census.build_manifest(root, "f" * 40)
    with pytest.raises(CensusError, match="shipped campaign census is missing"):
        census.check_manifest(root, commit, tmp_path / "missing.jsonl")
    empty = tmp_path / "zero-corpus"
    empty.mkdir()
    _git(empty, "init", "--initial-branch=main")
    _store(empty, "unrelated.txt", b"nothing in scope\n")
    with pytest.raises(CensusError, match="found zero files"):
        census.build_manifest(empty, _commit(empty))


def test_success_keeps_review_and_migration_findings_open(
    fixture_repo, tmp_path, capsys,
) -> None:
    root, commit, _ = fixture_repo
    path = tmp_path / "census.jsonl"
    args = ["--root", str(root), "--baseline", commit, "--output", str(path)]
    assert census.main(["generate", *args]) == 0
    capsys.readouterr()
    assert census.main(["check", *args]) == 0
    result = json.loads(capsys.readouterr().out)
    assert result["integrity"] == "PASS"
    assert result["behavioral_review"] == "PENDING"
    assert result["migration_decisions"] == "OPEN"
    assert result["authority_effect"] == "None"
    manifest = census.load_manifest(path)
    assert all(
        finding["state"] == "OPEN" for finding in manifest.header["findings"]
    )
    external = _records(manifest)["external/orphan.rs"]
    assert external["migration_disposition"] == "UNDECIDED_EXTERNAL_RUST"
    header = copy.deepcopy(manifest.header)
    header["findings"] = []
    with pytest.raises(CensusError, match="preserve open review obligations"):
        census.validate_manifest(Manifest(header, manifest.files))


def test_shipped_campaign_census_rebuilds_without_regenerating_it() -> None:
    manifest = census.check_manifest(REPO_ROOT, CAMPAIGN_BASELINE, SHIPPED_CENSUS)
    assert manifest.header["baseline_commit"] == CAMPAIGN_BASELINE
    assert manifest.header["authority_effect"] == "None"
    assert manifest.header["counts"]["included_files"] > 0
    assert manifest.header["behavioral_review_state"] == "PENDING"
