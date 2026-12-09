"""Synthetic Git-object tests for the M1 contract reconciliation inventory."""

from __future__ import annotations

import hashlib
from pathlib import Path
import subprocess

import pytest

from anomalon.omega_engine.operations.use_cases.verification import (
    omega_contract_reconciliation as reconciliation,
)
from anomalon.omega_engine.operations.use_cases.verification.symbol_game_attack_surface import (
    CensusError,
)


GOV = "omega_engine_governance/contracts"
RUST = "omega_engine_governance/contracts/contract_canonical_definitions"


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


def _store(root: Path, path: str, data: bytes) -> None:
    oid = _git(root, "hash-object", "-w", "--stdin", data=data).strip()
    _git(
        root,
        "update-index",
        "-z",
        "--index-info",
        data=b"100644 " + oid + b"\t" + path.encode("utf-8") + b"\0",
    )


def _commit(root: Path, message: str = "contract fixture") -> str:
    _git(
        root,
        "-c",
        "user.name=Contract reconciliation fixture",
        "-c",
        "user.email=contract-reconciliation@example.invalid",
        "-c",
        "commit.gpgsign=false",
        "-c",
        f"core.hooksPath={root / 'disabled-fixture-hooks'}",
        "commit",
        "-m",
        message,
    )
    return _git(root, "rev-parse", "HEAD").decode("ascii").strip()


def _contract(schema: str, contract_id: str, title: str) -> bytes:
    return (
        f"schema_version: {schema}\n"
        f"contract_id: {contract_id}\n"
        f"title: {title}\n"
    ).encode("utf-8")


@pytest.fixture
def fixture_repo(tmp_path: Path) -> tuple[Path, str, dict[str, bytes]]:
    root = tmp_path / "repo"
    root.mkdir()
    _git(root, "init", "--initial-branch=main")

    identical = _contract(
        "omega.contract.v1", "urn:omega:test:identical:v1.0.0", "Identical"
    )
    files = {
        f"{GOV}/identical.contract.yaml": identical,
        f"{RUST}/copy-with-another-name.contract.yaml": identical,
        f"{GOV}/conflict.contract.yaml": _contract(
            "omega.contract.v1", "urn:omega:test:conflict:v1.0.0", "Governance"
        ),
        f"{RUST}/conflict-copy.contract.yaml": _contract(
            "omega.contract.v1", "urn:omega:test:conflict:v1.0.0", "Rust local"
        ),
        f"{GOV}/v2.contract.yaml": _contract(
            "omega.contract.v2", "urn:omega:test:v2:v2.0.0", "V2"
        ),
        f"{RUST}/rust-only.contract.yaml": _contract(
            "omega.file_contract.v1",
            "urn:omega:test:rust-file:file:v1.0.0",
            "Rust file",
        ),
        f"{GOV}/validator_rules.yaml": (
            b"schema_version: omega.validator_rules.v1\nrules: []\n"
        ),
        f"{GOV}/missing-version.yaml": (
            b"packet_id: urn:omega:test:packet:v1.0.0\ntitle: Packet\n"
        ),
        f"{GOV}/duplicate-key.contract.yaml": (
            b"schema_version: omega.contract.v1\n"
            b"contract_id: urn:omega:test:first:v1.0.0\n"
            b"contract_id: urn:omega:test:erased:v1.0.0\n"
            b"title: Duplicate identity key\n"
        ),
        f"{RUST}/malformed.yaml": b"schema_version: [unterminated\n",
    }
    for path, data in files.items():
        _store(root, path, data)
    return root, _commit(root), files


def _documents(
    inventory: reconciliation.ReconciliationInventory,
) -> dict[str, dict]:
    return {str(row["path"]): dict(row) for row in inventory.documents}


def _identities(
    inventory: reconciliation.ReconciliationInventory,
) -> dict[str, dict]:
    return {str(row["contract_id"]): dict(row) for row in inventory.identities}


def test_every_yaml_uses_exact_git_blob_bytes(fixture_repo) -> None:
    root, commit, files = fixture_repo
    inventory = reconciliation.build_inventory(root, commit)
    documents = _documents(inventory)

    assert set(documents) == set(files)
    for path, raw in files.items():
        assert documents[path]["raw_sha256"] == hashlib.sha256(raw).hexdigest()
        assert documents[path]["byte_count"] == len(raw)
        expected_oid = _git(root, "rev-parse", f"{commit}:{path}")
        assert documents[path]["blob_oid"] == expected_oid.decode("ascii").strip()
    assert inventory.header["baseline_commit"] == commit
    assert inventory.header["authority_effect"] == "None"
    assert inventory.header["migration_state"] == "DECISION_QUEUE_ONLY"


def test_contract_id_comparison_preserves_duplicates_and_conflicts(
    fixture_repo,
) -> None:
    root, commit, _ = fixture_repo
    identities = _identities(reconciliation.build_inventory(root, commit))

    duplicate = identities["urn:omega:test:identical:v1.0.0"]
    assert duplicate["comparison"] == "BYTE_IDENTICAL_DUPLICATE"
    assert duplicate["decision_state"] == "OPEN_DEDUPLICATION_REVIEW"
    assert duplicate["corpora"] == ["governance", "rust_local"]
    assert len(duplicate["locations"]) == 2
    assert duplicate["selected_location"] is None
    assert duplicate["automatic_action"] == "NONE"

    conflict = identities["urn:omega:test:conflict:v1.0.0"]
    assert conflict["comparison"] == "BYTE_DIFFERENT_RECONCILIATION_REQUIRED"
    assert conflict["decision_state"] == "OPEN_BYTE_DIFFERENCE_RECONCILIATION"
    assert conflict["authority_precedence"] == (
        "GOVERNANCE_FAVORED_REVIEW_REQUIRED"
    )
    assert len(conflict["raw_sha256s"]) == 2
    assert {row["corpus"] for row in conflict["locations"]} == {
        "governance",
        "rust_local",
    }


def test_schema_dispatch_names_errors_without_promoting_references(
    fixture_repo,
) -> None:
    root, commit, _ = fixture_repo
    inventory = reconciliation.build_inventory(root, commit)
    documents = _documents(inventory)

    malformed = documents[f"{RUST}/malformed.yaml"]
    assert malformed["schema_classification"] == "UNPARSEABLE_YAML"
    assert malformed["review_state"] == "PARSE_REFUSED"
    assert {error["code"] for error in malformed["errors"]} == {
        "YAML_PARSE_FAILED"
    }

    duplicate_key = documents[f"{GOV}/duplicate-key.contract.yaml"]
    assert duplicate_key["schema_classification"] == "UNPARSEABLE_YAML"
    assert duplicate_key["review_state"] == "PARSE_REFUSED"
    assert duplicate_key["contract_id"] is None
    assert {error["code"] for error in duplicate_key["errors"]} == {
        "YAML_DUPLICATE_KEY"
    }

    missing = documents[f"{GOV}/missing-version.yaml"]
    assert missing["identity_field"] == "packet_id"
    assert missing["schema_classification"] == "MISSING_SCHEMA_REVIEW_REQUIRED"
    assert missing["review_state"] == "REFERENCE_REVIEW_REQUIRED_NOT_VALIDATED"
    assert missing["validated_reference"] is False
    assert "SCHEMA_VERSION_MISSING" in {
        error["code"] for error in missing["errors"]
    }

    unsupported = documents[f"{GOV}/validator_rules.yaml"]
    assert unsupported["schema_classification"] == (
        "UNSUPPORTED_SCHEMA_REVIEW_REQUIRED"
    )
    assert unsupported["review_state"] == (
        "REFERENCE_REVIEW_REQUIRED_NOT_VALIDATED"
    )
    assert unsupported["validated_reference"] is False
    assert "SCHEMA_VERSION_UNSUPPORTED" in {
        error["code"] for error in unsupported["errors"]
    }


def test_v2_is_accounted_without_v1_projection_claim(fixture_repo) -> None:
    root, commit, _ = fixture_repo
    inventory = reconciliation.build_inventory(root, commit)
    documents = _documents(inventory)
    identities = _identities(inventory)

    v2 = documents[f"{GOV}/v2.contract.yaml"]
    assert v2["schema_classification"] == "SUPPORTED_OMEGA_CONTRACT_V2"
    assert v2["behavioral_validation"] == "NOT_PERFORMED"
    assert identities["urn:omega:test:v2:v2.0.0"]["v2_to_v1_projection"] == (
        "REFUSED_NO_V2_TO_V1_POLICY"
    )
    assert inventory.header["v2_to_v1_projection"] == "NOT_IMPLEMENTED"


def test_render_is_deterministic_and_check_requires_external_baseline(
    fixture_repo, tmp_path: Path,
) -> None:
    root, before, _ = fixture_repo
    first = reconciliation.build_inventory(root, before)
    assert reconciliation.render_inventory(first) == reconciliation.render_inventory(
        reconciliation.build_inventory(root, before)
    )
    rendered = reconciliation.render_inventory(first)
    assert not rendered.startswith(b"\xef\xbb\xbf")
    assert b"\r\n" not in rendered
    assert rendered.endswith(b"\n")

    destination = tmp_path / "contract-reconciliation.json"
    written = reconciliation.write_inventory(root, before, destination)
    assert written == first
    assert reconciliation.load_inventory(destination) == first
    assert reconciliation.check_inventory(root, before, destination) == first

    _store(
        root,
        f"{GOV}/new.contract.yaml",
        _contract("omega.contract.v1", "urn:omega:test:new:v1.0.0", "New"),
    )
    after = _commit(root, "add contract")
    with pytest.raises(CensusError, match="stale baseline"):
        reconciliation.check_inventory(root, after, destination)


def test_output_cannot_overwrite_either_corpus(fixture_repo) -> None:
    root, commit, _ = fixture_repo
    with pytest.raises(CensusError, match="refuses to write inside a corpus"):
        reconciliation.write_inventory(
            root, commit, Path(f"{GOV}/reconciliation.json")
        )


def test_shipped_inventory_matches_the_external_pinned_baseline() -> None:
    root = Path(__file__).resolve().parents[3]
    inventory = reconciliation.check_inventory(
        root, "a85c7e13ea7411b7d6ecc1af2181e4301df6cd1e",
        Path("anomalon/omega_engine/operations/receipts/historical_evidence_20261011/omega_campaign/contract_reconciliation_20260904.json"),
    )
    assert inventory.header["migration_state"] == "DECISION_QUEUE_ONLY"
    assert inventory.header["behavioral_validation"] == "NOT_PERFORMED"
