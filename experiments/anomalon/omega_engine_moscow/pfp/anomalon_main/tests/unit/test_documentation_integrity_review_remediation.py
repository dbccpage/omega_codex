"""Regression tests for code review remediation findings 1-7 and architectural boundaries.
AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any

import pytest

from omega_engine_pfp.documentation_integrity.archive_lock_validation import (
    ERR_COVERAGE_NOT_ONE_TO_ONE,
    ArchiveLockValidator,
)
from omega_engine_pfp.documentation_integrity.configuration import (
    active_route_destinations,
    archive_record_destinations,
    load_contract,
    load_exemptions,
)
from omega_engine_pfp.documentation_integrity.content_validation import (
    MSG_LLMS_ONLY_CATALOGS,
    MSG_LLMS_RAW_ARCHIVE,
    LlmsValidator,
)
from omega_engine_pfp.documentation_integrity.domain import (
    Findings,
    get_documentation_paths,
)
from omega_engine_pfp.documentation_integrity.inventory import (
    InventoryManager,
)
from omega_engine_pfp.documentation_integrity.ledger_validation import (
    ERR_SOURCE_UNREADABLE,
    ERR_UNKNOWN_CLAIM,
    ERR_UNKNOWN_DISPOSITION,
    ERR_UNKNOWN_MAPPING_STATUS,
    LedgerPolicy,
    LedgerValidator,
)
from omega_engine_pfp.documentation_integrity.markdown_validation import (
    MSG_MERMAID_DESC_NEEDED,
    MarkdownValidator,
)
from omega_engine_pfp.documentation_integrity.runtime import (
    ConsoleOutput,
    HostDocumentationGateway,
    LocalFileSystem,
)
from omega_engine_pfp.documentation_integrity.source_discovery import (
    SourceDiscovery,
)
from omega_engine_pfp.domain.documentation_integrity.models import (
    DocumentationCommand,
    DocumentationPaths,
    FindingLedger,
    IntegrityRequest,
    InventoryOptions,
    ValidateOptions,
)


class DummyOutput:
    def __init__(self) -> None:
        self.emitted: list[FindingLedger] = []
        self.messages: list[str] = []

    def emit(self, findings: FindingLedger) -> None:
        self.emitted.append(findings)

    def info(self, message: str) -> None:
        self.messages.append(message)


# ---------------------------------------------------------------------------
# Finding 1: --repo-root determines which repository is read or modified
# ---------------------------------------------------------------------------


def test_finding_1_repo_root_constructs_isolated_paths(tmp_path: Path) -> None:
    repo_a = tmp_path / "repo_a"
    repo_b = tmp_path / "repo_b"
    repo_a.mkdir()
    repo_b.mkdir()

    paths_a = get_documentation_paths(repo_a)
    paths_b = get_documentation_paths(repo_b)

    assert paths_a.repo_root == repo_a.resolve()
    assert paths_b.repo_root == repo_b.resolve()
    assert paths_a.ledger_path != paths_b.ledger_path
    assert paths_a.ledger_path.is_relative_to(repo_a.resolve())
    assert paths_b.ledger_path.is_relative_to(repo_b.resolve())
    assert paths_a.archive_lock_path.is_relative_to(repo_a.resolve())
    assert paths_b.archive_lock_path.is_relative_to(repo_b.resolve())


def test_finding_1_write_inventory_targets_requested_repo_only(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    repo_a = tmp_path / "repo_a"
    repo_b = tmp_path / "repo_b"
    repo_a.mkdir()
    repo_b.mkdir()

    monkeypatch.setattr(
        "omega_engine_pfp.documentation_integrity.inventory.git_revision",
        lambda root: "mock-revision-abcdef",
    )

    paths_b = DocumentationPaths.from_repo_root(repo_b)
    contract: dict[str, Any] = {
        "documentation_stage": "foundation",
        "raw_archive_prefix": "archive/raw",
        "source_roots": [],
    }
    collector = InventoryManager()
    collector._write_inventory_documents(
        repo_root=repo_b,
        contract=contract,
        rows=[],
        archive=[],
        education=[],
        paths=paths_b,
    )

    # All generated files must exist in repo_b
    assert paths_b.ledger_path.exists()
    assert paths_b.migration_map_path.exists()
    assert paths_b.archive_lock_path.exists()
    assert paths_b.education_lock_path.exists()

    # Nothing written to repo_a
    paths_a = DocumentationPaths.from_repo_root(repo_a)
    assert not paths_a.ledger_path.exists()
    assert not paths_a.migration_map_path.exists()


# ---------------------------------------------------------------------------
# Finding 2: Malformed input does not escape Result boundary with TypeError
# ---------------------------------------------------------------------------


def test_finding_2_malformed_input_does_not_raise_type_error() -> None:
    validator = LedgerValidator()
    findings = Findings()
    contract: dict[str, Any] = {
        "dispositions": ["retain", "archive"],
        "claim_status": ["grounded", "unverified"],
    }
    policy = LedgerPolicy(
        allowed_dispositions=frozenset(["retain", "archive"]),
        allowed_claims=frozenset(["grounded", "unverified"]),
        controls=frozenset(),
        current={},
    )
    # Row contains unhashable list/dict for disposition, claim, and mapping status
    malformed_row: dict[str, Any] = {
        "source_path": "some/path.py",
        "primary_disposition": [],
        "claim_status": {},
        "mapping_status": [1, 2, 3],
        "authority_effect": "None",
    }
    # Must not raise TypeError
    validator._check_row_policy("some/path.py", malformed_row, policy, findings)

    assert any("Unknown disposition for some/path.py" in e for e in findings.errors)
    assert any("Unknown claim status for some/path.py" in e for e in findings.errors)
    assert any("Unknown or unfinished mapping status for some/path.py" in e for e in findings.errors)


def test_finding_2_gateway_catches_all_exceptions_at_result_boundary(tmp_path: Path) -> None:
    output = DummyOutput()
    gateway = HostDocumentationGateway(output, LocalFileSystem())

    # Point to nonexistent repo root with bad contract path
    request = IntegrityRequest(
        command=DocumentationCommand.VALIDATE,
        repo_root=tmp_path / "nonexistent",
        options=ValidateOptions(),
    )
    result = gateway.execute(request, "2026-10-28T00:00:00Z")

    assert result.is_err
    refusal = result.unwrap_err()
    assert refusal.code == "INTEGRITY_EXECUTION_FAILED"
    assert isinstance(refusal.message, str)


# ---------------------------------------------------------------------------
# Finding 3: Unreadable ordinary source cannot pass ledger validation
# ---------------------------------------------------------------------------


def test_finding_3_unreadable_source_fails_ledger_validation() -> None:
    validator = LedgerValidator()
    findings = Findings()
    row: dict[str, Any] = {
        "source_path": "omega_engine_pfp/critical_source.py",
        "entry_type": "file",
        "git_state": "tracked",
        "source_sha256": "abcdef1234567890abcdef1234567890abcdef1234567890abcdef1234567890",
    }
    # When source_discovery encounters an unreadable/blocked file, actual_hash is None
    policy = LedgerPolicy(
        allowed_dispositions=frozenset(),
        allowed_claims=frozenset(),
        controls=frozenset(),
        current={"omega_engine_pfp/critical_source.py": {"source_sha256": None}},
    )
    validator._check_row_hash("omega_engine_pfp/critical_source.py", row, policy, findings)

    assert any(
        ERR_SOURCE_UNREADABLE.format(path="omega_engine_pfp/critical_source.py") in e
        for e in findings.errors
    )


# ---------------------------------------------------------------------------
# Finding 4: Archive coverage enforces 1-to-1 relationship
# ---------------------------------------------------------------------------


def test_finding_4_archive_coverage_detects_duplicate_record_destinations(tmp_path: Path) -> None:
    doc_root = tmp_path / "documentation"
    doc_root.mkdir()
    shared_record = doc_root / "archive" / "records" / "shared.md"
    shared_record.parent.mkdir(parents=True)
    shared_record.write_text("# Shared Record\n", encoding="utf-8")

    manifest_file = doc_root / "archive" / "records" / "manifest.jsonl"
    entry1 = {
        "raw_path": "archive/raw/doc1.txt",
        "record_path": "archive/records/shared.md",
        "raw_sha256": "hash1",
    }
    entry2 = {
        "raw_path": "archive/raw/doc2.txt",
        "record_path": "archive/records/shared.md",  # duplicate destination!
        "raw_sha256": "hash2",
    }
    manifest_file.write_text(f"{json.dumps(entry1)}\n{json.dumps(entry2)}\n", encoding="utf-8")

    contract: dict[str, Any] = {
        "documentation_root": "documentation",
        "raw_archive_prefix": "documentation/archive/raw",
    }
    current = [
        {
            "source_path": "documentation/archive/raw/doc1.txt",
            "source_sha256": "hash1",
            "entry_type": "file",
            "size_bytes": 10,
        },
        {
            "source_path": "documentation/archive/raw/doc2.txt",
            "source_sha256": "hash2",
            "entry_type": "file",
            "size_bytes": 10,
        },
    ]
    paths = DocumentationPaths.from_repo_root(
        tmp_path,
        doc_root_parts=("documentation",),
        archive_manifest_parts=("archive", "records", "manifest.jsonl"),
    )
    validator = ArchiveLockValidator()
    findings = Findings()
    validator.check_archive_record_coverage(
        current=current,
        contract=contract,
        findings=findings,
        required=True,
        paths=paths,
    )

    assert any("not one-to-one" in e for e in findings.errors)
    assert any("shared.md" in e for e in findings.errors)


# ---------------------------------------------------------------------------
# Finding 5: Mermaid description validation is reachable
# ---------------------------------------------------------------------------


def test_finding_5_undescribed_mermaid_diagram_emits_error() -> None:
    validator = MarkdownValidator()
    findings = Findings()
    text = (
        "# Architecture\n\n"
        "```mermaid\n"
        "graph TD;\n"
        "A-->B;\n"
        "```\n\n"
        "Next paragraph without visual description.\n"
    )
    validator.check_visual_descriptions("docs/arch.md", text, findings)

    assert any(
        MSG_MERMAID_DESC_NEEDED.format(path="docs/arch.md") in e for e in findings.errors
    )


def test_finding_5_described_mermaid_diagram_passes() -> None:
    validator = MarkdownValidator()
    findings = Findings()
    text = (
        "# Architecture\n\n"
        "<!-- visual description: Architecture diagram showing component A routing into B -->\n"
        "```mermaid\n"
        "graph TD;\n"
        "A-->B;\n"
        "```\n"
    )
    validator.check_visual_descriptions("docs/arch.md", text, findings)

    assert not any(
        MSG_MERMAID_DESC_NEEDED.format(path="docs/arch.md") in e for e in findings.errors
    )


# ---------------------------------------------------------------------------
# Finding 6: llms.txt archive restriction cannot be bypassed with equivalent paths
# ---------------------------------------------------------------------------


def test_finding_6_llms_relative_archive_bypass_is_prevented(tmp_path: Path) -> None:
    doc_root = tmp_path / "docs"
    doc_root.mkdir()
    record_file = doc_root / "archive" / "records" / "shared.md"
    record_file.parent.mkdir(parents=True)
    record_file.write_text("# Record\n", encoding="utf-8")

    validator = LlmsValidator()

    # Direct archive path
    findings1 = Findings()
    validator.check_llms_target(1, "archive/records/shared.md", findings1, doc_root=doc_root)
    assert any(MSG_LLMS_ONLY_CATALOGS.format(line=1) in e for e in findings1.errors)

    # Relative path with ./ prefix
    findings2 = Findings()
    validator.check_llms_target(2, "./archive/records/shared.md", findings2, doc_root=doc_root)
    assert any(MSG_LLMS_ONLY_CATALOGS.format(line=2) in e for e in findings2.errors)

    # Path traversal with ..
    findings3 = Findings()
    validator.check_llms_target(3, "archive/records/../records/shared.md", findings3, doc_root=doc_root)
    assert any(MSG_LLMS_ONLY_CATALOGS.format(line=3) in e for e in findings3.errors)

    # Directory escape
    findings4 = Findings()
    validator.check_llms_target(4, "../escape.md", findings4, doc_root=doc_root)
    assert any(MSG_LLMS_RAW_ARCHIVE.format(line=4) in e for e in findings4.errors)


# ---------------------------------------------------------------------------
# Finding 7: Hash and size describe an immutable snapshot
# ---------------------------------------------------------------------------


def test_finding_7_sha256_file_with_size_single_pass(tmp_path: Path) -> None:
    sample = tmp_path / "sample.txt"
    content = b"hello documentation integrity world " * 1024
    sample.write_bytes(content)

    discovery = SourceDiscovery()
    digest, size = discovery.sha256_file_with_size(sample)

    assert size == len(content)
    assert digest == hashlib.sha256(content).hexdigest()


# ---------------------------------------------------------------------------
# Request Isolation: inventory --check does not mutate request options
# ---------------------------------------------------------------------------


def test_request_isolation_inventory_check_does_not_mutate_options(tmp_path: Path) -> None:
    output = DummyOutput()
    gateway = HostDocumentationGateway(output, LocalFileSystem())
    options = InventoryOptions(check=True, refresh_archive_lock=False)

    request = IntegrityRequest(
        command=DocumentationCommand.INVENTORY,
        repo_root=tmp_path,
        options=options,
    )
    paths = DocumentationPaths.from_repo_root(tmp_path)
    # Even if execution fails due to missing contract, options must remain unmodified
    contract: dict[str, Any] = {"documentation_stage": "foundation"}
    gateway._inventory(request, "2026-10-28T00:00:00Z", contract, paths=paths)

    assert request.options.check is True
    assert isinstance(request.options, InventoryOptions)
    assert not hasattr(request.options, "require_education_copies")
