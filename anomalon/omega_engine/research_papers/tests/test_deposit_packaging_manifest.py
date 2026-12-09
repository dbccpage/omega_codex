"""Deposit manifests bind shipped bytes and PDF compilation fails closed."""

from __future__ import annotations

import hashlib
import shutil
import subprocess
import zipfile
from pathlib import Path

from anomalon.omega_engine.research_papers.domain.models.paper_spec import EADCAddress, PaperSpecification
from anomalon.omega_engine.research_papers.infrastructure.persistence.deposit_envelope_builder import (
    DepositEnvelopeBuilder,
)
from anomalon.omega_engine.research_papers.use_cases.deposit_packaging import DepositPackagingService


def _package(tmp_path: Path):
    source = tmp_path / "pkg"
    source.mkdir()
    (source / "paper.md").write_text("# P\n", encoding="utf-8")
    paper = PaperSpecification(
        paper_id="PAPER_001",
        title="T",
        eadc_address=EADCAddress.parse("EA:005.coda.001"),
        authors=("A",),
        abstract="An abstract.",
    )
    target = tmp_path / "out" / "deposit.zip"
    receipt = DepositPackagingService(DepositEnvelopeBuilder()).package(paper, str(source), str(target))
    rows = [line.split("  ", 1) for line in (source / "SHA256SUMS").read_text(encoding="utf-8").splitlines()]
    return source, target, receipt, rows


def test_manifest_lists_exactly_the_archived_files(tmp_path: Path) -> None:
    _, target, _, rows = _package(tmp_path)
    with zipfile.ZipFile(target) as archive:
        members = sorted(archive.namelist())
    assert members == ["SHA256SUMS", "paper.md", "zenodo_metadata.json"]
    assert [path for _, path in rows] == ["paper.md", "zenodo_metadata.json"]


def test_manifest_digests_match_archived_bytes(tmp_path: Path) -> None:
    _, target, _, rows = _package(tmp_path)
    with zipfile.ZipFile(target) as archive:
        assert len(rows) == 2
        assert [digest for digest, path in rows] == [
            hashlib.sha256(archive.read(path)).hexdigest() for _, path in rows
        ]


def test_receipt_counts_the_manifest_lines(tmp_path: Path) -> None:
    _, _, receipt, rows = _package(tmp_path)
    assert receipt.manifest_file_count == len(rows) == 2


def test_compile_pdf_refuses_without_a_compiler(tmp_path: Path, monkeypatch) -> None:
    monkeypatch.setattr(shutil, "which", lambda cmd: None)
    output = tmp_path / "paper.pdf"
    outcome = DepositEnvelopeBuilder().compile_pdf("# hi\n", str(output))
    assert outcome.code == "PDF_COMPILER_UNAVAILABLE"
    assert outcome.exit_status is None
    assert not output.exists()


def test_compile_pdf_refuses_non_pdf_output(tmp_path: Path, monkeypatch) -> None:
    monkeypatch.setattr(shutil, "which", lambda cmd: cmd)

    def compile_invalid(args, **kwargs):
        Path(args[args.index("--output") + 1]).write_bytes(b"not a pdf")
        return subprocess.CompletedProcess(args, 0)

    monkeypatch.setattr(subprocess, "run", compile_invalid)
    output = tmp_path / "paper.pdf"
    outcome = DepositEnvelopeBuilder().compile_pdf("# hi\n", str(output))
    assert outcome.code == "PDF_OUTPUT_NOT_PDF"
    assert outcome.exit_status == 0
    assert not output.exists()


def test_compile_failure_preserves_existing_output(tmp_path: Path, monkeypatch) -> None:
    monkeypatch.setattr(shutil, "which", lambda cmd: cmd)
    monkeypatch.setattr(subprocess, "run", lambda args, **kwargs: subprocess.CompletedProcess(args, 17))
    output = tmp_path / "paper.pdf"
    output.write_bytes(b"previous")
    outcome = DepositEnvelopeBuilder().compile_pdf("# hi\n", str(output))
    assert outcome.code == "PDF_COMPILE_FAILED"
    assert outcome.exit_status == 17
    assert output.read_bytes() == b"previous"


def test_compile_timeout_preserves_existing_output(tmp_path: Path, monkeypatch) -> None:
    monkeypatch.setattr(shutil, "which", lambda cmd: cmd)

    def timeout(args, **kwargs):
        raise subprocess.TimeoutExpired(args, 120)

    monkeypatch.setattr(subprocess, "run", timeout)
    output = tmp_path / "paper.pdf"
    output.write_bytes(b"previous")
    outcome = DepositEnvelopeBuilder().compile_pdf("# hi\n", str(output))
    assert outcome.code == "PDF_COMPILE_FAILED"
    assert outcome.exit_status is None
    assert output.read_bytes() == b"previous"


def test_compile_pdf_publishes_validated_output(tmp_path: Path, monkeypatch) -> None:
    monkeypatch.setattr(shutil, "which", lambda cmd: cmd)
    pdf = b"%PDF-1.4\nsynthetic\n%%EOF\n"

    def compile_valid(args, **kwargs):
        Path(args[args.index("--output") + 1]).write_bytes(pdf)
        return subprocess.CompletedProcess(args, 0)

    monkeypatch.setattr(subprocess, "run", compile_valid)
    output = tmp_path / "paper.pdf"
    outcome = DepositEnvelopeBuilder().compile_pdf("# hi\n", str(output))
    assert outcome.code == "PDF_COMPILED"
    assert outcome.exit_status == 0
    assert output.read_bytes() == pdf
