from __future__ import annotations

from pathlib import Path

from omega_engine_governance.infrastructure.contract_enforcement.import_boundary.filesystem import (
    audit_contract_import_boundary,
)
from omega_engine_governance.infrastructure.contract_enforcement.import_boundary.reports import (
    ImportBoundaryViolation,
)


def test_injected_reader_scans_virtual_source_without_disk_coupling(
    tmp_path: Path,
) -> None:
    virtual_path = tmp_path / "virtual.py"
    discovered: list[Path] = []
    read: list[Path] = []

    def discover(root: Path) -> tuple[list[Path], list[ImportBoundaryViolation]]:
        discovered.append(root)
        return [virtual_path], []

    def read_source(path: Path) -> str:
        read.append(path)
        return "import omega_contracts.binding\n"

    report = audit_contract_import_boundary(
        tmp_path,
        discover_paths=discover,
        read_source=read_source,
    )

    assert discovered == [tmp_path.resolve()]
    assert read == [virtual_path]
    assert report.scanned_files == 1
    assert [(item.code, item.target) for item in report.violations] == [
        ("FORBIDDEN_IMPORT", "omega_contracts.binding")
    ]


def test_injected_reader_failure_returns_typed_refusal(tmp_path: Path) -> None:
    virtual_path = tmp_path / "unreadable.py"

    def discover(root: Path) -> tuple[list[Path], list[ImportBoundaryViolation]]:
        del root
        return [virtual_path], []

    def refuse_read(path: Path) -> str:
        raise UnicodeError(f"refused {path.name}")

    report = audit_contract_import_boundary(
        tmp_path,
        discover_paths=discover,
        read_source=refuse_read,
    )

    assert report.scanned_files == 0
    assert [item.code for item in report.violations] == ["SOURCE_READ_ERROR"]
    assert "refused unreadable.py" in report.violations[0].detail


def test_injected_discovery_refusal_short_circuits_source_reader(
    tmp_path: Path,
) -> None:
    refusal = ImportBoundaryViolation(
        path="alias",
        line=0,
        column=0,
        code="SYMLINK_REFUSED",
        target="",
        detail="synthetic security refusal",
    )

    def discover(root: Path) -> tuple[list[Path], list[ImportBoundaryViolation]]:
        del root
        return [], [refusal]

    def unexpected_read(path: Path) -> str:
        raise AssertionError(f"reader called for {path}")

    report = audit_contract_import_boundary(
        tmp_path,
        discover_paths=discover,
        read_source=unexpected_read,
    )

    assert report.scanned_files == 0
    assert report.violations == (refusal,)
