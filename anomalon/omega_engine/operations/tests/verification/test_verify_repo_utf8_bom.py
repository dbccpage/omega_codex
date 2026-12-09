# -*- coding: utf-8 -*-
"""Tests for repository UTF-8 BOM verifier and cleaner.

Clean Architecture Layer: Operations Tests (anomalon/omega_engine/operations/tests/verification/)
AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

from anomalon.omega_engine.operations.use_cases.verification.verify_repo_utf8_bom import (
    UTF8_BOM,
    main,
    scan_for_utf8_bom,
    strip_utf8_bom,
)


def test_strip_utf8_bom_removes_bom_when_present(tmp_path: Path) -> None:
    """strip_utf8_bom removes prefix bytes and returns True."""
    target_file = tmp_path / "with_bom.py"
    target_file.write_bytes(UTF8_BOM + b"print('hello')\n")

    assert strip_utf8_bom(target_file) is True
    assert target_file.read_bytes() == b"print('hello')\n"


def test_strip_utf8_bom_returns_false_for_clean_file(tmp_path: Path) -> None:
    """strip_utf8_bom leaves clean file unchanged and returns False."""
    clean_file = tmp_path / "clean.py"
    clean_file.write_bytes(b"print('hello')\n")

    assert strip_utf8_bom(clean_file) is False
    assert clean_file.read_bytes() == b"print('hello')\n"


def test_strip_utf8_bom_handles_missing_file(tmp_path: Path) -> None:
    """strip_utf8_bom returns False when file cannot be read."""
    missing_file = tmp_path / "non_existent.py"
    assert strip_utf8_bom(missing_file) is False


def test_scan_for_utf8_bom_identifies_violating_files(tmp_path: Path) -> None:
    """scan_for_utf8_bom detects files with UTF-8 BOM prefix."""
    bom_file = tmp_path / "bad.txt"
    bom_file.write_bytes(UTF8_BOM + b"content")

    clean_file = tmp_path / "good.txt"
    clean_file.write_bytes(b"content")

    violations = scan_for_utf8_bom(tmp_path)
    assert violations == [bom_file]


def test_scan_for_utf8_bom_ignores_binary_extensions(tmp_path: Path) -> None:
    """Binary files starting with BOM bytes are excluded from scanning."""
    for ext in [".png", ".pyc", ".pdf", ".zip"]:
        bin_file = tmp_path / f"binary_file{ext}"
        bin_file.write_bytes(UTF8_BOM + b"\x00\x01\x02")

    violations = scan_for_utf8_bom(tmp_path)
    assert violations == []


def test_scan_for_utf8_bom_ignores_excluded_directories(tmp_path: Path) -> None:
    """Directories listed in IGNORE_DIRS or starting with .codex_ are skipped."""
    for ignored in ["node_modules", ".git", "target", ".venv", ".codex_backup"]:
        sub_dir = tmp_path / ignored
        sub_dir.mkdir(parents=True, exist_ok=True)
        bad_in_ignore = sub_dir / "ignored.py"
        bad_in_ignore.write_bytes(UTF8_BOM + b"should be skipped")

    violations = scan_for_utf8_bom(tmp_path)
    assert violations == []


def test_main_cli_returns_zero_on_clean_repo(tmp_path: Path, capsys) -> None:
    """CLI exit code is 0 when no BOM files exist."""
    clean_file = tmp_path / "source.py"
    clean_file.write_bytes(b"# clean file\n")

    exit_code = main(["--root", str(tmp_path)])
    assert exit_code == 0
    captured = capsys.readouterr()
    assert "SUCCESS: 0 UTF-8 BOM violations detected" in captured.out


def test_main_cli_returns_one_on_unfixed_bom_files(tmp_path: Path, capsys) -> None:
    """CLI exit code is 1 and reports violating files when BOM is present."""
    bad_file = tmp_path / "module.py"
    bad_file.write_bytes(UTF8_BOM + b"# bad bom\n")

    exit_code = main(["--root", str(tmp_path)])
    assert exit_code == 1
    captured = capsys.readouterr()
    assert "FAILURE: Found 1 file(s) with UTF-8 BOM" in captured.out
    assert "module.py" in captured.out


def test_main_cli_fix_flag_strips_bom_and_returns_zero(tmp_path: Path, capsys) -> None:
    """CLI with --fix removes BOM bytes and returns 0 upon verification."""
    bad_file1 = tmp_path / "pkg" / "bad1.py"
    bad_file1.parent.mkdir()
    bad_file1.write_bytes(UTF8_BOM + b"# bad1\n")

    bad_file2 = tmp_path / "bad2.md"
    bad_file2.write_bytes(UTF8_BOM + b"# Bad 2\n")

    exit_code = main(["--root", str(tmp_path), "--fix"])
    assert exit_code == 0
    captured = capsys.readouterr()
    assert "Stripping UTF-8 BOM from 2 file(s)..." in captured.out
    assert "Stripped BOM from 2 file(s)." in captured.out
    assert "SUCCESS: All UTF-8 BOM violations resolved." in captured.out

    # Assert files are now stripped
    assert not bad_file1.read_bytes().startswith(UTF8_BOM)
    assert not bad_file2.read_bytes().startswith(UTF8_BOM)
