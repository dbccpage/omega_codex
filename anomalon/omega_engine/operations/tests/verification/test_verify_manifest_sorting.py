# -*- coding: utf-8 -*-
"""Tests for manifest ordinal UTF-8 path sorting verifier.

Clean Architecture Layer: Operations Tests (anomalon/omega_engine/operations/tests/verification/)
AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

from anomalon.omega_engine.operations.use_cases.verification.verify_manifest_sorting import (
    check_json_node,
    is_ordinal_utf8_sorted,
    main,
    verify_manifests,
)


def test_is_ordinal_utf8_sorted_positive() -> None:
    """Correctly sorted sequences in UTF-8 byte order return True."""
    assert is_ordinal_utf8_sorted([]) is True
    assert is_ordinal_utf8_sorted(["single"]) is True
    assert is_ordinal_utf8_sorted(["a", "b", "c"]) is True
    assert is_ordinal_utf8_sorted(["alpha", "beta", "gamma"]) is True
    assert is_ordinal_utf8_sorted(["A", "B", "a", "b"]) is True  # ASCII byte order: uppercase < lowercase


def test_is_ordinal_utf8_sorted_negative() -> None:
    """Unsorted sequences in UTF-8 byte order return False."""
    assert is_ordinal_utf8_sorted(["b", "a"]) is False
    assert is_ordinal_utf8_sorted(["beta", "alpha"]) is False
    assert is_ordinal_utf8_sorted(["a", "B"]) is False  # 'B' (0x42) comes before 'a' (0x61)


def test_check_json_node_finds_no_violations_on_sorted_arrays(tmp_path: Path) -> None:
    """Node checking produces zero violations on correctly ordered arrays."""
    data = {
        "paths": ["a/b.py", "a/c.py", "b/a.py"],
        "files": ["file1.txt", "file2.txt"],
        "claims": ["CLAIM_001", "CLAIM_002"],
        "metadata": {
            "provisional_paths": ["doc/1.md", "doc/2.md"],
            "targets": ["tgt_a", "tgt_b"],
        },
    }
    dummy_file = tmp_path / "dummy_manifest.json"
    violations = check_json_node(data, dummy_file)
    assert violations == []


def test_check_json_node_detects_unsorted_known_keys(tmp_path: Path) -> None:
    """Unsorted arrays under known path keys are flagged with full key context."""
    dummy_file = tmp_path / "dummy_manifest.json"
    data = {
        "paths": ["z_path.py", "a_path.py"],
        "metadata": {
            "protected_paths": ["zebra.py", "apple.py"],
        },
    }
    violations = check_json_node(data, dummy_file)
    assert len(violations) == 2
    keys = {v[0] for v in violations}
    assert keys == {"paths", "metadata.protected_paths"}


def test_check_json_node_detects_keys_with_path_or_file_in_name(tmp_path: Path) -> None:
    """Keys containing 'path' or 'file' substring trigger sorting verification."""
    dummy_file = tmp_path / "custom_manifest.json"
    data = {
        "extra_file_list": ["zeta.rs", "alpha.rs"],
        "module_path_records": ["pkg/z.py", "pkg/a.py"],
        "unrelated_words": ["zebra", "apple"],  # Should NOT be flagged
    }
    violations = check_json_node(data, dummy_file)
    assert len(violations) == 2
    keys = {v[0] for v in violations}
    assert keys == {"extra_file_list", "module_path_records"}


def test_check_json_node_handles_nested_lists_and_non_string_types(tmp_path: Path) -> None:
    """Nested lists with indices and non-string arrays are processed safely."""
    dummy_file = tmp_path / "nested_manifest.json"
    data = {
        "groups": [
            {
                "group_id": 1,
                "members": ["user_b", "user_a"],  # Unsorted under known key
                "numeric_ids": [3, 2, 1],  # Non-string array, ignored
            },
            {
                "group_id": 2,
                "empty_files": [],  # Empty array, ignored
            },
        ]
    }
    violations = check_json_node(data, dummy_file)
    assert len(violations) == 1
    assert violations[0][0] == "groups[0].members"
    assert violations[0][1] == ["user_b", "user_a"]


def test_verify_manifests_discovers_manifest_files_and_ignores_others(tmp_path: Path) -> None:
    """verify_manifests scans only JSON files matching manifest criteria and respects exclusions."""
    # 1. Known manifest file with violation
    known_file = tmp_path / "planning_packet_manifest.json"
    known_file.write_text(json.dumps({"paths": ["z.py", "a.py"]}), encoding="utf-8")

    # 2. File with 'claim' in name with violation
    claim_file = tmp_path / "custom_claims.json"
    claim_file.write_text(json.dumps({"claims": ["C2", "C1"]}), encoding="utf-8")

    # 3. File with 'manifest' in name, sorted (no violation)
    valid_manifest = tmp_path / "clean_manifest.json"
    valid_manifest.write_text(json.dumps({"files": ["a.txt", "b.txt"]}), encoding="utf-8")

    # 4. JSON file without manifest/claim in name (should be ignored)
    unrelated_json = tmp_path / "settings.json"
    unrelated_json.write_text(json.dumps({"paths": ["z.py", "a.py"]}), encoding="utf-8")

    # 5. Manifest inside IGNORE_DIRS (should be ignored)
    ignored_dir = tmp_path / "node_modules"
    ignored_dir.mkdir()
    (ignored_dir / "claim_registry_v1.json").write_text(
        json.dumps({"paths": ["z.py", "a.py"]}), encoding="utf-8"
    )

    # 6. Manifest inside .codex_* directory (should be ignored)
    codex_dir = tmp_path / ".codex_scratch"
    codex_dir.mkdir()
    (codex_dir / "epic_manifest.json").write_text(
        json.dumps({"paths": ["z.py", "a.py"]}), encoding="utf-8"
    )

    results = verify_manifests(tmp_path)
    assert known_file in results
    assert claim_file in results
    assert valid_manifest not in results
    assert unrelated_json not in results
    assert (ignored_dir / "claim_registry_v1.json") not in results
    assert (codex_dir / "epic_manifest.json") not in results


def test_verify_manifests_handles_corrupt_json_gracefully(tmp_path: Path) -> None:
    """Corrupted JSON files are skipped without unhandled exceptions."""
    corrupt_file = tmp_path / "broken_manifest.json"
    corrupt_file.write_text("{ unquoted_key: invalid", encoding="utf-8")

    results = verify_manifests(tmp_path)
    assert corrupt_file not in results


def test_main_cli_returns_zero_on_clean_repository(tmp_path: Path, capsys) -> None:
    """CLI exit code is 0 when all manifests are sorted."""
    clean_manifest = tmp_path / "claim_registry_v1.json"
    clean_manifest.write_text(
        json.dumps({"claims": ["CLAIM_A", "CLAIM_B"]}), encoding="utf-8"
    )

    exit_code = main(["--root", str(tmp_path)])
    assert exit_code == 0
    captured = capsys.readouterr()
    assert "SUCCESS: All JSON manifests adhere strictly to ordinal UTF-8 path sorting." in captured.out


def test_main_cli_returns_one_on_violations(tmp_path: Path, capsys) -> None:
    """CLI exit code is 1 and reports violations when unsorted arrays are found."""
    bad_manifest = tmp_path / "command_manifest.json"
    bad_manifest.write_text(
        json.dumps({"paths": ["zeta.py", "alpha.py"]}), encoding="utf-8"
    )

    exit_code = main(["--root", str(tmp_path)])
    assert exit_code == 1
    captured = capsys.readouterr()
    assert "FAILURE: Found unsorted path arrays in 1 manifest(s):" in captured.out
    assert "Field 'paths' (2 items) is NOT in ordinal UTF-8 order" in captured.out
