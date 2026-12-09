# -*- coding: utf-8 -*-
"""Tests for skill frontmatter PyYAML validator use case.

Clean Architecture Layer: Operations Tests (anomalon/omega_engine/operations/tests/packaging/)
AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path

from anomalon.omega_engine.operations.use_cases.packaging.check_skill_frontmatters import (
    main,
    scan_skill_frontmatters,
    validate_skill_frontmatter,
)


def test_validate_frontmatter_positive(tmp_path: Path) -> None:
    """Valid YAML frontmatter with name and description returns no errors."""
    valid_file = tmp_path / "SKILL.md"
    valid_file.write_text(
        "---\nname: my-skill\ndescription: A valid skill.\n---\n# Body\n",
        encoding="utf-8",
    )
    assert validate_skill_frontmatter(valid_file) == []


def test_validate_frontmatter_missing_boundaries(tmp_path: Path) -> None:
    """Missing opening or closing triple-dashes are flagged."""
    no_open = tmp_path / "no_open.md"
    no_open.write_text("name: skill\ndescription: desc\n---\n", encoding="utf-8")
    errs1 = validate_skill_frontmatter(no_open)
    assert len(errs1) == 1
    assert "missing opening '---'" in errs1[0]

    no_close = tmp_path / "no_close.md"
    no_close.write_text("---\nname: skill\ndescription: desc\n", encoding="utf-8")
    errs2 = validate_skill_frontmatter(no_close)
    assert len(errs2) == 1
    assert "missing closing '---'" in errs2[0]


def test_validate_frontmatter_non_dict_or_missing_keys(tmp_path: Path) -> None:
    """Frontmatter that does not parse as a dict or lacks required keys produces errors."""
    non_dict = tmp_path / "non_dict.md"
    non_dict.write_text("---\n- item1\n- item2\n---\n", encoding="utf-8")
    errs1 = validate_skill_frontmatter(non_dict)
    assert any("not a YAML dictionary" in e for e in errs1)

    missing_keys = tmp_path / "missing_keys.md"
    missing_keys.write_text("---\nname: my-skill\n---\n", encoding="utf-8")
    errs2 = validate_skill_frontmatter(missing_keys)
    assert any("missing 'name' or 'description'" in e for e in errs2)


def test_validate_frontmatter_yaml_syntax_error(tmp_path: Path) -> None:
    """Malformed YAML inside frontmatter produces a parse error."""
    bad_yaml = tmp_path / "bad_yaml.md"
    bad_yaml.write_text("---\n: invalid : yaml :\n---\n", encoding="utf-8")
    errs = validate_skill_frontmatter(bad_yaml)
    assert any("YAML parse error" in e for e in errs)


def test_scan_skill_frontmatters_recursively(tmp_path: Path) -> None:
    """scan_skill_frontmatters inspects only SKILL.md files within directory tree."""
    s1 = tmp_path / "skill_a"
    s1.mkdir()
    (s1 / "SKILL.md").write_text("---\nname: a\ndescription: desc\n---\n", encoding="utf-8")

    s2 = tmp_path / "skill_b"
    s2.mkdir()
    (s2 / "SKILL.md").write_text("---\nname: b\n---\n", encoding="utf-8")  # missing description

    # Non-SKILL file with invalid frontmatter should be ignored
    (tmp_path / "OTHER.md").write_text("---\ninvalid\n", encoding="utf-8")

    errors = scan_skill_frontmatters(tmp_path)
    assert len(errors) == 1
    assert "skill_b" in errors[0]


def test_scan_skill_frontmatters_non_existent_dir(tmp_path: Path) -> None:
    """Scanning a non-existent directory returns an informative error."""
    errors = scan_skill_frontmatters(tmp_path / "does_not_exist")
    assert len(errors) == 1
    assert "directory does not exist" in errors[0]


def test_main_cli_returns_expected_exit_codes(tmp_path: Path, capsys) -> None:
    """CLI exit code is 0 on valid garden and 1 on violations."""
    skill_dir = tmp_path / "skills"
    skill_dir.mkdir()
    valid_skill = skill_dir / "test_skill"
    valid_skill.mkdir()
    (valid_skill / "SKILL.md").write_text(
        "---\nname: test\ndescription: test desc\n---\n", encoding="utf-8"
    )

    exit_0 = main(["--skills-dir", str(skill_dir)])
    assert exit_0 == 0
    assert "ALL skill frontmatters PASSED" in capsys.readouterr().out

    # Add invalid skill
    bad_skill = skill_dir / "bad_skill"
    bad_skill.mkdir()
    (bad_skill / "SKILL.md").write_text("invalid\n", encoding="utf-8")

    exit_1 = main(["--skills-dir", str(skill_dir)])
    assert exit_1 == 1
    assert "FAILED: 1 skill frontmatter errors found" in capsys.readouterr().out
