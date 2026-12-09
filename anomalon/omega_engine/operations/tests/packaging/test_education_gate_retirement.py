"""The education strands gate is retired: no hook, no required skill step, no module."""

from __future__ import annotations

from pathlib import Path

import yaml

REPO_ROOT = next(
    parent
    for parent in Path(__file__).resolve().parents
    if (parent / ".pre-commit-config.yaml").is_file()
    and (parent / "anomalon/omega_engine/operations").is_dir()
)


def test_education_strands_gate_is_not_a_required_precommit_hook() -> None:
    text = (REPO_ROOT / ".pre-commit-config.yaml").read_text(encoding="utf-8")
    config = yaml.safe_load(text)
    local_hooks = [
        hook
        for repository in config["repos"]
        if repository.get("repo") == "local"
        for hook in repository.get("hooks", [])
    ]
    assert all(hook["id"] != "verify-education-strands" for hook in local_hooks)
    assert "education_strands_gate" not in text


def test_github_skill_mirrors_agree_without_required_education_gate() -> None:
    mirrors = [
        (REPO_ROOT / host / "skills" / "github" / "SKILL.md").read_bytes()
        for host in (".agents", ".claude", ".codex")
    ]
    assert all(content == mirrors[0] for content in mirrors[1:])
    for content in mirrors:
        assert b"Required Pre-Commit Education Strands Gate" not in content
        assert b"goo-precommit-education-strands-gate" not in content


def test_education_strands_diagnostic_is_removed() -> None:
    # The curriculum it checked moved to omega_codex on 2026-11-17.
    module = REPO_ROOT / "anomalon/omega_engine/operations/use_cases/cicd/education_strands_gate.py"
    assert not module.is_file()
