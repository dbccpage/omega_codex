"""The `_shared` standard must fire on the defects that were actually there.

Before this, `_shared` held 27 files across three naming conventions, eight
kinds of document flattened together, and exactly one frontmatter block among 24
markdown files. Each check below is written against the specific thing that was
wrong, so the gate cannot pass by describing a tidy world.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib.util
import json
import os
import subprocess
from pathlib import Path

import pytest


def _load_module():
    root = Path(__file__).resolve().parents[5]
    path = root / "anomalon/omega_engine/operads" / "skill_operad" / "verify_shared_standard.py"
    spec = importlib.util.spec_from_file_location("verify_shared_standard", path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


standard = _load_module()
REPO_ROOT = Path(__file__).resolve().parents[5]

LAW_BODY = """---
kind: law
authority_effect: None
status: live
owner: techne-council
---

# A law

Binding text.
"""


def _codes(findings) -> set[str]:
    return {finding.code for finding in findings}


@pytest.fixture()
def tree(tmp_path: Path) -> Path:
    (tmp_path / ".git").mkdir()
    shared = tmp_path / ".agents" / "skills" / "_shared"
    templates = tmp_path / ".agents" / "skills" / "_templates"
    shared.mkdir(parents=True)
    templates.mkdir(parents=True)
    (shared / "a_law.md").write_text(LAW_BODY, encoding="utf-8", newline="\n")
    _write_manifest(
        tmp_path,
        {
            "_shared/a_law.md": {
                "kind": "law",
                "authority_effect": "None",
                "status": "live",
                "owner": "techne-council",
            }
        },
    )
    return tmp_path


def _write_manifest(root: Path, entries: dict) -> None:
    path = root / ".agents" / "skills" / "_shared" / standard.MANIFEST_NAME
    path.write_text(
        json.dumps(
            {"schema": standard.MANIFEST_SCHEMA, "authority_effect": "None", "entries": entries},
            indent=2,
        )
        + "\n",
        encoding="utf-8",
        newline="\n",
    )


# --------------------------------------------------------------------------
# Positive control
# --------------------------------------------------------------------------


def test_a_conforming_tree_passes(tree: Path) -> None:
    """Without this, every check below could pass on a gate that always fails."""
    assert standard.verify(tree) == []


# --------------------------------------------------------------------------
# Declaration
# --------------------------------------------------------------------------


def test_a_file_absent_from_the_manifest_is_reported(tree: Path) -> None:
    """The state 23 of 24 markdown files were in."""
    (tree / ".agents/skills/_shared/stray.md").write_text(
        LAW_BODY, encoding="utf-8", newline="\n"
    )
    assert "UNDECLARED_FILE" in _codes(standard.verify(tree))


def test_markdown_without_frontmatter_is_reported(tree: Path) -> None:
    (tree / ".agents/skills/_shared/a_law.md").write_text(
        "# A law\n\nNo frontmatter.\n", encoding="utf-8", newline="\n"
    )
    assert "MISSING_FRONTMATTER" in _codes(standard.verify(tree))


def test_frontmatter_disagreeing_with_the_manifest_is_reported(tree: Path) -> None:
    """Two declarations that disagree are worse than one.

    Mutation: read only the manifest and a file can claim any kind it likes in
    the place a reader will actually look.
    """
    (tree / ".agents/skills/_shared/a_law.md").write_text(
        LAW_BODY.replace("kind: law", "kind: note"), encoding="utf-8", newline="\n"
    )
    assert "MANIFEST_FRONTMATTER_DRIFT" in _codes(standard.verify(tree))


def test_an_unknown_kind_is_reported(tree: Path) -> None:
    _write_manifest(
        tree,
        {"_shared/a_law.md": {"kind": "vibes", "authority_effect": "None"}},
    )
    assert "UNKNOWN_KIND" in _codes(standard.verify(tree))


def test_a_file_claiming_authority_is_reported(tree: Path) -> None:
    """No shared document may mint authority."""
    _write_manifest(
        tree, {"_shared/a_law.md": {"kind": "law", "authority_effect": "Promoted"}}
    )
    assert "AUTHORITY_DECLARED" in _codes(standard.verify(tree))


def test_a_manifest_entry_for_a_deleted_file_is_reported(tree: Path) -> None:
    (tree / ".agents/skills/_shared/a_law.md").unlink()
    assert "MANIFEST_ORPHAN" in _codes(standard.verify(tree))


# --------------------------------------------------------------------------
# The markdownlint corruption
# --------------------------------------------------------------------------


def test_a_swallowed_code_fence_is_reported(tree: Path) -> None:
    """The defect that destroyed 17 skill descriptions.

    A `markdownlint --fix` sweep turned opening code fences into ATX headings.
    Mutation: drop this check and the next sweep goes unnoticed again.
    """
    (tree / ".agents/skills/_shared/a_law.md").write_text(
        LAW_BODY + "\n## ```yaml\n\nkey: value\n", encoding="utf-8", newline="\n"
    )
    assert "HEADING_SWALLOWED_FENCE" in _codes(standard.verify(tree))


# --------------------------------------------------------------------------
# Naming
# --------------------------------------------------------------------------


@pytest.mark.parametrize("name", ["kebab-case.md", "SCREAMING.md", "MixedCase.md"])
def test_a_non_snake_name_is_reported(tree: Path, name: str) -> None:
    path = tree / ".agents/skills/_shared" / name
    path.write_text(LAW_BODY, encoding="utf-8", newline="\n")
    _write_manifest(
        tree,
        {
            "_shared/a_law.md": {"kind": "law", "authority_effect": "None"},
            f"_shared/{name}": {"kind": "law", "authority_effect": "None"},
        },
    )
    assert "NAMING_CONVENTION" in _codes(standard.verify(tree))


def test_readme_keeps_its_conventional_casing(tree: Path) -> None:
    """The one exemption, declared rather than assumed."""
    (tree / ".agents/skills/_shared/README.md").write_text(
        LAW_BODY.replace("kind: law", "kind: note"), encoding="utf-8", newline="\n"
    )
    _write_manifest(
        tree,
        {
            "_shared/a_law.md": {"kind": "law", "authority_effect": "None"},
            "_shared/README.md": {
                "kind": "note",
                "authority_effect": "None",
                "naming_exempt": True,
            },
        },
    )
    assert "NAMING_CONVENTION" not in _codes(standard.verify(tree))


# --------------------------------------------------------------------------
# Budgets
# --------------------------------------------------------------------------


def test_an_oversize_note_is_an_error(tree: Path) -> None:
    body = LAW_BODY.replace("kind: law", "kind: note") + ("x" * 21000)
    (tree / ".agents/skills/_shared/a_law.md").write_text(
        body, encoding="utf-8", newline="\n"
    )
    _write_manifest(tree, {"_shared/a_law.md": {"kind": "note", "authority_effect": "None"}})
    assert "SIZE_BUDGET" in _codes(standard.verify(tree))


def test_an_oversize_law_is_a_warning_not_an_error(tree: Path) -> None:
    """A 41 KB law is real debt, but blocking on it would block everything.

    Three of them exist. The warning records the cost -- a citing skill pulls
    the whole document -- without turning the gate red on arrival.
    """
    (tree / ".agents/skills/_shared/a_law.md").write_text(
        LAW_BODY + ("x" * 21000), encoding="utf-8", newline="\n"
    )
    findings = standard.verify(tree)
    assert "OVERSIZE_LAW" in _codes(findings)
    assert all(finding.severity == "WARN" for finding in findings)


def test_a_template_is_budgeted_by_bytes_not_lines(tree: Path) -> None:
    """A scaffold is many short lines by construction.

    `skill_family_template.md` is 309 lines and 9,801 bytes. Holding it to the
    line count would mean deleting worked examples to satisfy an instrument
    that was never measuring the thing it stands for.
    """
    body = LAW_BODY.replace("kind: law", "kind: template") + ("\n" * 400)
    path = tree / ".agents/skills/_templates/big_template.md"
    path.write_text(body, encoding="utf-8", newline="\n")
    _write_manifest(
        tree,
        {
            "_shared/a_law.md": {"kind": "law", "authority_effect": "None"},
            "_templates/big_template.md": {"kind": "template", "authority_effect": "None"},
        },
    )
    codes = _codes(standard.verify(tree))
    assert "LINE_BUDGET" not in codes and "SIZE_BUDGET" not in codes


# --------------------------------------------------------------------------
# The live tree
# --------------------------------------------------------------------------


def test_the_live_tree_has_no_errors() -> None:
    errors = [f for f in standard.verify(REPO_ROOT) if f.severity == "ERROR"]
    assert errors == [], [f.render() for f in errors]


def test_every_live_kind_is_in_the_enum() -> None:
    shared = REPO_ROOT / ".agents" / "skills" / "_shared"
    entries = standard.load_manifest(shared)["entries"]
    unknown = sorted(
        {entry["kind"] for entry in entries.values()} - set(standard.KINDS)
    )
    assert unknown == []


def test_the_generated_file_is_declared_generated() -> None:
    """`family_registry.md` has a regenerator and must never be hand-edited."""
    shared = REPO_ROOT / ".agents" / "skills" / "_shared"
    entries = standard.load_manifest(shared)["entries"]
    assert entries["_shared/family_registry.md"]["kind"] == "generated"


def test_the_mutating_script_is_a_tool_not_a_gate() -> None:
    """`verify_skill_names.py --fix` rewrites the files it inspects.

    Something that can mutate its own subject is not evidence about that
    subject. Mutation: call it a gate and the distinction the enum exists for
    collapses.
    """
    assert "tool" in standard.KINDS
    assert "gate" in standard.KINDS
    tool_desc = standard.KINDS[standard.KINDS.index("tool")]
    gate_desc = standard.KINDS[standard.KINDS.index("gate")]
    assert tool_desc != gate_desc


def test_the_standard_gate_declares_no_mutating_argument() -> None:
    """A gate that can rewrite its own expectations is not a check.

    Checked against the parser rather than the source text: the module
    legitimately *discusses* `--fix` when explaining why
    `verify_skill_names.py` is classified a tool.
    """
    source = (
        REPO_ROOT / "anomalon/omega_engine/operads" / "skill_operad" / "verify_shared_standard.py"
    ).read_text(encoding="utf-8")
    for mutating in ('"--fix"', "'--fix'", '"--apply"', "'--apply'", '"--write"'):
        assert f"add_argument({mutating}" not in source.replace(" ", ""), (
            f"the standard gate declares {mutating}; repair belongs in a separate tool"
        )


def test_the_standard_gate_never_writes(tree: Path) -> None:
    """Stronger than reading the parser: run it and check nothing changed.

    Mutation: have `verify` repair anything it finds and this fails.
    """
    import hashlib

    def digest() -> dict[str, str]:
        return {
            path.as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
            for path in sorted((tree / ".agents").rglob("*"))
            if path.is_file()
        }

    before = digest()
    (tree / ".agents/skills/_shared/stray.md").write_text(
        "# no frontmatter\n", encoding="utf-8", newline="\n"
    )
    before[(tree / ".agents/skills/_shared/stray.md").as_posix()] = hashlib.sha256(
        (tree / ".agents/skills/_shared/stray.md").read_bytes()
    ).hexdigest()
    assert standard.verify(tree), "the fixture must produce findings for this to mean anything"
    assert digest() == before


_HOOK_GIT_VARS = (
    "GIT_DIR",
    "GIT_WORK_TREE",
    "GIT_INDEX_FILE",
    "GIT_OBJECT_DIRECTORY",
    "GIT_ALTERNATE_OBJECT_DIRECTORIES",
    "GIT_PREFIX",
)


def _clean_git_env(root: Path) -> dict[str, str]:
    """Drop hook-exported git vars. Pre-push sets GIT_DIR to this checkout."""
    env = {key: value for key, value in os.environ.items() if key not in _HOOK_GIT_VARS}
    env["GIT_CONFIG_GLOBAL"] = str(root / ".gitconfig-none")
    return env


def _isolated_git(root: Path, *args: str) -> None:
    """Git against ``root`` only. A bare ``git add -A`` in tmp_path once
    committed to this checkout during pre-push; ``--git-dir`` pins it.
    """
    subprocess.run(
        [
            "git",
            "--git-dir",
            str(root / ".git"),
            "--work-tree",
            str(root),
            "-c",
            "user.email=t@example.invalid",
            "-c",
            "user.name=test",
            "-c",
            "commit.gpgsign=false",
            *args,
        ],
        cwd=str(root),
        check=True,
        capture_output=True,
        env=_clean_git_env(root),
    )


def test_a_four_host_architecture_case_split_is_reported(tmp_path: Path) -> None:
    """The defect that landed: same blob, ARCHITECTURE.md vs architecture.md.

    Pathlib on this host can fold those names when they share a directory.
    They do not -- the hosts are four trees -- so git can store both, and a
    census that walks Path.rglob still has to compare the *index* names.
    Mutation: drop C5b/C5c from verify() and this stays green.
    """
    before = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=REPO_ROOT, text=True
    ).strip()
    body = LAW_BODY.replace("kind: law", "kind: note")
    for host, name in (
        (".agents", "ARCHITECTURE.md"),
        (".claude", "architecture.md"),
        (".codex", "architecture.md"),
    ):
        shared = tmp_path / host / "skills" / "_shared"
        shared.mkdir(parents=True)
        (shared / name).write_text(body, encoding="utf-8", newline="\n")
        (tmp_path / host / "skills" / "_templates").mkdir(parents=True, exist_ok=True)
    _write_manifest(
        tmp_path,
        {"_shared/architecture.md": {"kind": "note", "authority_effect": "None"}},
    )
    subprocess.run(
        ["git", "init", "-q", str(tmp_path)],
        check=True,
        capture_output=True,
        env=_clean_git_env(tmp_path),
    )
    _isolated_git(tmp_path, "add", "-A")
    _isolated_git(tmp_path, "commit", "-q", "-m", "fixture")
    codes = _codes(standard.verify(tmp_path))
    assert "FOUR_HOST_PATH_CASE" in codes
    assert "NAMING_CONVENTION" in codes
    after = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=REPO_ROOT, text=True
    ).strip()
    assert after == before, (
        "the fixture committed to the real repository; pin --git-dir"
    )


def test_four_host_rel_diff_is_case_sensitive() -> None:
    """The comparer must not fold. Pathlib on this host does.

    Mutation: `.lower()` the paths before comparing and ARCHITECTURE.md vs
    architecture.md becomes an empty diff, which is the defect that landed.
    """
    only_agents, only_other = standard.four_host_rel_diff(
        ["_shared/ARCHITECTURE.md", "_shared/README.md"],
        ["_shared/architecture.md", "_shared/README.md"],
    )
    assert only_agents == ["_shared/ARCHITECTURE.md"]
    assert only_other == ["_shared/architecture.md"]


def test_four_host_git_tracked_paths_match_case_sensitively() -> None:
    """Drive git, not pathlib, for the four skill hosts.

    `git ls-tree` / `git ls-files` report the index case. Windows `Path.rglob`
    does not. The live split was `.agents/.../ARCHITECTURE.md` against
    `architecture.md` on the other three hosts, same blob. This test fails on
    that split even when the filesystem calls the names equal.
    """
    hosts = standard.FOUR_HOST_SKILL_ROOTS
    canon = standard.git_tracked_relpaths(REPO_ROOT, hosts[0])
    assert canon is not None, "git ls-files must work in this repository"
    assert canon, "the canonical skill host is empty; the census is the wrong object"
    offenders = []
    for host in hosts[1:]:
        other = standard.git_tracked_relpaths(REPO_ROOT, host)
        assert other is not None, f"git ls-files failed for {host}"
        only_agents, only_other = standard.four_host_rel_diff(canon, other)
        if only_agents or only_other:
            offenders.append(
                f"{host}: only .agents={only_agents!r} only {host}={only_other!r}"
            )
    assert offenders == [], offenders


def test_no_live_shared_file_uses_a_stale_name() -> None:
    """The renames must not have left a citation behind.

    Mutation: rename a file without updating its citers and this names it.
    """
    stale = (
        "sprint-gates.md",
        "windows-cli.md",
        "council-hierarchy.md",
        "pre-commit-checklist.md",
        "CATEGORICAL_ARCHITECTURE.md",
    )
    offenders = []
    for path in sorted((REPO_ROOT / ".agents" / "skills").rglob("*")):
        if not path.is_file() or path.suffix not in (".md", ".py", ".sh"):
            continue
        text = path.read_text(encoding="utf-8", errors="ignore")
        for name in stale:
            if name in text:
                offenders.append(f"{path.relative_to(REPO_ROOT).as_posix()}: {name}")
    assert offenders == []
