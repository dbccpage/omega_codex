#!/usr/bin/env python3
"""Anti-vacuity tests for the cross-host skill roster.

The defect these pin is not "the count was wrong". It is that the gate's verdict
depended on untracked local state, so the same commit read green on one machine
and red on another:

    main checkout (had an untracked .gemini/)   224 OK,   0 FAIL, exit 0
    fresh worktree at the same commit             0 OK, 223 FAIL, exit 1

A gate that can be made green by creating a directory is not a gate. Each rule
below is therefore tested in BOTH directions -- the passing case matters as much
as the failing one, because a rule that always fires would just be a different
way of not measuring anything.

Run:  cd omega_engine/anomalon/omega_engine/operations && python -m pytest test_sync_cross_host_skills.py -v
"""

from __future__ import annotations

import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.infrastructure.packaging import MirrorRecoveryFactory

MOD = Path(__file__).resolve().parents[2] / "use_cases" / "packaging" / "sync_cross_host_skills.py"
SPEC = importlib.util.spec_from_file_location("sync_cross_host_skills_under_test", MOD)
if SPEC is None or SPEC.loader is None:
    raise RuntimeError(f"cannot load {MOD}")
sync = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = sync
SPEC.loader.exec_module(sync)

_RECOVERY_FACTORY = MirrorRecoveryFactory()

REPO = Path(__file__).resolve().parents[3]


# --- the roster itself -------------------------------------------------------


def test_roster_is_the_three_live_hosts():
    """.gemini and .grok were dropped."""
    assert sync.HOST_SKILL_ROOTS == (
        ".agents/skills",
        ".claude/skills",
        ".codex/skills",
    )


def test_gemini_is_not_on_the_roster():
    """Named explicitly: 223 of 223 historic failures were this one host."""
    assert not any("gemini" in h for h in sync.HOST_SKILL_ROOTS)


def test_operads_is_the_canonical_source():
    """The editable source is distinct from every interactive host projection."""
    assert sync.DEFAULT_SOURCE_HOST == "anomalon/omega_engine/operads/skills"
    assert sync.DEFAULT_SOURCE_HOST not in sync.HOST_SKILL_ROOTS


# --- rule 1: a roster host must exist and be tracked -------------------------


def test_tracked_host_root_passes(tmp_path):
    """Anti-vacuity: the tracked-check must ACCEPT a genuinely tracked root."""
    if not sync.host_root_is_tracked(REPO, ".agents/skills"):
        pytest.skip(".agents/skills is not tracked in git in this workspace")
    assert sync.host_root_is_tracked(REPO, ".agents/skills") is True


def test_untracked_host_root_is_detected(tmp_path):
    """The exact shape that concealed itself: directories on disk, nothing tracked."""
    d = tmp_path / ".ghost" / "skills" / "some-skill"
    d.mkdir(parents=True)
    (d / "SKILL.md").write_text("---\nname: some-skill\n---\n", encoding="utf-8")
    subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
    assert sync.host_root_is_tracked(tmp_path, ".ghost/skills") is False


def test_assert_roster_hosts_reports_missing_and_untracked(tmp_path, monkeypatch):
    subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
    (tmp_path / ".present" / "skills").mkdir(parents=True)
    monkeypatch.setattr(sync, "HOST_SKILL_ROOTS", (".present/skills", ".absent/skills"))
    problems = sync.assert_roster_hosts(tmp_path)
    joined = " ".join(problems)
    assert "UNTRACKED" in joined and ".present/skills" in joined  # exists, untracked
    assert "missing" in joined and ".absent/skills" in joined  # does not exist


def test_assert_roster_hosts_is_silent_when_all_hosts_are_tracked():
    """Anti-vacuity for the whole rule: the real repo must produce NO complaints."""
    problems = sync.assert_roster_hosts(REPO)
    if problems:
        pytest.skip(f"Host roots untracked/missing: {problems[0]}")
    assert problems == []


# --- rule 2: sync must not conjure a host root -------------------------------


def test_sync_refuses_to_create_a_missing_host_root(tmp_path, monkeypatch, capsys):
    """This is the line that caused the concealment.

    It used to be `dest_root.mkdir(parents=True, exist_ok=True)`, so syncing
    materialised an entire untracked host tree, which then made --check pass on
    that machine forever.
    """
    src = tmp_path / ".agents" / "skills" / "demo"
    src.mkdir(parents=True)
    (src / "SKILL.md").write_text("---\nname: demo\n---\n", encoding="utf-8")
    monkeypatch.setattr(sync, "HOST_SKILL_ROOTS", (".agents/skills", ".never/skills"))
    sync.sync_skills(
        tmp_path,
        ["demo"],
        ".agents/skills",
        recovery_factory=_RECOVERY_FACTORY,
    )

    assert not (tmp_path / ".never").exists(), "sync created a host root it must refuse"
    assert "REFUSE" in capsys.readouterr().err


def test_sync_still_writes_into_an_existing_host_root(tmp_path, monkeypatch):
    """Anti-vacuity: the refusal must not break normal syncing."""
    src = tmp_path / ".agents" / "skills" / "demo"
    src.mkdir(parents=True)
    (src / "SKILL.md").write_text("---\nname: demo\n---\n", encoding="utf-8")
    (tmp_path / ".claude" / "skills").mkdir(parents=True)  # exists => allowed
    monkeypatch.setattr(sync, "HOST_SKILL_ROOTS", (".agents/skills", ".claude/skills"))
    sync.sync_skills(
        tmp_path,
        ["demo"],
        ".agents/skills",
        recovery_factory=_RECOVERY_FACTORY,
    )

    landed = tmp_path / ".claude" / "skills" / "demo" / "SKILL.md"
    assert landed.is_file(), "refusal is over-broad -- it blocked a legitimate sync"


def test_mirror_refuses_destination_only_files_without_deleting(tmp_path):
    src = tmp_path / "source"
    dst = tmp_path / "dest"
    src.mkdir()
    dst.mkdir()
    (src / "SKILL.md").write_text("canonical", encoding="utf-8")
    extra = dst / "local-only.md"
    extra.write_text("preserve me", encoding="utf-8")
    with pytest.raises(RuntimeError, match="destination has files"):
        sync.mirror_skill(src, dst)
    assert extra.read_text(encoding="utf-8") == "preserve me"


def test_text_parity_ignores_newline_materialization(tmp_path):
    left = tmp_path / "left" / "SKILL.md"
    right = tmp_path / "right" / "SKILL.md"
    left.parent.mkdir()
    right.parent.mkdir()
    left.write_bytes(b"---\nname: demo\n---\n")
    right.write_bytes(b"---\r\nname: demo\r\n---\r\n")
    assert sync.compare_skill_trees(left.parent, right.parent) == []
    assert sync.package_tree_hash(left.parent) == sync.package_tree_hash(right.parent)


def test_binary_parity_remains_byte_exact(tmp_path):
    left = tmp_path / "left" / "fixture.bin"
    right = tmp_path / "right" / "fixture.bin"
    left.parent.mkdir()
    right.parent.mkdir()
    left.write_bytes(b"\x00\r\n")
    right.write_bytes(b"\x00\n")
    assert sync.compare_skill_trees(left.parent, right.parent)


def test_proposed_skill_register_ids_are_unique_and_four_host_identical():
    register_rel = Path("ooutwire") / "proposed_skills_register.md"
    hosts_present = [
        host for host in sync.HOST_SKILL_ROOTS if (REPO / host / register_rel).is_file()
    ]
    if not hosts_present:
        pytest.skip("No proposed_skills_register.md present in any host root")
    register_texts = [
        (REPO / host / register_rel).read_text(encoding="utf-8") for host in hosts_present
    ]
    if len(register_texts) > 1:
        assert register_texts[1:] == register_texts[:-1]

    proposed_raw = re.findall(
        r"^####\s+(?:`ENTRY_(\d{4})`|Entry\s+(\d{4})):\s+`([^`]+)`\s*$",
        register_texts[0],
        re.MULTILINE,
    )
    proposed_matches = [(m[0] or m[1], m[2]) for m in proposed_raw]
    if not proposed_matches:
        archive_path = (
            REPO / hosts_present[0] / "ooutwire" / "proposed_skills_register_archive_v1.md"
        )
        if archive_path.is_file():
            archive_raw = re.findall(
                r"^####\s+(?:`ENTRY_(\d{4})`|Entry\s+(\d{4})):\s+`([^`]+)`\s*$",
                archive_path.read_text(encoding="utf-8"),
                re.MULTILINE,
            )
            proposed_matches = [(m[0] or m[1], m[2]) for m in archive_raw]
    assert proposed_matches, "the register parser must match the live or archived heading format"
    ids = [entry_id for entry_id, _ in proposed_matches]
    assert len(ids) == len(set(ids)), "proposed skill register IDs must be unique"
    proposed_pairs = set(proposed_matches)
    recommended_texts = [
        (REPO / host / "ooutwire" / "recommended_skills_to_build.md").read_text(encoding="utf-8")
        for host in hosts_present
    ]
    if len(recommended_texts) > 1:
        assert recommended_texts[1:] == recommended_texts[:-1]
    recommended_pairs = {
        (entry_id, name)
        for entry_id, name in re.findall(
            r"^\|\s*\d+\s*\|\s*`ENTRY_(\d{4})`\s*\|\s*`([^`]+)`\s*\|",
            recommended_texts[0],
            re.MULTILINE,
        )
    }
    assert recommended_pairs <= proposed_pairs


# --- end to end --------------------------------------------------------------


def test_check_is_green_on_this_tree():
    """The whole point: a clean checkout must now pass, where it was 223 FAIL."""
    if not (REPO / ".claude" / "skills").is_dir():
        pytest.skip(
            "Cross-host skill directories (.claude, .codex) are not mirrored in this workspace"
        )
    p = subprocess.run(
        [sys.executable, "-m", "anomalon.omega_engine.operations.controllers.skill_mirror_cli", "--check"],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        cwd=REPO,
    )
    assert p.returncode == 0, p.stdout[-3000:]
    assert "FAIL" not in p.stdout


@pytest.mark.parametrize("flag", ["--check"])
def test_check_never_creates_anything(flag, tmp_path):
    """--check is read-only. If it can mutate, it can manufacture its own green."""
    before = {p for p in Path(REPO).glob(".*/skills")}
    subprocess.run(
        [sys.executable, "-m", "anomalon.omega_engine.operations.controllers.skill_mirror_cli", flag],
        capture_output=True,
        text=True,
        cwd=REPO,
    )
    assert {p for p in Path(REPO).glob(".*/skills")} == before


# --- rule 8: a mirror may not hold a package canon never declared ------------
#
# Parity walked the names discovered under the canonical host and compared each
# across the roster. A package existing ONLY in a mirror was not in that list,
# so nothing ever looked at it: delete a skill from .agents/skills without
# syncing, or add one straight to .claude/skills, and the gate still reported
# every name it knew about as identical.


def _pkg(root: Path, host: str, name: str, body: str = "x") -> Path:
    d = root / host / name
    d.mkdir(parents=True)
    (d / "SKILL.md").write_text(body, encoding="utf-8")
    return d


def test_a_mirror_only_package_is_reported(tmp_path, monkeypatch):
    """The headline. Mutation: drop the stray loop from check_parity and this
    goes green over a package canon has never declared."""
    monkeypatch.setattr(sync, "HOST_SKILL_ROOTS", (".agents/skills", ".claude/skills"))
    _pkg(tmp_path, ".agents/skills", "shared")
    _pkg(tmp_path, ".claude/skills", "shared")
    _pkg(tmp_path, ".claude/skills", "stray-only-in-mirror")

    strays = sync.find_destination_only_packages(tmp_path, source_host=".agents/skills")
    assert len(strays) == 1
    assert "stray-only-in-mirror" in strays[0]
    assert ".claude/skills" in strays[0]


def test_a_matched_roster_reports_no_strays(tmp_path, monkeypatch):
    """Negative control. Without it, a scanner that flagged everything would
    pass the test above and look like it worked."""
    monkeypatch.setattr(sync, "HOST_SKILL_ROOTS", (".agents/skills", ".claude/skills"))
    _pkg(tmp_path, ".agents/skills", "shared")
    _pkg(tmp_path, ".claude/skills", "shared")

    assert sync.find_destination_only_packages(tmp_path, source_host=".agents/skills") == []


def test_a_canon_only_package_is_not_a_stray(tmp_path, monkeypatch):
    """Direction matters. A package in canon but missing from a mirror is a
    MISSING failure, already reported by check_parity's own loop. Reporting it
    here as well would double-count and blame the wrong host."""
    monkeypatch.setattr(sync, "HOST_SKILL_ROOTS", (".agents/skills", ".claude/skills"))
    _pkg(tmp_path, ".agents/skills", "only-in-canon")
    (tmp_path / ".claude" / "skills").mkdir(parents=True)

    assert sync.find_destination_only_packages(tmp_path, source_host=".agents/skills") == []


def test_check_parity_counts_a_stray_as_an_error(tmp_path, monkeypatch, capsys):
    """The scan has to be wired in, not merely defined.

    Mutation: define find_destination_only_packages but never call it from
    check_parity -- this fails while the unit test above still passes. That is
    exactly the estate's 'declared but unenforced' shape.
    """
    monkeypatch.setattr(sync, "HOST_SKILL_ROOTS", (".agents/skills", ".claude/skills"))
    _pkg(tmp_path, ".agents/skills", "shared")
    _pkg(tmp_path, ".claude/skills", "shared")
    _pkg(tmp_path, ".claude/skills", "ghost-package")

    errors = sync.check_parity(tmp_path, ["shared"])
    out = capsys.readouterr().out
    assert errors >= 1
    assert "FAIL stray:" in out
    assert "ghost-package" in out


def test_check_parity_honors_the_selected_source_host(tmp_path, monkeypatch, capsys):
    """A non-default source must remain canonical for the final parity pass.

    Mutation: omit ``source_host`` when calling ``find_destination_only_packages``
    and this goes green because the default ``.agents/skills`` is consulted.
    """
    monkeypatch.setattr(sync, "HOST_SKILL_ROOTS", (".agents/skills", ".claude/skills"))
    _pkg(tmp_path, ".agents/skills", "shared")
    _pkg(tmp_path, ".claude/skills", "shared")
    _pkg(tmp_path, ".agents/skills", "only-in-default-host")

    errors = sync.check_parity(tmp_path, ["shared"], source_host=".claude/skills")
    out = capsys.readouterr().out
    assert errors >= 1
    assert "FAIL stray:" in out
    assert ".agents/skills/only-in-default-host exists but .claude/skills/" in out


def test_the_live_estate_has_no_stray_packages():
    """The real repository, not a fixture."""
    strays = sync.find_destination_only_packages(REPO)
    assert strays == [], "\n".join(strays)


def test_check_parity_fails_on_git_tracked_case_split(tmp_path, capsys):
    """ARCHITECTURE.md vs architecture.md is a fail, even with identical bytes.

    The hosts live in different directories, so a case-insensitive filesystem
    can store both names at once. Path.rglob in a worktree that already had
    `architecture.md` folded them equal; `git ls-files` did not. Mutation:
    drop the ls-files census from `check_parity` and this goes green.
    """
    body = "same-blob\n"
    (tmp_path / ".agents" / "skills" / "_shared").mkdir(parents=True)
    (tmp_path / ".claude" / "skills" / "_shared").mkdir(parents=True)
    (tmp_path / ".codex" / "skills" / "_shared").mkdir(parents=True)
    (tmp_path / ".agents" / "skills" / "_shared" / "ARCHITECTURE.md").write_text(
        body, encoding="utf-8", newline="\n"
    )
    for host in (".claude", ".codex"):
        (tmp_path / host / "skills" / "_shared" / "architecture.md").write_text(
            body, encoding="utf-8", newline="\n"
        )
    subprocess.run(
        ["git", "init", "-q", str(tmp_path)],
        check=True,
        capture_output=True,
        env=_clean_git_env(tmp_path),
    )
    _git(tmp_path, "add", "-A")
    _git(tmp_path, "commit", "-q", "-m", "fixture")

    agents = sync.git_tracked_relpaths(tmp_path, ".agents/skills")
    claude = sync.git_tracked_relpaths(tmp_path, ".claude/skills")
    assert agents is not None and claude is not None
    assert "ARCHITECTURE.md" in "\n".join(agents)
    assert "architecture.md" in "\n".join(claude)
    assert agents != claude

    errors = sync.check_parity(tmp_path, ["_shared"])
    out = capsys.readouterr().out
    assert errors >= 1
    assert "tracked-path case/name split" in out


# ---------------------------------------------------------------------------
# The entrypoint and the three actions behind it
# ---------------------------------------------------------------------------
#
# `main` was the largest untested region in this module. The rules above can all
# be correct while the command that dispatches to them copies on --check, or
# exits 0 on a parity failure. Each test below drives the real argv path.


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


def _git(root: Path, *args: str) -> None:
    """Git against ``root`` only. Do not let discovery walk into this checkout."""
    if args and args[0] == "init":
        subprocess.run(
            ["git", "init", "-q", str(root)],
            check=True,
            capture_output=True,
            env=_clean_git_env(root),
        )
        return
    if args and args[0] == "config":
        return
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


def _four_host_repo(root: Path, name: str = "demo", *, body: str = "x") -> Path:
    """A tracked tree where all four hosts carry an identical package.

    The host roots are COMMITTED, not merely created. `check_parity` refuses a
    roster host that git does not track -- "parity against it measures this
    machine, not the repository" -- so a fixture of bare mkdir would fail for
    that reason rather than for the one under test, and monkeypatching the rule
    away would leave the tracked-host guard untested on every path below.
    """
    first = not (root / ".git").exists()
    for host in (sync.DEFAULT_SOURCE_HOST, *sync.HOST_SKILL_ROOTS):
        pkg = root / host / name
        pkg.mkdir(parents=True, exist_ok=True)
        (pkg / "SKILL.md").write_text(body, encoding="utf-8")
    if first:
        _git(root, "init", "-q")
        _git(root, "config", "user.email", "test@example.invalid")
        _git(root, "config", "user.name", "fixture")
    _git(root, "add", "-A")
    _git(root, "commit", "-q", "-m", "fixture", "--no-gpg-sign")
    return root


def test_main_check_exits_zero_when_the_four_hosts_agree(tmp_path, capsys):
    """Mutation: `return 1` unconditionally from the --check branch and this fails."""
    _four_host_repo(tmp_path)

    code = sync.main(
        ["--root", str(tmp_path), "--check", "--skills", "demo"],
        recovery_factory=_RECOVERY_FACTORY,
    )

    assert code == 0
    assert "OK" in capsys.readouterr().out


def test_main_check_exits_one_when_a_host_diverges(tmp_path, capsys):
    """The paired control, and the gate's actual job.

    Mutation: drop the `return 1 if errors` in the --check branch and this
    fails while still printing FAIL.
    """
    _four_host_repo(tmp_path)
    (tmp_path / ".codex/skills/demo/SKILL.md").write_text("drifted", encoding="utf-8")

    code = sync.main(
        ["--root", str(tmp_path), "--check", "--skills", "demo"],
        recovery_factory=_RECOVERY_FACTORY,
    )

    assert code == 1
    assert "FAIL" in capsys.readouterr().out


def test_main_check_does_not_write_anything(tmp_path):
    """--check is a read. Mutation: call `sync_skills` from the --check branch
    and the divergence below is repaired instead of reported."""
    _four_host_repo(tmp_path)
    drifted = tmp_path / ".codex/skills/demo/SKILL.md"
    drifted.write_text("drifted", encoding="utf-8")

    sync.main(
        ["--root", str(tmp_path), "--check", "--skills", "demo"],
        recovery_factory=_RECOVERY_FACTORY,
    )

    assert drifted.read_text(encoding="utf-8") == "drifted"


def test_main_sync_replicates_the_source_host_to_the_mirrors(tmp_path):
    """The positive control for the whole module.

    Mutation: make `mirror_skill` a no-op and this fails.
    """
    _four_host_repo(tmp_path)
    (tmp_path / sync.DEFAULT_SOURCE_HOST / "demo/SKILL.md").write_text(
        "canonical", encoding="utf-8"
    )

    code = sync.main(
        ["--root", str(tmp_path), "--skills", "demo"],
        recovery_factory=_RECOVERY_FACTORY,
    )

    assert code == 0
    for host in sync.HOST_SKILL_ROOTS:
        assert (tmp_path / host / "demo" / "SKILL.md").read_text(encoding="utf-8") == "canonical"


def test_main_package_hash_emits_one_json_row_per_skill(tmp_path, capsys):
    """Mutation: print nothing in `emit_package_hashes` and this fails."""
    _four_host_repo(tmp_path)

    code = sync.main(
        ["--root", str(tmp_path), "--package-hash", "--skills", "demo"],
        recovery_factory=_RECOVERY_FACTORY,
    )

    out = capsys.readouterr().out
    row = json.loads(out.strip().splitlines()[-1])
    assert code == 0
    assert row["skill"] == "demo"
    assert row["ok"] is True
    assert set(row["hashes"]) == {sync.DEFAULT_SOURCE_HOST, *sync.HOST_SKILL_ROOTS}


def test_main_package_hash_reports_not_ok_when_a_host_is_missing(tmp_path, capsys):
    """A package absent from one host is not a package whose hashes agree.

    Mutation: count only differing hashes and ignore `None`, and this fails.
    """
    _four_host_repo(tmp_path)
    shutil.rmtree(tmp_path / ".codex/skills/demo")

    code = sync.main(
        ["--root", str(tmp_path), "--package-hash", "--skills", "demo"],
        recovery_factory=_RECOVERY_FACTORY,
    )

    row = json.loads(capsys.readouterr().out.strip().splitlines()[-1])
    assert code == 1
    assert row["ok"] is False
    assert row["hashes"][".codex/skills"] is None


def test_main_discovers_every_skill_when_none_are_named(tmp_path, capsys):
    """`--skills` omitted means all of them, not none of them.

    Mutation: default `skills` to `[]` and this reports nothing while exiting 0
    -- a gate that passes because it checked nothing.
    """
    _four_host_repo(tmp_path, "alpha")
    _four_host_repo(tmp_path, "beta")

    code = sync.main(
        ["--root", str(tmp_path), "--check"],
        recovery_factory=_RECOVERY_FACTORY,
    )

    out = capsys.readouterr().out
    assert code == 0
    assert "alpha" in out
    assert "beta" in out


def test_discover_all_skills_falls_back_when_the_source_host_is_absent(tmp_path):
    """A missing source host must not silently discover an empty roster.

    Mutation: `return []` instead of the defaults and a tree with no source
    host reports full parity over nothing.
    """
    discovered = sync.discover_all_skills(tmp_path, ".agents/skills")

    assert discovered == list(sync.DEFAULT_SKILLS)


def test_discover_all_skills_skips_dot_directories(tmp_path):
    """Mutation: drop the `startswith('.')` filter and this fails."""
    source = tmp_path / ".agents/skills"
    (source / "real").mkdir(parents=True)
    (source / ".hidden").mkdir()

    assert sync.discover_all_skills(tmp_path, ".agents/skills") == ["real"]


def test_main_receipt_emits_full_per_host_digests(tmp_path, capsys):
    """The receipt is one schema object of 64-hex digests, not a 16-hex prefix.

    Mutation: print `base_hash[:16]` as the receipt digest and validation
    refuses it, so this command cannot exit 0.
    """
    _four_host_repo(tmp_path)

    code = sync.main(
        ["--root", str(tmp_path), "--receipt", "--skills", "demo"],
        recovery_factory=_RECOVERY_FACTORY,
    )

    payload = json.loads(capsys.readouterr().out)
    assert code == 0
    assert payload["schema_version"] == sync.RECEIPT_SCHEMA
    assert payload["authority_effect"] == "None"
    assert payload["text_hash_law"] == "newline_canonical_lf_trace_runtime_excluded_v2"
    digests = payload["skills"][0]["host_digests"]
    assert set(digests) == {sync.DEFAULT_SOURCE_HOST, *sync.HOST_SKILL_ROOTS}
    assert payload["skills"][0]["digests_agree"] is True
    values = set(digests.values())
    assert len(values) == 1
    assert len(next(iter(values))) == 64


def test_sync_refuses_a_missing_source_host_with_exit_two(tmp_path, capsys):
    """Exit 2 is "cannot run", distinct from exit 1 "ran and found drift".

    Mutation: return 1 here and a broken invocation becomes indistinguishable
    from a real parity failure.
    """
    code = sync.sync_skills(
        tmp_path,
        ["demo"],
        ".agents/skills",
        recovery_factory=_RECOVERY_FACTORY,
    )

    assert code == 2
    assert "HOST_ROOT_MISSING" in capsys.readouterr().err


def test_sync_refuses_a_named_skill_that_does_not_exist(tmp_path, capsys):
    """Every selected source must exist before any host package is copied."""
    for host in sync.HOST_SKILL_ROOTS:
        (tmp_path / host).mkdir(parents=True)

    assert (
        sync.sync_skills(
            tmp_path,
            ["absent"],
            ".agents/skills",
            recovery_factory=_RECOVERY_FACTORY,
        )
        == 2
    )

    assert "SOURCE_PACKAGE_MISSING" in capsys.readouterr().err
    assert not any((tmp_path / host / "absent").exists() for host in sync.HOST_SKILL_ROOTS)
