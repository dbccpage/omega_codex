"""Selected sync uses actual file copying; read-only Git census ports are isolated."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.infrastructure.packaging import MirrorRecoveryFactory
from anomalon.omega_engine.operations.use_cases.packaging import sync_cross_host_skills as sync

PACKAGE = {
    "SKILL.md": b"# Demo\n\n[Guide](references/guide.md)\n",
    "references/guide.md": b"Guide.\n",
}


@pytest.fixture
def estate(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    assert sync.CANONICAL_SKILL_ROOT == "anomalon/omega_engine/operads/skills"
    assert sync.CANONICAL_SKILL_ROOT not in sync.HOST_SKILL_ROOTS
    for host in (sync.CANONICAL_SKILL_ROOT, *sync.HOST_SKILL_ROOTS):
        for name, raw in PACKAGE.items():
            path = tmp_path / host / "demo" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
    monkeypatch.setattr(sync, "host_root_is_tracked", lambda root, host: (root / host).is_dir())
    monkeypatch.setattr(
        sync, "git_tracked_relpaths", lambda root, host: [f"demo/{name}" for name in PACKAGE]
    )
    return tmp_path


def _snapshot(root: Path) -> dict[str, bytes]:
    return {
        path.relative_to(root).as_posix(): path.read_bytes()
        for path in root.rglob("*")
        if path.is_file()
    }


def _main(root: Path, *argv: str) -> int:
    return sync.main(
        ["--root", str(root), *argv],
        recovery_factory=MirrorRecoveryFactory(),
    )


def test_selected_sync_preserves_unrelated_host_package_and_emits_agreeing_receipt(estate, capsys):
    extra = estate / sync.HOST_SKILL_ROOTS[-1] / "host-owned" / "settings.txt"
    extra.parent.mkdir()
    extra.write_bytes(b"Local host settings\n")
    original = extra.read_bytes()
    changed = estate / sync.HOST_SKILL_ROOTS[1] / "demo" / "references/guide.md"
    changed.write_bytes(b"Stale guide\n")
    assert _main(estate, "--skills", "demo") == 0
    assert changed.read_bytes() == PACKAGE["references/guide.md"]
    assert extra.read_bytes() == original
    capsys.readouterr()
    assert _main(estate, "--skills", "demo", "--receipt") == 0
    row = json.loads(capsys.readouterr().out)["skills"][0]
    expected = hashlib.sha256(
        b"oeop.package_tree.v2\0"
        + b"".join(
            len(name.encode()).to_bytes(8, "big")
            + name.encode()
            + len(raw).to_bytes(8, "big")
            + raw
            for name, raw in sorted(PACKAGE.items())
        )
    ).hexdigest()
    assert row["skill"] == "demo" and row["digests_agree"] is True
    assert row["host_digests"] == dict.fromkeys(
        (sync.CANONICAL_SKILL_ROOT, *sync.HOST_SKILL_ROOTS), expected
    )


def test_selected_check_ignores_unrelated_index_case_split_but_not_selected_split(
    estate, monkeypatch, capsys
):
    def unrelated_index(root, host):
        other = "OTHER/guide.md" if host == sync.HOST_SKILL_ROOTS[0] else "other/guide.md"
        return [*[f"demo/{name}" for name in PACKAGE], other]

    monkeypatch.setattr(sync, "git_tracked_relpaths", unrelated_index)
    assert _main(estate, "--check", "--skills", "demo") == 0
    capsys.readouterr()

    def selected_index(root, host):
        guide = (
            "demo/references/GUIDE.md"
            if host == sync.HOST_SKILL_ROOTS[0]
            else "demo/references/guide.md"
        )
        return ["demo/SKILL.md", guide]

    monkeypatch.setattr(sync, "git_tracked_relpaths", selected_index)
    assert _main(estate, "--check", "--skills", "demo") == 1
    assert "tracked-path case/name split" in capsys.readouterr().out


@pytest.mark.parametrize("mode", ["default", "all", "check", "direct"])
def test_global_census_still_reports_unrelated_host_only_packages(estate, mode, capsys):
    extra = estate / sync.HOST_SKILL_ROOTS[-1] / "host-owned"
    extra.mkdir()
    (extra / "SKILL.md").write_bytes(b"Preserve\n")
    if mode == "direct":
        assert sync.check_parity(estate, ["demo"]) > 0
    else:
        args = [] if mode == "default" else ["--all"] if mode == "all" else ["--check"]
        assert _main(estate, *args) == 1
    assert "FAIL stray:" in capsys.readouterr().out
    assert (extra / "SKILL.md").read_bytes() == b"Preserve\n"


def test_late_source_typo_refuses_before_any_package_is_copied(estate, capsys):
    (estate / sync.CANONICAL_SKILL_ROOT / "demo" / "SKILL.md").write_bytes(b"New source\n")
    before = _snapshot(estate)
    assert _main(estate, "--skills", "demo,demoo") == 1
    assert _snapshot(estate) == before
    assert "SOURCE_PACKAGE_MISSING" in capsys.readouterr().err


def test_late_missing_host_refuses_before_any_package_is_copied(estate, capsys):
    (estate / sync.CANONICAL_SKILL_ROOT / "demo" / "SKILL.md").write_bytes(b"New source\n")
    missing = estate / sync.HOST_SKILL_ROOTS[-1]
    for path in sorted(missing.rglob("*"), reverse=True):
        path.unlink() if path.is_file() else path.rmdir()
    missing.rmdir()
    before = _snapshot(estate)
    assert _main(estate, "--skills", "demo") == 1
    assert _snapshot(estate) == before
    assert not missing.exists()
    assert "HOST_ROOT_MISSING" in capsys.readouterr().err


def test_unsafe_late_source_name_refuses_before_mutating_other_packages(estate, capsys):
    (estate / sync.CANONICAL_SKILL_ROOT / "demo" / "SKILL.md").write_bytes(b"New source\n")
    before = _snapshot(estate)
    assert _main(estate, "--skills", "demo,../outside") == 1
    assert _snapshot(estate) == before
    assert "INVALID_SKILL_NAME" in capsys.readouterr().err


def test_selected_sync_retains_within_package_extra_file_refusal(estate, capsys):
    extra = estate / sync.HOST_SKILL_ROOTS[1] / "demo" / "local.md"
    extra.write_bytes(b"Keep local edits\n")
    before = _snapshot(estate)
    assert _main(estate, "--skills", "demo") == 1
    assert _snapshot(estate) == before
    assert "destination has files absent" in capsys.readouterr().err


def test_cli_interruption_then_same_command_retry_recovers_all_references(
    estate, monkeypatch, capsys
):
    source = estate / sync.CANONICAL_SKILL_ROOT / "demo"
    (source / "SKILL.md").write_bytes(b"# New demo\n\n[Guide](references/guide.md)\n")
    (source / "references/guide.md").write_bytes(b"New guide\n")
    target = estate / sync.HOST_SKILL_ROOTS[2] / "demo" / "references/guide.md"
    real_copy = sync.shutil.copyfile

    def interrupted(src, dst, *args, **kwargs):
        if Path(dst) == target:
            raise OSError("interrupted reference copy")
        return real_copy(src, dst, *args, **kwargs)

    with monkeypatch.context() as patch:
        patch.setattr(sync.shutil, "copyfile", interrupted)
        assert _main(estate, "--skills", "demo") == 1
    assert "interrupted reference copy" in capsys.readouterr().err
    assert _main(estate, "--skills", "demo", "--receipt") == 1
    capsys.readouterr()
    assert _main(estate, "--skills", "demo") == 0
    for host in sync.HOST_SKILL_ROOTS:
        assert (estate / host / "demo" / "SKILL.md").read_bytes() == (
            source / "SKILL.md"
        ).read_bytes()
        assert (estate / host / "demo" / "references/guide.md").read_bytes() == b"New guide\n"
    capsys.readouterr()
    assert _main(estate, "--skills", "demo", "--receipt") == 0
    assert json.loads(capsys.readouterr().out)["skills"][0]["digests_agree"] is True
