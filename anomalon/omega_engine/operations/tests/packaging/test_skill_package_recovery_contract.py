"""Finite two-file package verification through the existing mirror and CLI."""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.infrastructure.packaging import MirrorRecoveryFactory
from anomalon.omega_engine.operations.use_cases.packaging import sync_cross_host_skills as sync

_PACKAGE = {
    "SKILL.md": b"---\nname: demo\n---\n\n[Guide](references/guide.md)\n",
    "references/guide.md": b"Bounded guide.\n",
}


def _expected_digest(files: dict[str, bytes]) -> str:
    """Independent framing of the literal LF fixture, without production helpers."""
    material = b"".join(
        len(name.encode("utf-8")).to_bytes(8, "big")
        + name.encode("utf-8")
        + len(data).to_bytes(8, "big")
        + data
        for name, data in sorted(files.items())
    )
    return hashlib.sha256(b"oeop.package_tree.v2\0" + material).hexdigest()


def _four_hosts(root: Path, skill_name: str = "demo") -> sync.FourHostSkillMirror:
    mirror = sync.FourHostSkillMirror(root)
    assert mirror.source_host == "anomalon/omega_engine/operads/skills"
    assert mirror.source_host not in mirror.hosts
    for host in (mirror.source_host, *mirror.hosts):
        for name, data in _PACKAGE.items():
            target = root / host / skill_name / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
    return mirror


def test_hash_cli_refuses_reference_drift_with_independent_digest_oracle(
    tmp_path: Path,
    capsys,
) -> None:
    mirror = _four_hosts(tmp_path)
    drifted_host = mirror.hosts[-1]
    drifted = {**_PACKAGE, "references/guide.md": b"Foreign guide.\n"}
    (tmp_path / drifted_host / "demo" / "references/guide.md").write_bytes(
        drifted["references/guide.md"]
    )
    canonical_digest = _expected_digest(_PACKAGE)
    drifted_digest = _expected_digest(drifted)
    assert canonical_digest != drifted_digest

    status = sync.main(
        ["--root", str(tmp_path), "--package-hash", "--skills", "demo"],
        recovery_factory=MirrorRecoveryFactory(),
    )

    row = json.loads(capsys.readouterr().out.strip())
    assert row["skill"] == "demo"
    assert row["ok"] is False
    assert row["hashes"] == {
        host: drifted_digest if host == drifted_host else canonical_digest
        for host in (mirror.source_host, *mirror.hosts)
    }
    assert status == 1


def _assert_exact_package(package: Path, expected: dict[str, bytes]) -> None:
    observed = {
        path.relative_to(package).as_posix(): path.read_bytes()
        for path in package.rglob("*")
        if path.is_file()
    }
    assert set(observed) == set(expected)
    assert {name: hashlib.sha256(data).hexdigest() for name, data in observed.items()} == {
        name: hashlib.sha256(data).hexdigest() for name, data in expected.items()
    }
    links = re.findall(rb"\]\(([^)]+)\)", observed["SKILL.md"])
    assert links == [b"references/guide.md"]
    assert (package / links[0].decode("utf-8")).is_file()


def test_retry_and_missing_reference_cover_the_whole_package(tmp_path: Path, capsys) -> None:
    mirror = _four_hosts(tmp_path)
    previous = mirror.receipt(["demo"])
    assert previous.all_agree() is True
    dest_host = mirror.hosts[-1]
    reference = tmp_path / dest_host / "demo" / "references/guide.md"
    reference.write_bytes(b"Foreign guide.\n")
    assert mirror.receipt(["demo"]).all_agree() is False

    assert mirror.copy_package("demo", dest_host) == sorted(_PACKAGE)
    assert mirror.compare_package("demo", dest_host) == []
    recovered = mirror.receipt(["demo"])
    assert recovered.all_agree() is True
    assert dict(recovered.skill_rows[0].host_digests) == {
        host: _expected_digest(_PACKAGE) for host in (mirror.source_host, *mirror.hosts)
    }
    for host in mirror.hosts:
        _assert_exact_package(tmp_path / host / "demo", _PACKAGE)
    assert (
        sync.main(
            ["--root", str(tmp_path), "--package-hash", "--skills", "demo"],
            recovery_factory=MirrorRecoveryFactory(),
        )
        == 0
    )
    assert json.loads(capsys.readouterr().out)["ok"] is True

    reference.unlink()
    assert mirror.compare_package("demo", dest_host)
    incomplete = mirror.receipt(["demo"])
    assert incomplete.all_agree() is False
    expected_without_reference = _expected_digest({"SKILL.md": _PACKAGE["SKILL.md"]})
    assert dict(incomplete.skill_rows[0].host_digests)[dest_host] == expected_without_reference
    assert previous.all_agree() is True


def test_interrupted_copy_stays_incomplete_then_real_retry_recovers(
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    mirror = _four_hosts(tmp_path)
    previous = mirror.receipt(["demo"])
    original_receipt = previous.as_dict()
    updated = {
        "SKILL.md": _PACKAGE["SKILL.md"] + b"\nUpdated entry.\n",
        "references/guide.md": b"Updated guide.\n",
    }
    for name, data in updated.items():
        (tmp_path / mirror.source_host / "demo" / name).write_bytes(data)
    assert mirror.copy_package("demo", mirror.hosts[1]) == sorted(updated)
    stopped_host = mirror.hosts[2]
    stopped_reference = tmp_path / stopped_host / "demo" / "references/guide.md"
    real_copy = sync.shutil.copyfile

    def interrupted(source, destination, *args, **kwargs):
        if Path(destination) == stopped_reference:
            raise OSError("deliberate second-host reference interruption")
        return real_copy(source, destination, *args, **kwargs)

    with monkeypatch.context() as patch:
        patch.setattr(sync.shutil, "copyfile", interrupted)
        with pytest.raises(OSError, match="deliberate second-host"):
            mirror.copy_package("demo", stopped_host)

    partial = {**updated, "references/guide.md": _PACKAGE["references/guide.md"]}
    _assert_exact_package(tmp_path / stopped_host / "demo", partial)
    incomplete = mirror.receipt(["demo"])
    assert incomplete.all_agree() is False
    assert dict(incomplete.skill_rows[0].host_digests)[stopped_host] == _expected_digest(partial)
    assert previous.as_dict() == original_receipt
    assert previous.all_agree() is True
    _assert_exact_package(tmp_path / mirror.source_host / "demo", updated)

    for host in mirror.hosts:
        assert mirror.copy_package("demo", host) == sorted(updated)
        _assert_exact_package(tmp_path / host / "demo", updated)
    recovered = mirror.receipt(["demo"])
    assert recovered.all_agree() is True
    assert dict(recovered.skill_rows[0].host_digests) == {
        host: _expected_digest(updated) for host in (mirror.source_host, *mirror.hosts)
    }
    _assert_exact_package(tmp_path / mirror.source_host / "demo", updated)


def _invoke(mirror: sync.FourHostSkillMirror, action: str, skill: object):
    if action == "copy":
        return mirror.copy_package(skill, mirror.hosts[1])
    if action == "compare":
        return mirror.compare_package(skill, mirror.hosts[1])
    return mirror.receipt([skill])


@pytest.mark.parametrize("action", ["copy", "compare", "receipt"])
@pytest.mark.parametrize(
    "skill",
    [
        "",
        ".",
        "..",
        "../outside",
        r"..\outside",
        "demo/nested",
        r"demo\nested",
        "C:demo",
        "demo:stream",
        None,
        [],
    ],
)
def test_mirror_rejects_unsafe_package_names_before_filesystem_use(
    tmp_path: Path,
    action: str,
    skill: object,
) -> None:
    mirror = _four_hosts(tmp_path)
    with pytest.raises(sync.PackagingReceiptError) as refused:
        _invoke(mirror, action, skill)
    assert refused.value.code == "INVALID_SKILL_NAME"
    for host in mirror.hosts:
        _assert_exact_package(tmp_path / host / "demo", _PACKAGE)


@pytest.mark.parametrize("action", ["copy", "compare", "receipt"])
def test_absolute_package_cannot_make_one_outside_tree_count_as_four_hosts(
    tmp_path: Path,
    action: str,
) -> None:
    root = tmp_path / "repo"
    mirror = _four_hosts(root)
    outside = tmp_path / "outside"
    for name, data in _PACKAGE.items():
        path = outside / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    with pytest.raises(sync.PackagingReceiptError) as refused:
        _invoke(mirror, action, str(outside))
    assert refused.value.code == "INVALID_SKILL_NAME"
    _assert_exact_package(outside, _PACKAGE)
    for host in mirror.hosts:
        _assert_exact_package(root / host / "demo", _PACKAGE)


def test_hash_cli_refuses_unsafe_name_before_emitting_any_hash(tmp_path: Path, capsys) -> None:
    mirror = _four_hosts(tmp_path / "repo")
    outside = tmp_path / "outside"
    outside.mkdir()
    (outside / "SKILL.md").write_bytes(_PACKAGE["SKILL.md"])
    status = sync.main(
        [
            "--root",
            str(mirror.root),
            "--package-hash",
            "--skills",
            str(outside),
        ],
        recovery_factory=MirrorRecoveryFactory(),
    )
    output = capsys.readouterr()
    assert status == 1
    assert output.out == ""
    assert "INVALID_SKILL_NAME" in output.err
    assert (outside / "SKILL.md").read_bytes() == _PACKAGE["SKILL.md"]


@pytest.mark.parametrize("action", ["copy", "compare"])
def test_mirror_refuses_a_destination_outside_the_roster(tmp_path: Path, action: str) -> None:
    mirror = _four_hosts(tmp_path)
    with pytest.raises(sync.PackagingReceiptError) as refused:
        if action == "copy":
            mirror.copy_package("demo", "foreign")
        else:
            mirror.compare_package("demo", "foreign")
    assert refused.value.code == "HOST_NOT_ON_ROSTER"
    assert not (tmp_path / "foreign").exists()


def test_comparison_reports_both_absent_packages_instead_of_agreement(tmp_path: Path) -> None:
    mirror = _four_hosts(tmp_path)
    missing = mirror.compare_package("absent", mirror.hosts[1])
    assert len(missing) == 2
    assert all("package missing:" in message for message in missing)
    assert str(tmp_path / mirror.source_host / "absent") in missing[0]
    assert str(tmp_path / mirror.hosts[1] / "absent") in missing[1]
    assert mirror.receipt(["absent"]).all_agree() is False


def _directory_link(link: Path, target: Path) -> None:
    if os.name == "nt":
        subprocess.run(
            ["cmd", "/c", "mklink", "/J", str(link), str(target)],
            check=True,
            capture_output=True,
            text=True,
        )
        assert link.is_junction()
    else:
        link.symlink_to(target, target_is_directory=True)
        assert link.is_symlink()


def _remove_directory_link(link: Path) -> None:
    if os.name == "nt":
        link.rmdir()
    else:
        link.unlink()


def _empty_package(package: Path) -> None:
    (package / "references/guide.md").unlink()
    (package / "references").rmdir()
    (package / "SKILL.md").unlink()
    package.rmdir()


@pytest.mark.parametrize("action", ["copy", "compare", "receipt"])
@pytest.mark.parametrize(
    "location", ["source_package", "dest_package", "dest_host", "reference_dir"]
)
def test_escaping_filesystem_link_refuses_without_touching_outside_bytes(
    tmp_path: Path,
    action: str,
    location: str,
) -> None:
    mirror = _four_hosts(tmp_path / "repo")
    outside = tmp_path / "outside"
    outside_package = outside / "demo"
    for name, data in _PACKAGE.items():
        path = outside_package / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    destination = mirror.root / mirror.hosts[1]
    if location == "source_package":
        link = mirror.root / mirror.source_host / "demo"
        _empty_package(link)
        target = outside_package
    elif location == "dest_package":
        link = destination / "demo"
        _empty_package(link)
        target = outside_package
    elif location == "dest_host":
        _empty_package(destination / "demo")
        destination.rmdir()
        link, target = destination, outside
    else:
        link = mirror.root / mirror.source_host / "demo" / "references"
        (link / "guide.md").unlink()
        link.rmdir()
        target = outside_package / "references"
    _directory_link(link, target)
    try:
        with pytest.raises(sync.PackagingReceiptError) as refused:
            _invoke(mirror, action, "demo")
        assert refused.value.code == "PACKAGE_PATH_ESCAPE"
        _assert_exact_package(outside_package, _PACKAGE)
    finally:
        _remove_directory_link(link)


@pytest.mark.parametrize("skill", ["_shared", "skill-004"])
def test_safe_existing_package_names_copy_and_verify(tmp_path: Path, skill: str) -> None:
    mirror = _four_hosts(tmp_path, skill)
    destination = tmp_path / mirror.hosts[1] / skill
    (destination / "references/guide.md").unlink()
    assert mirror.copy_package(skill, mirror.hosts[1]) == sorted(_PACKAGE)
    assert mirror.compare_package(skill, mirror.hosts[1]) == []
    receipt = mirror.receipt([skill])
    assert receipt.all_agree() is True
    assert dict(receipt.skill_rows[0].host_digests) == {
        host: _expected_digest(_PACKAGE) for host in (mirror.source_host, *mirror.hosts)
    }
    _assert_exact_package(destination, _PACKAGE)


def test_host_alias_cannot_count_one_physical_tree_as_distinct_hosts(tmp_path: Path) -> None:
    mirror = _four_hosts(tmp_path)
    destination = tmp_path / mirror.hosts[1]
    canonical = tmp_path / mirror.source_host
    _empty_package(destination / "demo")
    destination.rmdir()
    _directory_link(destination, canonical)
    try:
        with pytest.raises(sync.PackagingReceiptError) as refused:
            mirror.receipt(["demo"])
        assert refused.value.code == "PACKAGE_LINK"
        _assert_exact_package(canonical / "demo", _PACKAGE)
    finally:
        _remove_directory_link(destination)
