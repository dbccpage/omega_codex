"""Filesystem controls for the public typed-contract host projection port."""

import os
import subprocess
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.packaging.project_typed_contracts import (
    HostProjectionRefusal,
    project_typed_packages,
)
from anomalon.omega_engine.operations.use_cases.packaging.sync_cross_host_skills import HOST_SKILL_ROOTS

PACKAGES = (
    ("woland-claim-audit", b"---\nname: woland-claim-audit\n---\nAuthorityEffect: None.\n"),
    ("woland-scope-falsifier", b"---\nname: woland-scope-falsifier\n---\nBounded diagnostic.\n"),
)


@pytest.fixture
def repo(tmp_path: Path) -> Path:
    for host in HOST_SKILL_ROOTS:
        (tmp_path / host).mkdir(parents=True)
    return tmp_path


def _snapshot(root: Path) -> dict[str, bytes | None]:
    return {
        path.relative_to(root).as_posix(): path.read_bytes() if path.is_file() else None
        for path in root.rglob("*")
    }


def test_project_creates_exact_bytes_and_repeated_check_is_idempotent(repo: Path) -> None:
    result = project_typed_packages(repo, PACKAGES)
    expected = tuple(
        f"{host}/{skill}/SKILL.md" for skill, _ in PACKAGES for host in HOST_SKILL_ROOTS
    )
    assert result == expected
    for skill, content in PACKAGES:
        for host in HOST_SKILL_ROOTS:
            assert (repo / host / skill / "SKILL.md").read_bytes() == content
    before = _snapshot(repo)
    timestamps = {path: (repo / path).stat().st_mtime_ns for path in result}
    assert project_typed_packages(repo, PACKAGES) == expected
    assert project_typed_packages(repo, PACKAGES, check=True) == expected
    assert _snapshot(repo) == before
    assert {path: (repo / path).stat().st_mtime_ns for path in result} == timestamps


def test_late_host_conflict_is_preflighted_without_partial_writes(repo: Path) -> None:
    conflicting = repo / HOST_SKILL_ROOTS[-1] / PACKAGES[-1][0] / "SKILL.md"
    conflicting.parent.mkdir()
    conflicting.write_bytes(b"Generated marker does not grant overwrite permission.\n")
    before = _snapshot(repo)
    with pytest.raises(HostProjectionRefusal) as caught:
        project_typed_packages(repo, PACKAGES)
    assert caught.value.code == "HOST_PROJECTION_CONFLICT"
    assert _snapshot(repo) == before


def test_identical_host_skill_keeps_local_resources_and_unrelated_estate(repo: Path) -> None:
    directory = repo / HOST_SKILL_ROOTS[0] / PACKAGES[0][0]
    (directory / "references").mkdir(parents=True)
    (directory / "SKILL.md").write_bytes(PACKAGES[0][1])
    local = directory / "references/local.md"
    local.write_bytes(b"host owner notes\r\n")
    preserved = {}
    for name in (
        ".claude/rules/local.md",
        ".agents/workflows/local.md",
        ".codex/skills/local/SKILL.md",
    ):
        path = repo / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(name.encode())
        preserved[name] = path.read_bytes()
    project_typed_packages(repo, PACKAGES)
    assert local.read_bytes() == b"host owner notes\r\n"
    assert {name: (repo / name).read_bytes() for name in preserved} == preserved


def test_check_missing_refuses_without_creating_directories(repo: Path) -> None:
    before = _snapshot(repo)
    with pytest.raises(HostProjectionRefusal) as caught:
        project_typed_packages(repo, PACKAGES, check=True)
    assert caught.value.code == "HOST_PROJECTION_MISSING"
    assert _snapshot(repo) == before


def test_missing_roster_root_is_not_conjured(repo: Path) -> None:
    (repo / HOST_SKILL_ROOTS[-1]).rmdir()
    before = _snapshot(repo)
    with pytest.raises(HostProjectionRefusal) as caught:
        project_typed_packages(repo, PACKAGES)
    assert caught.value.code == "HOST_PROJECTION_HOST_ROOT_MISSING"
    assert _snapshot(repo) == before


@pytest.mark.parametrize(
    "skill_id",
    [
        "../outside",
        "a/b",
        "a\\b",
        "/absolute",
        "C:escape",
        "C:\\escape",
        "\\\\server\\share",
        ".",
        "..",
        "con",
        "aux",
        "com1",
        "lpt9",
        "name.",
        "name ",
        "name:stream",
        "Uppercase",
        "",
        "a\x00b",
        "na\u00efve",
        "a--b",
        "-leading",
        "trailing-",
    ],
)
def test_unsafe_skill_names_refuse_before_any_write(repo: Path, skill_id: str) -> None:
    before = _snapshot(repo)
    with pytest.raises(HostProjectionRefusal) as caught:
        project_typed_packages(repo, ((skill_id, b"content"),))
    assert caught.value.code == "HOST_PROJECTION_INVALID_REQUEST"
    assert _snapshot(repo) == before


@pytest.mark.parametrize(
    "packages",
    [
        [],
        (),
        [PACKAGES[0]],
        (list(PACKAGES[0]),),
        (("good",),),
        (("good", b"bytes", 1),),
        (("good", "string"),),
        (("good", bytearray(b"bytes")),),
        (("good", b""),),
        ((True, b"bytes"),),
        (PACKAGES[0], PACKAGES[0]),
    ],
)
def test_malformed_or_duplicate_packages_refuse(repo: Path, packages: object) -> None:
    before = _snapshot(repo)
    with pytest.raises(HostProjectionRefusal) as caught:
        project_typed_packages(repo, packages)
    assert caught.value.code == "HOST_PROJECTION_INVALID_REQUEST"
    assert _snapshot(repo) == before


@pytest.mark.parametrize("check", [0, 1, None, "false"])
def test_check_mode_requires_boolean(repo: Path, check: object) -> None:
    before = _snapshot(repo)
    with pytest.raises(HostProjectionRefusal) as caught:
        project_typed_packages(repo, PACKAGES, check=check)
    assert caught.value.code == "HOST_PROJECTION_INVALID_REQUEST"
    assert _snapshot(repo) == before


def test_root_requires_absolute_path_and_refuses_parent_traversal(repo: Path) -> None:
    for root in ("not-a-path", Path("relative"), repo / ".." / repo.name):
        with pytest.raises(HostProjectionRefusal) as caught:
            project_typed_packages(root, PACKAGES)
        assert caught.value.code == "HOST_PROJECTION_INVALID_REQUEST"
    assert not (repo / HOST_SKILL_ROOTS[0] / PACKAGES[0][0]).exists()


@pytest.mark.parametrize("location", ["host_parent", "host_root", "package", "file"])
def test_directory_file_type_confusion_refuses_without_writes(repo: Path, location: str) -> None:
    host = repo / HOST_SKILL_ROOTS[-1]
    package = host / PACKAGES[-1][0]
    if location == "host_parent":
        host.rmdir()
        host.parent.rmdir()
        host.parent.write_bytes(b"not a directory")
    elif location == "host_root":
        host.rmdir()
        host.write_bytes(b"not a directory")
    elif location == "package":
        package.write_bytes(b"not a directory")
    else:
        (package / "SKILL.md").mkdir(parents=True)
    before = _snapshot(repo)
    with pytest.raises(HostProjectionRefusal) as caught:
        project_typed_packages(repo, PACKAGES)
    assert caught.value.code == "HOST_PROJECTION_UNSAFE_PATH"
    assert _snapshot(repo) == before


def _directory_alias(link: Path, target: Path) -> None:
    if os.name == "nt":
        result = subprocess.run(
            ["cmd", "/c", "mklink", "/J", str(link), str(target)],
            capture_output=True,
            check=False,
        )
        assert result.returncode == 0, (result.stdout, result.stderr)
    else:
        link.symlink_to(target, target_is_directory=True)


@pytest.mark.parametrize(
    "location", ["host_parent", "host_root", "package", "root", "root_ancestor"]
)
def test_real_directory_aliases_never_project_outside(
    repo: Path, tmp_path: Path, location: str
) -> None:
    outside = tmp_path.parent / (tmp_path.name + "-outside")
    outside.mkdir()
    sentinel = outside / "sentinel.md"
    sentinel.write_bytes(b"outside unchanged")
    host = repo / HOST_SKILL_ROOTS[-1]
    root = repo
    if location == "host_parent":
        host.rmdir()
        host.parent.rmdir()
        _directory_alias(host.parent, outside)
    elif location == "host_root":
        host.rmdir()
        _directory_alias(host, outside)
    elif location == "package":
        _directory_alias(host / PACKAGES[-1][0], outside)
    elif location == "root":
        root = tmp_path.parent / (tmp_path.name + "-alias")
        _directory_alias(root, repo)
    else:
        alias = tmp_path.parent / (tmp_path.name + "-ancestor")
        _directory_alias(alias, repo.parent)
        root = alias / repo.name
    with pytest.raises(HostProjectionRefusal) as caught:
        project_typed_packages(root, PACKAGES)
    assert caught.value.code == "HOST_PROJECTION_UNSAFE_PATH"
    assert sentinel.read_bytes() == b"outside unchanged"
    assert sorted(path.name for path in outside.iterdir()) == ["sentinel.md"]
    assert not (repo / HOST_SKILL_ROOTS[0] / PACKAGES[0][0]).exists()


def test_existing_crlf_or_generated_marker_does_not_allow_replacement(repo: Path) -> None:
    path = repo / HOST_SKILL_ROOTS[-1] / PACKAGES[-1][0] / "SKILL.md"
    path.parent.mkdir()
    path.write_bytes(PACKAGES[-1][1].replace(b"\n", b"\r\n"))
    before = _snapshot(repo)
    with pytest.raises(HostProjectionRefusal) as caught:
        project_typed_packages(repo, PACKAGES)
    assert caught.value.code == "HOST_PROJECTION_CONFLICT"
    assert _snapshot(repo) == before


def test_concurrent_file_creation_is_exclusive_and_keeps_rival_bytes(
    repo: Path, monkeypatch
) -> None:
    from anomalon.omega_engine.operations.use_cases.packaging import project_typed_contracts as writer

    original = writer._create_file
    rival = repo / HOST_SKILL_ROOTS[0] / PACKAGES[0][0] / "SKILL.md"

    def competing_create(destination, *args, **kwargs):
        destination.path.parent.mkdir(parents=True, exist_ok=True)
        destination.path.write_bytes(b"concurrent host owner\n")
        return original(destination, *args, **kwargs)

    monkeypatch.setattr(writer, "_create_file", competing_create)
    with pytest.raises(HostProjectionRefusal) as caught:
        project_typed_packages(repo, PACKAGES)
    assert caught.value.code == "HOST_PROJECTION_CHANGED"
    assert rival.read_bytes() == b"concurrent host owner\n"
    assert not (repo / HOST_SKILL_ROOTS[-1] / PACKAGES[-1][0]).exists()


def test_identical_file_changed_after_preflight_refuses_before_creating(
    repo: Path, monkeypatch
) -> None:
    from anomalon.omega_engine.operations.use_cases.packaging import project_typed_contracts as writer

    project_typed_packages(repo, PACKAGES)
    removed = repo / HOST_SKILL_ROOTS[0] / PACKAGES[0][0] / "SKILL.md"
    removed.unlink()
    changed = repo / HOST_SKILL_ROOTS[-1] / PACKAGES[-1][0] / "SKILL.md"
    original = writer._project

    def changed_after_preflight(destinations, *args, **kwargs):
        changed.write_bytes(b"new host edits\n")
        return original(destinations, *args, **kwargs)

    monkeypatch.setattr(writer, "_project", changed_after_preflight)
    with pytest.raises(HostProjectionRefusal) as caught:
        project_typed_packages(repo, PACKAGES)
    assert caught.value.code == "HOST_PROJECTION_CONFLICT"
    assert changed.read_bytes() == b"new host edits\n"
    assert not removed.exists()


def test_operating_system_write_error_is_typed_and_never_success(repo: Path, monkeypatch) -> None:
    original = Path.open

    def denied(path, *args, **kwargs):
        if args and args[0] == "xb":
            raise PermissionError("controlled filesystem write denial")
        return original(path, *args, **kwargs)

    monkeypatch.setattr(Path, "open", denied)
    with pytest.raises(HostProjectionRefusal) as caught:
        project_typed_packages(repo, PACKAGES)
    assert caught.value.code == "HOST_PROJECTION_IO_ERROR"
    assert not any(
        (repo / host / skill / "SKILL.md").exists()
        for skill, _ in PACKAGES
        for host in HOST_SKILL_ROOTS
    )


def test_concurrent_identical_file_creation_still_refuses(repo: Path, monkeypatch) -> None:
    from anomalon.omega_engine.operations.use_cases.packaging import project_typed_contracts as writer

    original = writer._create_file

    def competing_create(destination, *args, **kwargs):
        destination.path.parent.mkdir(parents=True, exist_ok=True)
        destination.path.write_bytes(destination.content)
        return original(destination, *args, **kwargs)

    monkeypatch.setattr(writer, "_create_file", competing_create)
    with pytest.raises(HostProjectionRefusal) as caught:
        project_typed_packages(repo, PACKAGES)
    assert caught.value.code == "HOST_PROJECTION_CHANGED"
    path = repo / HOST_SKILL_ROOTS[0] / PACKAGES[0][0] / "SKILL.md"
    assert path.read_bytes() == PACKAGES[0][1]


def test_post_creation_error_is_typed_and_preserves_created_bytes(repo: Path, monkeypatch) -> None:
    from anomalon.omega_engine.operations.use_cases.packaging import project_typed_contracts as writer

    original = writer._create_file
    count = 0

    def interrupted_create(destination, *args, **kwargs):
        nonlocal count
        count += 1
        if count == 2:
            raise OSError("controlled later write interruption")
        return original(destination, *args, **kwargs)

    monkeypatch.setattr(writer, "_create_file", interrupted_create)
    with pytest.raises(HostProjectionRefusal) as caught:
        project_typed_packages(repo, PACKAGES)
    assert caught.value.code == "HOST_PROJECTION_IO_ERROR"
    first = repo / HOST_SKILL_ROOTS[0] / PACKAGES[0][0] / "SKILL.md"
    assert first.read_bytes() == PACKAGES[0][1]
    assert not (repo / HOST_SKILL_ROOTS[1] / PACKAGES[0][0] / "SKILL.md").exists()
    monkeypatch.setattr(writer, "_create_file", original)
    assert len(project_typed_packages(repo, PACKAGES)) == len(PACKAGES) * len(HOST_SKILL_ROOTS)
    assert len(project_typed_packages(repo, PACKAGES, check=True)) == len(PACKAGES) * len(HOST_SKILL_ROOTS)


def test_projection_preserves_supplied_utf8_newline_bytes(repo: Path) -> None:
    content = "---\r\nname: woland-claim-audit\r\n---\r\nFinite \u03c9 evidence.\r\n".encode()
    paths = project_typed_packages(repo, ((PACKAGES[0][0], content),))
    assert len(paths) == len(HOST_SKILL_ROOTS)
    assert all((repo / path).read_bytes() == content for path in paths)


def test_root_with_nul_is_a_typed_refusal(repo: Path) -> None:
    before = _snapshot(repo)
    with pytest.raises(HostProjectionRefusal) as caught:
        project_typed_packages(repo / "invalid\x00root", PACKAGES)
    assert caught.value.code == "HOST_PROJECTION_INVALID_REQUEST"
    assert _snapshot(repo) == before
