"""Finite real-Git inputs, offline capsule replay, and actual shipped custody.

Fixture IDs replace both approved revision constants only as finite inputs.
They do not verify the production A/B pair; the separate shipped-event test
does, without first regenerating its subject. AuthorityEffect: None.
Object content does not establish current ancestry or merge policy.
"""

from __future__ import annotations

import base64
import copy
import hashlib
import json
import os
import shutil
import stat
import subprocess
import sys
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path

import pytest

from anomalon.omega_engine.operations.use_cases.verification import woland_consolidation as gate
from anomalon.omega_engine.operations.use_cases.verification import (
    woland_forward_custody as forward,
)

BEFORE = (
    b'"""\r\nfile_location: omega_engine_woland/domain/research\r\n"""\r\nVALUE = 1\r\n'
)
AFTER = BEFORE.replace(b"/domain/research", b"/use_cases/research", 1)


def _fixture_environment() -> dict[str, str]:
    environment = dict(os.environ)
    result = subprocess.run(
        ["git", "rev-parse", "--local-env-vars"],
        env=environment,
        capture_output=True,
        check=True,
        timeout=30,
    )
    for name in result.stdout.decode("ascii").splitlines():
        environment.pop(name, None)
    for name in tuple(environment):
        if name.startswith(("GIT_AUTHOR_", "GIT_COMMITTER_")):
            environment.pop(name)
    environment.update(
        GIT_NO_REPLACE_OBJECTS="1",
        GIT_CONFIG_NOSYSTEM="1",
        GIT_CONFIG_GLOBAL=os.devnull,
    )
    return environment


def _fixture_git(
    root: Path,
    environment: dict[str, str],
    *args: str,
    check: bool = True,
) -> subprocess.CompletedProcess:
    return subprocess.run(
        [
            "git",
            "-C",
            str(root),
            "-c",
            "user.name=Woland finite custody fixture",
            "-c",
            "user.email=fixture@example.invalid",
            "-c",
            "core.autocrlf=false",
            "-c",
            f"core.hooksPath={root.parent / 'no-hooks'}",
            "-c",
            "commit.gpgsign=false",
            "-c",
            "init.templateDir=",
            *args,
        ],
        env=environment,
        check=check,
        capture_output=True,
        timeout=30,
    )


def _commit(root: Path, environment: dict[str, str], message: str) -> str:
    _fixture_git(root, environment, "commit", "-m", message)
    return _fixture_git(root, environment, "rev-parse", "HEAD").stdout.decode().strip()


def _object_id(payload: bytes, kind: str = "blob") -> str:
    header = f"{kind} {len(payload)}\0".encode("ascii")
    return hashlib.sha1(header + payload, usedforsecurity=False).hexdigest()


@dataclass(frozen=True)
class _Fixture:
    root: Path
    environment: dict[str, str]
    source: str
    successor: str
    manifest: dict


@pytest.fixture
def make_relocation(tmp_path, monkeypatch):
    count = 0

    def create(*, entries=None, variant=None):
        nonlocal count
        root = tmp_path / f"fixture-{count}"
        count += 1
        root.mkdir()
        # Clear hook-inherited selection BEFORE init; no global config writes.
        environment = _fixture_environment()
        _fixture_git(root, environment, "init", "--initial-branch=main")
        manifest = {
            "schema": "omega.woland.consolidation.v1",
            "authority_effect": "None",
            "entries": entries
            if entries is not None
            else [
                {
                    "source": forward.ORIGINAL_SOURCE,
                    "destination": forward.OLD_SOURCE,
                    "disposition": "relocated",
                }
            ],
        }
        manifest_path = root / forward.HISTORICAL_MANIFEST
        manifest_path.parent.mkdir(parents=True)
        manifest_path.write_bytes((json.dumps(manifest) + "\n").encode())
        old, new = root / forward.OLD_SOURCE, root / forward.NEW_SOURCE
        old.parent.mkdir(parents=True)
        new.parent.mkdir(parents=True)
        # Retained siblings force absence checks to traverse the complete path.
        siblings = [old.with_name("retained.py"), new.with_name("retained.py")]
        for sibling in siblings:
            sibling.write_bytes(b"RETAINED = True\n")
        old.write_bytes(BEFORE)
        source_paths = [
            forward.OLD_SOURCE,
            forward.HISTORICAL_MANIFEST,
            *(path.relative_to(root).as_posix() for path in siblings),
        ]
        if variant == "existing_target":
            new.write_bytes(AFTER)
            source_paths.append(forward.NEW_SOURCE)
        _fixture_git(root, environment, "add", "--", *source_paths)
        if variant == "source_link_mode":
            _fixture_git(
                root,
                environment,
                "update-index",
                "--cacheinfo",
                f"120000,{_object_id(BEFORE)},{forward.OLD_SOURCE}",
            )
        if variant == "both_executable":
            _fixture_git(
                root, environment, "update-index", "--chmod=+x", forward.OLD_SOURCE
            )
        if variant == "missing_source":
            _fixture_git(
                root, environment, "update-index", "--force-remove", forward.OLD_SOURCE
            )
        source = _commit(root, environment, "finite source A")
        if variant == "wrong_parent":
            (root / "intervening.txt").write_bytes(b"Not the approved parent A.\n")
            _fixture_git(root, environment, "add", "--", "intervening.txt")
            _commit(root, environment, "finite intervening parent")
        old.unlink()
        new.write_bytes(AFTER)
        successor_paths = [forward.OLD_SOURCE, forward.NEW_SOURCE]
        if variant == "source_body":
            new.write_bytes(AFTER + b"UNDECLARED_CHANGE = True\r\n")
        elif variant == "restored_predecessor":
            old.write_bytes(BEFORE)
        elif variant == "historical_bytes":
            manifest_path.write_bytes(b" " + manifest_path.read_bytes())
            successor_paths.append(forward.HISTORICAL_MANIFEST)
        if variant == "missing_source":
            successor_paths.remove(forward.OLD_SOURCE)
        _fixture_git(root, environment, "add", "--", *successor_paths)
        if variant in {"target_link_mode", "target_gitlink_mode"}:
            mode = "120000" if variant == "target_link_mode" else "160000"
            blob = _object_id(AFTER) if mode == "120000" else source
            _fixture_git(
                root,
                environment,
                "update-index",
                "--cacheinfo",
                f"{mode},{blob},{forward.NEW_SOURCE}",
            )
        if variant in {"changed_mode", "both_executable"}:
            _fixture_git(
                root, environment, "update-index", "--chmod=+x", forward.NEW_SOURCE
            )
        successor = _commit(root, environment, "finite relocation B")
        if variant == "extra_parent":
            tree = (
                _fixture_git(root, environment, "rev-parse", f"{successor}^{{tree}}")
                .stdout.decode()
                .strip()
            )
            other = (
                _fixture_git(
                    root,
                    environment,
                    "commit-tree",
                    tree,
                    "-m",
                    "finite unrelated root",
                )
                .stdout.decode()
                .strip()
            )
            successor = (
                _fixture_git(
                    root,
                    environment,
                    "commit-tree",
                    tree,
                    "-p",
                    source,
                    "-p",
                    other,
                    "-m",
                    "finite extra parent B",
                )
                .stdout.decode()
                .strip()
            )
            _fixture_git(root, environment, "update-ref", "HEAD", successor)
        # Explicit finite approval inputs, never production-source proof.
        monkeypatch.setattr(forward, "SOURCE_REVISION", source)
        monkeypatch.setattr(forward, "SUCCESSOR_REVISION", successor)
        return _Fixture(root, environment, source, successor, manifest)

    return create


@pytest.fixture
def relocation(make_relocation):
    return make_relocation()


def _event(relocation: _Fixture) -> dict:
    return forward.measure_forward_custody(relocation.root, relocation.successor)


def _objects(event: dict) -> list[dict]:
    return event["git_object_capsule"]["objects"]


def _duplicate_event_member(
    event: dict,
    path: tuple[str | int, ...],
    key: str,
    *,
    same_value: bool,
    escaped_key: bool,
) -> str:
    record = event
    for step in path:
        record = record[step]
    encoded_record = json.dumps(record, separators=(",", ":"))
    encoded_event = json.dumps(event, separators=(",", ":"))
    assert encoded_event.count(encoded_record) == 1
    first_value = record[key] if same_value else "invalid-first-value"
    first_key = f'"\\u{ord(key[0]):04x}{key[1:]}"' if escaped_key else json.dumps(key)
    duplicate = f"{{{first_key}:{json.dumps(first_value)},{encoded_record[1:]}"
    encoded_event = encoded_event.replace(encoded_record, duplicate, 1)
    # An otherwise complete, valid envelope: ordinary last-key-wins loading
    # discards only our injected first value, including escaped-equivalent keys.
    assert json.loads(encoded_event) == event
    return encoded_event


def _forbid_subprocess(monkeypatch):
    def refused(*args, **kwargs):
        pytest.fail("offline custody replay attempted a subprocess query")

    monkeypatch.setattr(subprocess, "run", refused)
    monkeypatch.setattr(subprocess, "Popen", refused)
    monkeypatch.setattr(os, "system", refused)
    monkeypatch.setattr(os, "popen", refused)


@contextmanager
def _redirect_ancestor(root: Path, relative_file: str, destination: Path):
    ancestor = (root / relative_file).parent
    assert ancestor.resolve().is_relative_to(root.resolve())
    assert destination.resolve().is_relative_to(root.parent.resolve())
    assert not destination.exists()
    ancestor.rename(destination)
    try:
        if os.name == "nt":
            subprocess.run(
                ["cmd", "/c", "mklink", "/J", str(ancestor), str(destination)],
                check=True,
                capture_output=True,
                timeout=30,
            )
        else:
            ancestor.symlink_to(destination, target_is_directory=True)
        assert ancestor.resolve() == destination.resolve()
        yield
    finally:
        # Detach only the created redirect; never recurse through its target.
        if ancestor.exists() or ancestor.is_symlink():
            assert ancestor.resolve() == destination.resolve()
            if os.name == "nt":
                os.rmdir(ancestor)
            else:
                ancestor.unlink()
        destination.rename(ancestor)


def test_real_git_fixture_measures_independent_object_and_byte_identities(relocation):
    event = _event(relocation)
    assert event["schema"] == "omega.woland.forward_custody.v2"
    assert event["authority_effect"] == "None"
    assert event["mutation_shape"] == "CONTENT_CHANGED"
    assert event["change_scope"] == "module_location_header_only"
    assert event["predecessor"] == {
        "revision": relocation.source,
        "path": forward.OLD_SOURCE,
        "git_blob": _object_id(BEFORE),
        "sha256": hashlib.sha256(BEFORE).hexdigest(),
    }
    assert event["successor"] == {
        "revision": relocation.successor,
        "path": forward.NEW_SOURCE,
        "git_blob": _object_id(AFTER),
        "sha256": hashlib.sha256(AFTER).hexdigest(),
    }
    historical = (relocation.root / forward.HISTORICAL_MANIFEST).read_bytes()
    assert event["historical_manifest"] == {
        "path": forward.HISTORICAL_MANIFEST,
        "git_blob": _object_id(historical),
        "sha256": hashlib.sha256(historical).hexdigest(),
    }
    assert event["git_object_capsule"]["schema"] == "omega.git.object_capsule.v1"
    rows = _objects(event)
    assert {row["git_object"] for row in rows if row["kind"] == "commit"} == {
        relocation.source,
        relocation.successor,
    }
    assert {row["git_object"] for row in rows if row["kind"] == "blob"} == {
        _object_id(BEFORE),
        _object_id(AFTER),
    }
    assert any(row["kind"] == "tree" for row in rows)
    assert len({row["git_object"] for row in rows}) == len(rows)
    assert _object_id(historical) not in {row["git_object"] for row in rows}
    for row in rows:
        raw = base64.b64decode(row["base64"], validate=True)
        assert _object_id(raw, row["kind"]) == row["git_object"]
        actual = _fixture_git(
            relocation.root,
            relocation.environment,
            "cat-file",
            row["kind"],
            row["git_object"],
        ).stdout
        assert raw == actual
    assert (
        forward.validate_forward_custody(relocation.root, json.loads(json.dumps(event)))
        == event
    )


def test_shipped_event_replays_the_actual_approved_pair_without_git(monkeypatch):
    path = gate.REPO_ROOT / gate.FORWARD_EVENT
    assert path.is_file(), path
    before = path.read_bytes()
    event = forward.decode_forward_custody_event(before.decode("utf-8"))
    _forbid_subprocess(monkeypatch)
    assert forward.validate_forward_custody(gate.REPO_ROOT, event) == event
    assert event["predecessor"]["revision"] == forward.SOURCE_REVISION
    assert event["successor"]["revision"] == forward.SUCCESSOR_REVISION
    assert path.read_bytes() == before


def test_capsule_replays_offline_in_unrelated_git_without_original_objects(
    relocation, tmp_path, monkeypatch
):
    event = _event(relocation)
    copied = tmp_path / "unrelated-copy"
    copied.mkdir()
    environment = _fixture_environment()
    _fixture_git(copied, environment, "init", "--initial-branch=unrelated")
    for name in (forward.HISTORICAL_MANIFEST, forward.NEW_SOURCE):
        target = copied / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes((relocation.root / name).read_bytes())
    receipt_path = copied / gate.FORWARD_EVENT
    receipt_path.write_bytes(json.dumps(event).encode())
    _fixture_git(
        copied,
        environment,
        "add",
        "--",
        forward.HISTORICAL_MANIFEST,
        forward.NEW_SOURCE,
        gate.FORWARD_EVENT,
    )
    unrelated_head = _commit(copied, environment, "unrelated copied current tree")
    assert unrelated_head not in {relocation.source, relocation.successor}
    for revision in (relocation.source, relocation.successor):
        absent = _fixture_git(
            copied, environment, "cat-file", "-e", revision, check=False
        )
        assert absent.returncode != 0, "offline fixture retained an original commit"
    # Remove only this new finite repository, including Windows read-only objects.
    assert relocation.root.resolve().parent == tmp_path.resolve()
    assert relocation.root.name.startswith("fixture-")

    def remove_readonly(function, path, exc):
        assert Path(path).resolve().is_relative_to(relocation.root.resolve())
        os.chmod(path, stat.S_IWRITE)
        function(path)

    shutil.rmtree(relocation.root, onexc=remove_readonly)
    assert not relocation.root.exists()
    _forbid_subprocess(monkeypatch)
    copied_event = json.loads(receipt_path.read_bytes())
    assert forward.validate_forward_custody(copied, copied_event) == event
    assert (
        "No current-HEAD ancestry or merge-mode requirement; object content only."
        in event["nonclaims"]
    )


def test_future_python_changes_do_not_rewrite_or_invalidate_the_event(relocation):
    event = _event(relocation)
    new = relocation.root / forward.NEW_SOURCE
    new.write_bytes(AFTER + b"LATER_CHANGE = True\r\n")
    assert forward.validate_forward_custody(relocation.root, event) == event
    _fixture_git(
        relocation.root, relocation.environment, "add", "--", forward.NEW_SOURCE
    )
    _commit(relocation.root, relocation.environment, "ordinary later Python edit")
    assert forward.validate_forward_custody(relocation.root, event) == event
    assert hashlib.sha256(new.read_bytes()).hexdigest() != event["successor"]["sha256"]


def test_equal_executable_source_modes_are_valid_real_git_inputs(make_relocation):
    relocation = make_relocation(variant="both_executable")
    event = _event(relocation)
    assert forward.validate_forward_custody(relocation.root, event) == event
    assert event["predecessor"]["git_blob"] == _object_id(BEFORE)
    assert event["successor"]["git_blob"] == _object_id(AFTER)


def test_fixture_init_and_measurement_ignore_hook_inherited_git_selection(
    make_relocation, monkeypatch, tmp_path
):
    unrelated = tmp_path / "unrelated"
    unrelated.mkdir()
    sentinel = unrelated / "keep.txt"
    sentinel.write_bytes(b"must remain unchanged")
    for name, value in {
        "GIT_DIR": unrelated / ".git",
        "GIT_WORK_TREE": unrelated,
        "GIT_INDEX_FILE": unrelated / "index",
        "GIT_OBJECT_DIRECTORY": unrelated / "objects",
        "GIT_ALTERNATE_OBJECT_DIRECTORIES": unrelated / "alternates",
    }.items():
        monkeypatch.setenv(name, str(value))
    relocation = make_relocation()
    event = _event(relocation)
    assert forward.validate_forward_custody(relocation.root, event) == event
    assert sentinel.read_bytes() == b"must remain unchanged"
    assert sorted(path.name for path in unrelated.iterdir()) == ["keep.txt"]


class _String(str):
    pass


class _List(list):
    pass


class _Dict(dict):
    pass


@pytest.mark.parametrize(
    "path,value",
    [
        (("schema",), _String("omega.woland.forward_custody.v2")),
        (("schema",), "wrong.schema"),
        (("authority_effect",), None),
        (("authority_effect",), "Write"),
        (("authority_effect",), _String("None")),
        (("mutation_shape",), "PATH_ONLY"),
        (("change_scope",), "anything"),
        (("historical_manifest", "path"), "../manifest.json"),
        (("historical_manifest", "sha256"), True),
        (("historical_manifest", "git_blob"), _String("0" * 40)),
        (("predecessor",), _Dict()),
        (("predecessor", "revision"), "HEAD"),
        (("predecessor", "path"), "unaccounted.py"),
        (("successor", "revision"), "f" * 40),
        (("successor", "path"), forward.OLD_SOURCE),
        (("successor", "git_blob"), _String("0" * 40)),
        (("successor", "sha256"), 0),
        (("nonclaims",), tuple(forward.NONCLAIMS)),
        (("nonclaims",), _List(forward.NONCLAIMS)),
        (("git_object_capsule",), _Dict()),
        (("git_object_capsule", "schema"), "wrong.capsule"),
        (("git_object_capsule", "objects"), ()),
        (("git_object_capsule", "objects"), _List()),
        (("git_object_capsule", "objects", 0), _Dict()),
        (("git_object_capsule", "objects", 0, "git_object"), True),
        (("git_object_capsule", "objects", 0, "kind"), "tag"),
        (("git_object_capsule", "objects", 0, "kind"), _String("commit")),
        (("git_object_capsule", "objects", 0, "base64"), b"YWJj"),
    ],
)
def test_malformed_event_refuses_before_capsule_replay(
    relocation, monkeypatch, path, value
):
    event = _event(relocation)
    replay = forward._replay_capsule
    visited = []

    def observed(root, snapshot):
        visited.append(snapshot)
        return replay(root, snapshot)

    monkeypatch.setattr(forward, "_replay_capsule", observed)
    assert forward.validate_forward_custody(relocation.root, event) == event
    assert len(visited) == 1, "the real positive control must reach capsule replay"
    parent = event
    for key in path[:-1]:
        parent = parent[key]
    parent[path[-1]] = value
    with pytest.raises(forward.ForwardCustodyError, match="invalid"):
        forward.validate_forward_custody(relocation.root, event)
    assert len(visited) == 1, "malformed envelope reached object replay"


@pytest.mark.parametrize("event", [None, True, [], {}, {"unexpected": True}, _Dict()])
def test_wrong_record_shapes_refuse_before_capsule_replay(tmp_path, monkeypatch, event):
    monkeypatch.setattr(
        forward,
        "_replay_capsule",
        lambda *args: pytest.fail("malformed event reached replay"),
    )
    with pytest.raises(
        forward.ForwardCustodyError, match="invalid forward event fields"
    ):
        forward.validate_forward_custody(tmp_path, event)


@pytest.mark.parametrize("section", ["event", "predecessor", "capsule_object", "key"])
def test_valid_fields_in_dict_subclasses_still_refuse_before_replay(
    relocation, monkeypatch, section
):
    event = _event(relocation)
    assert forward.validate_forward_custody(relocation.root, event) == event
    if section == "event":
        event = _Dict(event)
    elif section == "predecessor":
        event[section] = _Dict(event[section])
    elif section == "capsule_object":
        _objects(event)[0] = _Dict(_objects(event)[0])
    else:
        value = event.pop("schema")
        event[_String("schema")] = value
    monkeypatch.setattr(
        forward,
        "_replay_capsule",
        lambda *args: pytest.fail("inexact dict reached replay"),
    )
    with pytest.raises(forward.ForwardCustodyError, match="invalid"):
        forward.validate_forward_custody(relocation.root, event)


@pytest.mark.parametrize(
    "section,field,width",
    [
        ("historical_manifest", "sha256", 64),
        ("historical_manifest", "git_blob", 40),
        ("predecessor", "git_blob", 40),
        ("predecessor", "sha256", 64),
        ("successor", "git_blob", 40),
        ("successor", "sha256", 64),
    ],
)
def test_substituted_object_or_byte_identity_refuses(relocation, section, field, width):
    event = _event(relocation)
    event[section][field] = "0" * width
    message = (
        "current historical manifest differs from capsule binding"
        if section == "historical_manifest"
        else "forward event differs from capsule source objects"
    )
    with pytest.raises(forward.ForwardCustodyError, match=message):
        forward.validate_forward_custody(relocation.root, event)


@pytest.mark.parametrize("kind", ["commit", "tree", "blob"])
def test_each_required_object_kind_cannot_be_omitted_or_tampered(relocation, kind):
    event = _event(relocation)
    row = next(row for row in _objects(event) if row["kind"] == kind)
    omitted = copy.deepcopy(event)
    _objects(omitted).remove(row)
    with pytest.raises(
        forward.ForwardCustodyError, match=f"missing capsule {kind} object"
    ):
        forward.validate_forward_custody(relocation.root, omitted)
    damaged = copy.deepcopy(event)
    target = next(
        item for item in _objects(damaged) if item["git_object"] == row["git_object"]
    )
    target["base64"] = base64.b64encode(
        base64.b64decode(target["base64"]) + b"damage"
    ).decode()
    with pytest.raises(
        forward.ForwardCustodyError, match="capsule Git object hash mismatch"
    ):
        forward.validate_forward_custody(relocation.root, damaged)


@pytest.mark.parametrize(
    "damage",
    [
        "duplicate",
        "extra_blob",
        "historical_blob",
        "invalid_base64",
        "wrong_kind",
        "empty",
    ],
)
def test_capsule_rejects_nonexact_object_census(relocation, damage):
    event = _event(relocation)
    rows = _objects(event)
    if damage == "duplicate":
        rows.append(copy.deepcopy(rows[0]))
    elif damage in {"extra_blob", "historical_blob"}:
        raw = b"unvisited but correctly hashed blob"
        if damage == "historical_blob":
            raw = (relocation.root / forward.HISTORICAL_MANIFEST).read_bytes()
        rows.append(
            {
                "kind": "blob",
                "git_object": _object_id(raw),
                "base64": base64.b64encode(raw).decode(),
            }
        )
    elif damage == "invalid_base64":
        rows[0]["base64"] = "not base64!"
    elif damage == "wrong_kind":
        row = next(row for row in rows if row["kind"] == "commit")
        row["kind"] = "blob"
    else:
        rows.clear()
    expected = {
        "duplicate": "duplicate capsule Git object",
        "extra_blob": "unused capsule Git objects",
        "historical_blob": "unused capsule Git objects",
        "invalid_base64": "invalid capsule base64 encoding",
        "wrong_kind": "capsule Git object hash mismatch",
        "empty": "invalid capsule objects",
    }
    with pytest.raises(forward.ForwardCustodyError, match=expected[damage]):
        forward.validate_forward_custody(relocation.root, event)


@pytest.mark.parametrize(
    "side,other", [("predecessor", "successor"), ("successor", "predecessor")]
)
def test_source_blob_descriptor_must_match_its_committed_tree_path(
    relocation, side, other
):
    event = _event(relocation)
    assert event[side]["git_blob"] != event[other]["git_blob"]
    event[side]["git_blob"] = event[other]["git_blob"]
    event[side]["sha256"] = event[other]["sha256"]
    with pytest.raises(
        forward.ForwardCustodyError,
        match="forward event differs from capsule source objects",
    ):
        forward.validate_forward_custody(relocation.root, event)


@pytest.mark.parametrize(
    "mutation,message",
    [
        ("missing_target", "missing regular forward target"),
        ("directory_target", "missing regular forward target"),
        ("restored_predecessor", "forward predecessor restored"),
        ("historical_bytes", "historical manifest"),
        ("missing_manifest", "historical manifest"),
    ],
)
def test_current_custody_damage_refuses(relocation, mutation, message):
    event = _event(relocation)
    target = relocation.root / forward.NEW_SOURCE
    manifest = relocation.root / forward.HISTORICAL_MANIFEST
    if mutation in {"missing_target", "directory_target"}:
        target.unlink()
        if mutation == "directory_target":
            target.mkdir()
    elif mutation == "restored_predecessor":
        (relocation.root / forward.OLD_SOURCE).write_bytes(b"# forbidden shim\n")
    elif mutation == "missing_manifest":
        manifest.unlink()
    else:
        manifest.write_bytes(manifest.read_bytes() + b"\n")
    with pytest.raises(forward.ForwardCustodyError, match=message):
        forward.validate_forward_custody(relocation.root, event)


@pytest.mark.parametrize(
    "relative_file,message",
    [
        (
            forward.HISTORICAL_MANIFEST,
            "current historical manifest escapes repository root",
        ),
        (forward.NEW_SOURCE, "current forward target escapes repository root"),
    ],
)
def test_outside_root_ancestor_redirect_refuses(relocation, relative_file, message):
    event = _event(relocation)
    destination = relocation.root.parent / "outside-redirect"
    with _redirect_ancestor(relocation.root, relative_file, destination):
        leaf = relocation.root / relative_file
        assert leaf.is_file() and not leaf.is_symlink()
        assert not leaf.resolve().is_relative_to(relocation.root.resolve())
        with pytest.raises(forward.ForwardCustodyError, match=message):
            forward.validate_forward_custody(relocation.root, event)
    assert forward.validate_forward_custody(relocation.root, event) == event


@pytest.mark.parametrize(
    "relative_file", [forward.HISTORICAL_MANIFEST, forward.NEW_SOURCE]
)
def test_within_root_ancestor_redirect_keeps_content_custody_valid(
    relocation, relative_file
):
    event = _event(relocation)
    destination = relocation.root / "inside-redirect"
    with _redirect_ancestor(relocation.root, relative_file, destination):
        leaf = relocation.root / relative_file
        assert leaf.is_file() and not leaf.is_symlink()
        assert leaf.resolve().is_relative_to(relocation.root.resolve())
        assert forward.validate_forward_custody(relocation.root, event) == event
    assert forward.validate_forward_custody(relocation.root, event) == event


@pytest.mark.parametrize(
    "variant,message",
    [
        ("source_body", "module location header"),
        ("restored_predecessor", "predecessor remains"),
        ("historical_bytes", "historical manifest"),
        ("existing_target", "target already existed"),
        ("wrong_parent", "parent"),
        ("extra_parent", "recorded B.parent must be exactly A"),
        ("changed_mode", "relocation changed regular file mode"),
        ("missing_source", "committed file"),
        ("source_link_mode", "regular Git file"),
        ("target_link_mode", "regular Git file"),
        ("target_gitlink_mode", "regular Git file"),
    ],
)
def test_measured_real_git_transport_must_satisfy_each_custody_relation(
    make_relocation, variant, message
):
    relocation = make_relocation(variant=variant)
    with pytest.raises(forward.ForwardCustodyError, match=message):
        _event(relocation)


@pytest.mark.parametrize(
    "case,message",
    [
        ("unaccounted", "unaccounted historical predecessor"),
        ("collision", "collides with historical destination"),
        ("duplicate_predecessor", "unaccounted historical predecessor"),
    ],
)
def test_forward_hop_cannot_invent_or_merge_a_historical_locus(
    make_relocation, case, message
):
    entries = [
        {
            "source": forward.ORIGINAL_SOURCE,
            "destination": forward.OLD_SOURCE,
            "disposition": "relocated",
        }
    ]
    if case == "unaccounted":
        entries[0]["source"] = "unaccounted.py"
    elif case == "collision":
        entries.append(
            {
                "source": "another.py",
                "destination": forward.NEW_SOURCE,
                "disposition": "relocated",
            }
        )
    else:
        entries.append(dict(entries[0]))
    relocation = make_relocation(entries=entries)
    with pytest.raises(forward.ForwardCustodyError, match=message):
        _event(relocation)


def test_gate_accounts_only_for_the_validated_forward_predecessor(
    relocation, monkeypatch
):
    event = _event(relocation)
    path = relocation.root / gate.FORWARD_EVENT
    path.write_bytes(json.dumps(event).encode())
    # Control only the original census/listing, never forward validation's verdict.
    monkeypatch.setattr(gate, "census", lambda root: relocation.manifest)
    names = f"{forward.OLD_SOURCE}\0{forward.NEW_SOURCE}\0".encode()
    monkeypatch.setattr(gate, "git", lambda *args: names)
    assert gate.verify(relocation.root, relocation.manifest) == []
    monkeypatch.setattr(gate, "git", lambda *args: names + b"unaccounted.py\0")
    assert gate.verify(relocation.root, relocation.manifest) == [
        "listed source is not a readable file: unaccounted.py"
    ]
    damaged = copy.deepcopy(event)
    damaged["successor"]["sha256"] = "0" * 64
    for invalid_event in (None, {**event, "authority_effect": "Write"}, damaged):
        if invalid_event is None:
            path.unlink()
        else:
            path.write_bytes(json.dumps(invalid_event).encode())
        findings = gate.verify(relocation.root, relocation.manifest)
        assert any(
            finding.startswith("forward custody refused:") for finding in findings
        )
        assert f"missing migrated file: {forward.OLD_SOURCE}" in findings
        assert f"listed source is not a readable file: {forward.OLD_SOURCE}" in findings
        assert "listed source is not a readable file: unaccounted.py" in findings


@pytest.mark.parametrize(
    "path,key,same_value,escaped_key",
    [
        pytest.param((), "schema", False, False, id="event-schema"),
        pytest.param((), "authority_effect", False, False, id="event-effect"),
        pytest.param(
            ("historical_manifest",), "git_blob", False, False, id="manifest-blob"
        ),
        pytest.param(
            ("predecessor",), "revision", False, False, id="predecessor-revision"
        ),
        pytest.param(("successor",), "sha256", False, False, id="successor-sha256"),
        pytest.param(
            ("git_object_capsule",), "schema", False, False, id="capsule-schema"
        ),
        pytest.param(
            ("git_object_capsule", "objects", 0),
            "kind",
            False,
            False,
            id="object-kind",
        ),
        pytest.param(
            ("git_object_capsule", "objects", 0),
            "base64",
            False,
            False,
            id="object-base64",
        ),
        pytest.param((), "authority_effect", True, False, id="identical-values"),
        pytest.param((), "authority_effect", False, True, id="escaped-event-key"),
        pytest.param(
            ("git_object_capsule", "objects", 0),
            "base64",
            False,
            True,
            id="escaped-nested-key",
        ),
    ],
)
def test_saved_event_ingresses_refuse_duplicate_keys_in_complete_valid_envelope(
    relocation, monkeypatch, capsys, path, key, same_value, escaped_key
):
    event = _event(relocation)
    event_path = relocation.root / gate.FORWARD_EVENT
    event_path.write_bytes(json.dumps(event).encode())
    # Substitute only the finite historical census/listing, not the replay verdict.
    monkeypatch.setattr(gate, "census", lambda root: relocation.manifest)
    names = f"{forward.OLD_SOURCE}\0{forward.NEW_SOURCE}\0".encode()
    monkeypatch.setattr(gate, "git", lambda *args: names)
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "woland_forward_custody",
            "--root",
            str(relocation.root),
            "--check",
            str(event_path),
        ],
    )
    _forbid_subprocess(monkeypatch)
    # Both actual file ingress points first accept the unique-key control.
    assert forward.main() == 0
    output = capsys.readouterr()
    assert output.err == ""
    assert json.loads(output.out) == event
    assert gate.verify(relocation.root, relocation.manifest) == []

    duplicate_text = _duplicate_event_member(
        event, path, key, same_value=same_value, escaped_key=escaped_key
    )
    # The former decoder yields an actually replayable event, not a partial
    # malformed payload that an unrelated schema or custody check would reject.
    assert (
        forward.validate_forward_custody(relocation.root, json.loads(duplicate_text))
        == event
    )
    event_path.write_bytes(duplicate_text.encode())
    message = f"duplicate forward event JSON key: {key}"
    assert forward.main() == 1
    output = capsys.readouterr()
    assert output.err == ""
    assert json.loads(output.out) == {
        "status": "REFUSED",
        "error": {"code": "FORWARD_CUSTODY_REFUSED", "message": message},
        "authority_effect": "None",
    }
    assert gate.verify(relocation.root, relocation.manifest) == [
        f"forward custody refused: {message}",
        f"missing migrated file: {forward.OLD_SOURCE}",
        f"listed source is not a readable file: {forward.OLD_SOURCE}",
    ]


@pytest.mark.parametrize(
    "case,expected_error",
    [
        ("invalid_utf8", UnicodeDecodeError),
        ("integer_limit", ValueError),
    ],
)
def test_saved_event_ingresses_translate_real_file_parser_errors(
    relocation, monkeypatch, capsys, case, expected_error
):
    event = _event(relocation)
    encoded_event = json.dumps(event)
    event_path = relocation.root / gate.FORWARD_EVENT
    event_path.write_bytes(encoded_event.encode())
    monkeypatch.setattr(gate, "census", lambda root: relocation.manifest)
    names = f"{forward.OLD_SOURCE}\0{forward.NEW_SOURCE}\0".encode()
    monkeypatch.setattr(gate, "git", lambda *args: names)
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "woland_forward_custody",
            "--root",
            str(relocation.root),
            "--check",
            str(event_path),
        ],
    )
    _forbid_subprocess(monkeypatch)
    assert forward.main() == 0
    output = capsys.readouterr()
    assert output.err == ""
    assert json.loads(output.out) == event
    assert gate.verify(relocation.root, relocation.manifest) == []

    if case == "invalid_utf8":
        payload = encoded_event.encode() + b"\xff"
    else:
        # Fixture bounds only: do not change interpreter or production limits.
        digit_limit = sys.get_int_max_str_digits()
        assert 0 < digit_limit < 65_536, (
            "finite witness requires an enabled integer limit below 65,536"
        )
        replacement = "1" * (digit_limit + 1)
        original = '"authority_effect": "None"'
        assert encoded_event.count(original) == 1
        payload = encoded_event.replace(
            original, f'"authority_effect": {replacement}', 1
        ).encode()
    event_path.write_bytes(payload)
    # Independently witness the actual decoder exception, not a mocked verdict
    # or an unrelated schema rejection of this saved payload.
    with pytest.raises(expected_error) as failure:
        json.loads(event_path.read_text(encoding="utf-8"))
    assert type(failure.value) is expected_error
    message = str(failure.value)
    assert forward.main() == 1
    output = capsys.readouterr()
    assert output.err == ""
    assert json.loads(output.out) == {
        "status": "REFUSED",
        "error": {"code": "FORWARD_CUSTODY_REFUSED", "message": message},
        "authority_effect": "None",
    }
    assert gate.verify(relocation.root, relocation.manifest) == [
        f"forward custody refused: {message}",
        f"missing migrated file: {forward.OLD_SOURCE}",
        f"listed source is not a readable file: {forward.OLD_SOURCE}",
    ]


def test_saved_event_ingresses_refuse_decoded_depth_8192_by_schema(
    relocation, monkeypatch, capsys
):
    event = _event(relocation)
    encoded_event = json.dumps(event)
    event_path = relocation.root / gate.FORWARD_EVENT
    event_path.write_bytes(encoded_event.encode())
    monkeypatch.setattr(gate, "census", lambda root: relocation.manifest)
    names = f"{forward.OLD_SOURCE}\0{forward.NEW_SOURCE}\0".encode()
    monkeypatch.setattr(gate, "git", lambda *args: names)
    monkeypatch.setattr(
        sys,
        "argv",
        [
            "woland_forward_custody",
            "--root",
            str(relocation.root),
            "--check",
            str(event_path),
        ],
    )
    _forbid_subprocess(monkeypatch)
    assert forward.main() == 0
    output = capsys.readouterr()
    assert output.err == ""
    assert json.loads(output.out) == event
    assert gate.verify(relocation.root, relocation.manifest) == []

    # Pinned Python 3.14.2 decodes this finite specimen. This does not witness
    # defensive RecursionError translation or establish a parser-depth limit.
    depth = 8192
    original = '"authority_effect": "None"'
    assert encoded_event.count(original) == 1
    replacement = "[" * depth + "0" + "]" * depth
    payload = encoded_event.replace(
        original, f'"authority_effect": {replacement}', 1
    ).encode()
    event_path.write_bytes(payload)
    decoded = json.loads(event_path.read_text(encoding="utf-8"))
    nested = decoded.pop("authority_effect")
    assert decoded == {
        key: value for key, value in event.items() if key != "authority_effect"
    }
    for _ in range(depth):
        assert type(nested) is list and len(nested) == 1
        nested = nested[0]
    assert type(nested) is int and nested == 0

    # The complete envelope parses, then the exact-string authority field
    # refuses before any capsule object or current-source custody is accepted.
    message = "invalid authority_effect"
    assert forward.main() == 1
    output = capsys.readouterr()
    assert output.err == ""
    assert json.loads(output.out) == {
        "status": "REFUSED",
        "error": {"code": "FORWARD_CUSTODY_REFUSED", "message": message},
        "authority_effect": "None",
    }
    assert gate.verify(relocation.root, relocation.manifest) == [
        f"forward custody refused: {message}",
        f"missing migrated file: {forward.OLD_SOURCE}",
        f"listed source is not a readable file: {forward.OLD_SOURCE}",
    ]
