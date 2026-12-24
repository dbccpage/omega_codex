"""Custody rows for P2-E10 through P2-E15 and P2-E17 through P2-E19.

AuthorityEffect: None. No ADMIT row. No PORT row. A DUPLICATE row names a
same-oid file in the live package. These rows do not mark a registry test
passing, and they do not restore a deleted archive.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import tempfile
from collections import Counter
from pathlib import Path

RECORDS = Path(__file__).resolve().parents[1] / "analyze_routine" / "phase2" / "records"
ROOT = Path(__file__).resolve().parents[4]
S0 = "276b6705a345e82c8777e9afe91464195a54b075"
FILES = {
    "P2-E10": "p2_e10.jsonl",
    "P2-E11": "p2_e11.jsonl",
    "P2-E12": "p2_e12.jsonl",
    "P2-E13": "p2_e13.jsonl",
    "P2-E14": "p2_e14.jsonl",
    "P2-E15": "p2_e15.jsonl",
    "P2-E17": "p2_e17.jsonl",
    "P2-E18": "p2_e18.jsonl",
    "P2-E19": "p2_e19.jsonl",
}
LIVE_ROOT = {
    "P2-E10": "omega_engine_government/",
    "P2-E11": "omega_engine_operations/",
    "P2-E12": "omega_engine_applications/",
    "P2-E14": "omega_engine_pfp/",
}
ALLOWED = {"source", "test", "doc", "generated-template", "fixture", "receipt", "catalog"}


def _rows(name: str) -> list[dict]:
    text = (RECORDS / name).read_text(encoding="utf-8")
    assert "\r" not in text
    return [json.loads(line) for line in text.splitlines() if line.strip()]


def _partition() -> dict[str, list[str]]:
    path = (
        ROOT
        / "experiments"
        / "anomalon"
        / "omega_engine_moscow"
        / "analyze_routine"
        / "phase2"
        / "p2_e00"
        / "partition_map.json"
    )
    data = json.loads(path.read_text(encoding="utf-8"))
    found = {epic: [] for epic in FILES}
    for group in data["groups"]:
        parent = group["parent"]
        if parent in found:
            found[parent].extend(group["paths"])
    for epic, paths in found.items():
        assert len(paths) == len(set(paths)), epic
        found[epic] = sorted(paths)
    return found


def _blob_sha256(paths: list[str]) -> dict[str, tuple[int, str, str]]:
    """Hash immutable S0 blobs. Return path -> (size, sha256, oid)."""
    with tempfile.TemporaryFile() as requests:
        for path in paths:
            assert "\n" not in path and "\r" not in path, path
            requests.write(f"{S0}:{path}\n".encode("utf-8"))
        requests.seek(0)
        proc = subprocess.Popen(
            ["git", "cat-file", "--batch"],
            cwd=ROOT,
            stdin=requests,
            stdout=subprocess.PIPE,
        )
        assert proc.stdout is not None
        try:
            found: dict[str, tuple[int, str, str]] = {}
            for path in paths:
                header = proc.stdout.readline()
                parts = header.split()
                assert len(parts) == 3 and parts[1] == b"blob", (path, header)
                size = int(parts[2])
                data = proc.stdout.read(size)
                assert len(data) == size, path
                assert proc.stdout.read(1) == b"\n", path
                found[path] = (size, hashlib.sha256(data).hexdigest(), parts[0].decode("ascii"))
            assert proc.stdout.read(1) == b""
            assert proc.wait() == 0
            return found
        finally:
            proc.stdout.close()
            if proc.poll() is None:
                proc.kill()
            proc.wait()


def _live_path(why: str) -> str:
    marker = ". The moscow path is not a second implementation."
    prefix = "Same bytes as "
    assert why.startswith(prefix), why
    rest = why[len(prefix) :]
    assert marker in rest, why
    return rest.split(marker, 1)[0]


def _head_oid(path: str) -> str | None:
    completed = subprocess.run(
        ["git", "rev-parse", f"HEAD:{path}"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    if completed.returncode != 0:
        return None
    return completed.stdout.strip()


def test_rows_cover_the_partition_and_add_no_port() -> None:
    """Every partition path has one row. Nothing is admitted or ported."""
    expected = _partition()
    seen = Counter()
    for epic, name in FILES.items():
        rows = _rows(name)
        assert [row["path"] for row in rows] == expected[epic]
        for row in rows:
            assert row["disposition"] in {"DUPLICATE", "OUT", "CUSTODY"}
            assert row["disposition"] != "ADMIT"
            assert row["disposition"] != "PORT"
            assert row["kind"] in ALLOWED
            assert row["blocker"] == ""
            assert row["negative_control"].endswith("AuthorityEffect stays None.")
            assert row["test"] == "Hash check against the recorded sha256."
            assert len(row["sha256"]) == 64
            seen[f"{epic}:{row['disposition']}"] += 1
        if epic == "P2-E13":
            assert {row["disposition"] for row in rows} == {"CUSTODY"}
        if epic in {"P2-E15", "P2-E17", "P2-E18", "P2-E19"}:
            assert {row["disposition"] for row in rows} == {"OUT"}
    assert seen["P2-E17:OUT"] == 7
    assert seen["P2-E13:CUSTODY"] == len(expected["P2-E13"])


def test_duplicate_rows_name_the_same_head_blob() -> None:
    """A DUPLICATE claim is the live path whose HEAD oid equals the S0 oid."""
    for epic in ("P2-E10", "P2-E11", "P2-E12", "P2-E14"):
        root = LIVE_ROOT[epic]
        for row in _rows(FILES[epic]):
            if row["disposition"] != "DUPLICATE":
                assert "Same bytes as " not in row["why"]
                continue
            live = _live_path(row["why"])
            assert live.startswith(root), live
            assert _head_oid(row["path"]) is None
            assert _head_oid(live) is not None


def test_s0_bytes_match_the_recorded_hash() -> None:
    """The recorded sha256 is the S0 blob, not a checkout-normalized copy."""
    paths = [row["path"] for epic in FILES for row in _rows(FILES[epic])]
    blobs = _blob_sha256(paths)
    for epic, name in FILES.items():
        for row in _rows(name):
            size, digest, oid = blobs[row["path"]]
            assert row["byte_size"] == size
            assert row["sha256"] == digest
            if row["disposition"] == "DUPLICATE":
                live = _live_path(row["why"])
                assert _head_oid(live) == oid


def test_callers_named_by_the_boundary_epics_are_absent() -> None:
    """tape_rules and the operad crate name are not called from the retinue crates."""
    for needle in ("tape_rules", "omega_moscow_operads"):
        completed = subprocess.run(
            [
                "git",
                "grep",
                "-l",
                needle,
                "HEAD",
                "--",
                "src/omega_engine/woland",
                "src/rust/omega_engine/woland_v013",
            ],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        assert completed.returncode == 1, completed.stdout
        assert completed.stdout.strip() == ""
    phase = (
        ROOT
        / "experiments"
        / "anomalon"
        / "omega_engine_moscow"
        / "analyze_routine"
        / "PHASE2.md"
    ).read_text(encoding="utf-8")
    assert "There is no P2-E24" in phase
    assert "w_run_certificate" in phase
