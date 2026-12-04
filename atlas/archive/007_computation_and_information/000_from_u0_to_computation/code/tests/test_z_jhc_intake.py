"""Recorded z_jhc digests resolve from the intake tree, and an edited copy does not."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import check_packet
import custody
from pfp_cc.workflow import PKG_ROOT


ROOT = Path(__file__).resolve().parents[6]
COMP = "atlas/archive/007_computation_and_information/000_from_u0_to_computation"
INVENTORY = ROOT / COMP / "source_inventory.jsonl"
ESSAYS = (
    "chatgpt_vs_jeremy_what_is_a_computation.md",
    "classical_computation_definitions.md",
    "deepseek.md",
    "fugu.md",
    "gemini_carbon_high.md",
)


def _recorded_rows():
    rows = [json.loads(line) for line in INVENTORY.read_bytes().splitlines() if line.strip()]
    return [row for row in rows if row["path"].startswith(custody.Z_JHC_RECORDED)]


def _matches(data, row) -> bool:
    return data is not None and len(data) == row["size_bytes"] and custody.digest(data) == row["sha256"]


def _head_blobs(paths):
    """One ``git cat-file --batch`` for HEAD copies of the recorded paths."""
    if not paths:
        return {}
    request = "".join(f"HEAD:{path}\n" for path in paths).encode()
    output = subprocess.check_output(["git", "-C", str(ROOT), "cat-file", "--batch"], input=request)
    found = {}
    cursor = 0
    for path in paths:
        newline = output.index(b"\n", cursor)
        header = output[cursor:newline]
        cursor = newline + 1
        if header.endswith(b" missing"):
            found[path] = None
            continue
        size = int(header.split()[-1])
        found[path] = output[cursor:cursor + size]
        cursor += size + 1
    return found


def _snapshot(row):
    return row.get("git_snapshot") or row.get("recovery_git")


class ZjhcIntake(unittest.TestCase):
    def test_recorded_digests_match_the_intake_copy_or_the_git_blob(self) -> None:
        recorded = _recorded_rows()
        self.assertGreaterEqual(len(recorded), 406)
        heads = _head_blobs([row["path"] for row in recorded])
        moved = {
            recorded_path: live
            for recorded_path, live in custody.PYTHON_MOVED.items()
            if recorded_path.startswith(custody.Z_JHC_RECORDED)
        }
        moved_heads = _head_blobs(list(moved.values()))
        graph = {"source_root": str(ROOT)}
        intake_hits = blob_hits = moved_hits = preexisting = 0
        for row in recorded:
            path = row["path"]
            self.assertFalse((ROOT / path).is_file(), path)
            intake = ROOT / custody.intake_alias(path)
            if custody.valid(intake, row):
                intake_hits += 1
                continue
            if _matches(heads[path], row):
                self.fail(f"move dropped recorded bytes for {path}")
            live = moved.get(path)
            if live is not None:
                current = ROOT / live
                if _matches(moved_heads[live], row):
                    self.assertTrue(custody.valid(current, row), path)
                    moved_hits += 1
                    continue
                if custody.valid(current, row):
                    moved_hits += 1
                    continue
            snap = _snapshot(row)
            if snap is not None:
                snap = custody.intake_snapshot(ROOT, snap)
                blob = custody.revision_bytes(graph, snap["revision"], snap["path"])
                self.assertEqual(len(blob), row["size_bytes"], path)
                self.assertEqual(custody.digest(blob), row["sha256"], path)
                blob_hits += 1
                continue
            preexisting += 1
        self.assertGreaterEqual(intake_hits, 70)
        self.assertGreaterEqual(moved_hits, 4)
        self.assertGreaterEqual(blob_hits, 20)
        self.assertEqual(intake_hits + moved_hits + blob_hits + preexisting, len(recorded))

    def test_resolve_sources_keeps_the_recorded_digest(self) -> None:
        recoverable = []
        for row in _recorded_rows():
            intake = ROOT / custody.intake_alias(row["path"])
            live = custody.PYTHON_MOVED.get(row["path"])
            current = ROOT / live if live else None
            if custody.valid(intake, row) or (current is not None and custody.valid(current, row)) or _snapshot(row):
                recoverable.append(row)
        self.assertGreaterEqual(len(recoverable), 100)
        recorded = json.loads(json.dumps(recoverable))
        custody.resolve_sources(recorded, custody.ROOT)
        for row in recorded:
            raw = Path(row["location"]).read_bytes()
            self.assertEqual(len(raw), row["size_bytes"], row["path"])
            self.assertEqual(custody.digest(raw), row["sha256"], row["path"])
        fugu = next(row for row in recorded if row["path"].endswith("/fugu.md"))
        self.assertEqual(
            Path(fugu["location"]).resolve(),
            (ROOT / custody.intake_alias(fugu["path"])).resolve(),
        )

    def test_replay_commit_refuses_a_different_blob(self) -> None:
        row = next(row for row in _recorded_rows() if row["path"].endswith("/editor_collation.md"))
        snap = dict(_snapshot(row), blob="0" * 40)
        self.assertEqual(custody.intake_snapshot(ROOT, snap), snap)
        self.assertNotEqual(custody.blob_at(ROOT, snap["revision"], snap["path"]), snap["blob"])

    def test_an_edited_copy_is_not_the_recorded_source(self) -> None:
        row = next(item for item in _recorded_rows() if item["path"].endswith("/fugu.md"))
        intake = ROOT / custody.intake_alias(row["path"])
        self.assertTrue(custody.valid(intake, row))
        edited = bytearray(intake.read_bytes())
        edited[0] ^= 0x01
        with tempfile.TemporaryDirectory() as tmp:
            copy = Path(tmp) / "fugu.md"
            copy.write_bytes(edited)
            self.assertFalse(custody.valid(copy, row))
            found = next((path for path in (copy, intake) if custody.valid(path, row)), None)
            self.assertEqual(found, intake)

    def test_packet_and_attributes_use_the_intake_tree(self) -> None:
        packet = ROOT / COMP / "docs/pfp_classical_computation"
        self.assertEqual(check_packet.ROOT, packet)
        self.assertEqual(PKG_ROOT, packet)
        self.assertTrue((packet / "packet.yaml").is_file())
        self.assertFalse((ROOT / "experiments/z_jhc/pfp_classical_computation/packet.yaml").is_file())
        rules = (ROOT / ".gitattributes").read_text(encoding="utf-8")
        for name in ESSAYS:
            self.assertIn(f"/{COMP}/papers/{name} -text\n", rules)
            self.assertNotIn(f"/experiments/z_jhc/{name} -text", rules)


if __name__ == "__main__":
    unittest.main()
