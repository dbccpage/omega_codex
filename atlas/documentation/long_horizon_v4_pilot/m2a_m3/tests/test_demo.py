#!/usr/bin/env python3
"""Stdlib unittest suite for the repaired M2a+M3 demo.

Run from the m2a_m3 directory:
    python3 -m unittest discover -s tests -v

Every test runs the demo from a clean copy (demo.py + fixture/ only) in a
temporary directory, mirroring a clean checkout with no fetched data.
"""
import hashlib
import importlib.util
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

M2A_M3 = Path(__file__).resolve().parent.parent
PAPER_REL = "atlas/ANA-000-ONE-ALEPH/paper.md"


def run_demo(cwd, *args):
    return subprocess.run([sys.executable, "demo.py", *args], cwd=cwd,
                          capture_output=True, text=True)


class CleanCopyTestCase(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="m2m3-test-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.clean = self.tmp / "clean"
        self.clean.mkdir()
        shutil.copy2(M2A_M3 / "demo.py", self.clean / "demo.py")
        shutil.copytree(M2A_M3 / "fixture", self.clean / "fixture")


class TestCleanCheckout(CleanCopyTestCase):
    def test_dry_run_writes_nothing_and_apply_succeeds_by_default(self):
        dry = run_demo(self.clean)
        self.assertEqual(dry.returncode, 0, dry.stderr)
        report = json.loads(dry.stdout)
        self.assertEqual(report["mode"], "dry-run")
        self.assertEqual(report["input_mode"], "synthetic-fixture")
        self.assertTrue(report["synthetic"])
        self.assertEqual(report["verified_files"], 9)
        self.assertFalse((self.clean / "out_root").exists(),
                         "dry-run must write nothing")

        applied = run_demo(self.clean, "--apply")
        self.assertEqual(applied.returncode, 0, applied.stderr)
        out = self.clean / "out_root" / "out"
        for name in ("segmentation_manifest.json", "spans.jsonl",
                     "assertions.jsonl", "reconcile.json", "six_cases.json",
                     "gates.json", "link_audit.json", "synthetic_fixtures.json",
                     "reference_repairs.preview.patch", "canonical_hashes.json",
                     "checkpoint.json"):
            self.assertTrue((out / name).is_file(), name)
        reconcile = json.loads((out / "reconcile.json").read_text())
        self.assertTrue(reconcile["synthetic"])
        # Fixture counts are fixture counts: labelled synthetic, all
        # unreviewed, and not the 526 real-pin units.
        self.assertNotEqual(reconcile["counts"]["assertion_units"], 526)
        self.assertEqual(reconcile["counts"]["units_unreviewed"],
                         reconcile["counts"]["assertion_units"])
        units = [json.loads(l) for l in
                 (out / "assertions.jsonl").read_text().splitlines()]
        self.assertTrue(all(u["synthetic"] and u["disposition"] == "unreviewed"
                            for u in units))
        cases = json.loads((out / "six_cases.json").read_text())
        self.assertTrue(all(c["synthetic"] for c in cases["cases"]))
        self.assertNotIn("NOT_FOUND",
                         [c["trace"]["unit"] for c in cases["cases"]])


class TestInterruptResume(CleanCopyTestCase):
    def test_interrupt_resume_canonical_hash_equality(self):
        interrupted = run_demo(self.clean, "--apply", "--out", "out_root/out_a",
                               "--interrupt-after", "2")
        self.assertEqual(interrupted.returncode, 3, interrupted.stderr)
        resumed = run_demo(self.clean, "--apply", "--out", "out_root/out_a")
        self.assertEqual(resumed.returncode, 0, resumed.stderr)
        self.assertIn("resume: skip segment", resumed.stdout)
        fresh = run_demo(self.clean, "--apply", "--out", "out_root/out_b")
        self.assertEqual(fresh.returncode, 0, fresh.stderr)
        hashes_a = json.loads((self.clean / "out_root/out_a/canonical_hashes.json").read_text())
        hashes_b = json.loads((self.clean / "out_root/out_b/canonical_hashes.json").read_text())
        self.assertEqual(hashes_a, hashes_b)
        self.assertEqual(len(hashes_a), 9)


class TestStaleByteInvalidation(CleanCopyTestCase):
    def test_tampered_byte_refuses_resume_then_updated_manifest_recomputes(self):
        interrupted = run_demo(self.clean, "--apply", "--out", "out_root/out_a",
                               "--interrupt-after", "2")
        self.assertEqual(interrupted.returncode, 3, interrupted.stderr)
        checkpoint_before = (self.clean / "out_root/out_a/checkpoint.json").read_bytes()

        paper = self.clean / "fixture" / "raw" / PAPER_REL
        original = paper.read_bytes()
        paper.write_bytes(original.replace(b"minimum numbers", b"minimum numberz"))
        stale = run_demo(self.clean, "--apply", "--out", "out_root/out_a")
        self.assertEqual(stale.returncode, 2)
        self.assertIn("sha256 mismatch", stale.stderr)
        self.assertIn("refusing cache reuse", stale.stderr)
        self.assertEqual((self.clean / "out_root/out_a/checkpoint.json").read_bytes(),
                         checkpoint_before,
                         "rejected run must not touch the checkpoint")

        # A legitimate input change updates the manifest with the bytes;
        # the cache key must then change and stages must recompute.
        manifest_path = self.clean / "fixture" / "manifest.json"
        manifest = json.loads(manifest_path.read_text())
        for entry in manifest["files"]:
            if entry["path"] == PAPER_REL:
                entry["bytes"] = len(paper.read_bytes())
                entry["sha256"] = hashlib.sha256(paper.read_bytes()).hexdigest()
        manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
        recomputed = run_demo(self.clean, "--apply", "--out", "out_root/out_a")
        self.assertEqual(recomputed.returncode, 0, recomputed.stderr)
        self.assertIn("cache invalidated", recomputed.stdout)
        self.assertNotIn("resume: skip", recomputed.stdout)
        self.assertIn("numberz",
                      (self.clean / "out_root/out_a/assertions.jsonl").read_text())


class TestContainment(CleanCopyTestCase):
    def test_out_outside_staging_root_rejected_and_not_created(self):
        escape = self.tmp / "escape"
        rejected = run_demo(self.clean, "--apply", "--out", str(escape))
        self.assertEqual(rejected.returncode, 2)
        self.assertIn("outside staging root", rejected.stderr)
        self.assertFalse(escape.exists())
        # Dry-run validates containment too.
        rejected_dry = run_demo(self.clean, "--out", str(escape))
        self.assertEqual(rejected_dry.returncode, 2)
        self.assertFalse(escape.exists())

    def test_allow_external_out_and_explicit_staging_root(self):
        external = self.tmp / "external"
        allowed = run_demo(self.clean, "--apply", "--out", str(external),
                           "--allow-external-out")
        self.assertEqual(allowed.returncode, 0, allowed.stderr)
        self.assertTrue((external / "canonical_hashes.json").is_file())

        root = self.tmp / "my_root"
        rooted = run_demo(self.clean, "--apply", "--staging-root", str(root),
                          "--out", str(root / "out_x"))
        self.assertEqual(rooted.returncode, 0, rooted.stderr)
        self.assertTrue((root / "out_x" / "canonical_hashes.json").is_file())

    def test_out_inside_input_data_dir_always_refused(self):
        refused = run_demo(self.clean, "--apply",
                           "--out", str(self.clean / "fixture" / "out"),
                           "--allow-external-out")
        self.assertEqual(refused.returncode, 2)
        self.assertIn("inside the input data directory", refused.stderr)


class TestCacheKeyBindsParserAndParams(CleanCopyTestCase):
    def test_param_change_invalidates_cache(self):
        first = run_demo(self.clean, "--apply", "--out", "out_root/out_a")
        self.assertEqual(first.returncode, 0, first.stderr)
        key_before = json.loads(
            (self.clean / "out_root/out_a/checkpoint.json").read_text())["cache_key"]
        changed = run_demo(self.clean, "--apply", "--out", "out_root/out_a",
                           "--policy", "different-policy")
        self.assertEqual(changed.returncode, 0, changed.stderr)
        self.assertIn("cache invalidated", changed.stdout)
        self.assertNotIn("resume: skip", changed.stdout)
        key_after = json.loads(
            (self.clean / "out_root/out_a/checkpoint.json").read_text())["cache_key"]
        self.assertNotEqual(key_before, key_after)

    def test_compute_cache_key_binds_parser_params_and_hashes(self):
        spec = importlib.util.spec_from_file_location("demo", M2A_M3 / "demo.py")
        demo = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(demo)
        base = demo.compute_cache_key("m" * 64, {"a.md": "1" * 64},
                                      demo.PARSER,
                                      {"revision": "synthetic-fixture",
                                       "paper": PAPER_REL,
                                       "release": "r", "policy": "p",
                                       "mode": "synthetic-fixture"})
        variants = [
            demo.compute_cache_key("m" * 64, {"a.md": "1" * 64},
                                   demo.PARSER + "-next",
                                   {"revision": "synthetic-fixture",
                                    "paper": PAPER_REL, "release": "r",
                                    "policy": "p", "mode": "synthetic-fixture"}),
            demo.compute_cache_key("m" * 64, {"a.md": "2" * 64}, demo.PARSER,
                                   {"revision": "synthetic-fixture",
                                    "paper": PAPER_REL, "release": "r",
                                    "policy": "p", "mode": "synthetic-fixture"}),
            demo.compute_cache_key("n" * 64, {"a.md": "1" * 64}, demo.PARSER,
                                   {"revision": "synthetic-fixture",
                                    "paper": PAPER_REL, "release": "r",
                                    "policy": "p", "mode": "synthetic-fixture"}),
        ]
        for field in ("revision", "paper", "release", "policy", "mode"):
            params = {"revision": "synthetic-fixture", "paper": PAPER_REL,
                      "release": "r", "policy": "p", "mode": "synthetic-fixture"}
            params[field] = "changed"
            variants.append(demo.compute_cache_key(
                "m" * 64, {"a.md": "1" * 64}, demo.PARSER, params))
        self.assertTrue(all(v != base for v in variants))
        self.assertEqual(len(set(variants)), len(variants))


class TestManifestValidation(CleanCopyTestCase):
    def test_manifest_path_escape_and_missing_file_rejected(self):
        manifest_path = self.clean / "fixture" / "manifest.json"
        manifest = json.loads(manifest_path.read_text())
        manifest["files"].append({"path": "../escape.md", "bytes": 0,
                                  "sha256": hashlib.sha256(b"").hexdigest()})
        manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n")
        rejected = run_demo(self.clean)
        self.assertEqual(rejected.returncode, 2)
        self.assertIn("escapes raw/", rejected.stderr)

    def test_fixture_rejects_real_pin_revision_claim(self):
        rejected = run_demo(self.clean, "--revision",
                            "35f96c06c7cbf825f10268437195fbb3448cf0f4")
        self.assertEqual(rejected.returncode, 2)
        self.assertIn("synthetic and unpinned", rejected.stderr)


if __name__ == "__main__":
    unittest.main()
