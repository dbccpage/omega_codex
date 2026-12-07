from copy import deepcopy
from pathlib import Path
import hashlib
import importlib.util
import json
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[4]


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, ROOT / path)
    loaded = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loaded)
    return loaded


build = module("aps_build", "dag/derivations/anomalon_pedagogy/aps/site/build.py")
examples = module("aps_examples", "dag/derivations/anomalon_pedagogy/aps/check_examples.py")


class APSTests(unittest.TestCase):
    def setUp(self):
        self.content = json.loads((ROOT / "dag/derivations/anomalon_pedagogy/aps/site/content.json").read_text(encoding="utf-8"))

    def test_recovered_example_and_finite_draft_checks(self):
        self.assertEqual(build.validate(self.content), [])
        result = examples.run_checks()
        self.assertEqual(len(result["checks"]), 9)
        self.assertEqual(result["draft_post_lengths"], [292, 327, 387, 389, 466])

    def test_missing_and_malformed_json_shapes_fail_without_exceptions(self):
        for bad in (None, [], {}, {"schema_version": True}):
            self.assertTrue(build.validate(bad))
        mutations = (
            ("source_documents", [None]),
            ("claims", [1]),
            ("beats", [{"id": []}]),
            ("threads", "not-a-list"),
        )
        for field, value in mutations:
            bad = deepcopy(self.content)
            bad[field] = value
            self.assertTrue(build.validate(bad), field)
        for value in (None, [None], [{"id": []}], [{"id": "same"}] * 2):
            bad = deepcopy(self.content)
            bad["beats"][0]["options"] = value
            self.assertTrue(build.validate(bad))

    def test_duplicate_ids_bad_references_and_sequence_are_rejected(self):
        for key in ("beats", "threads", "claims", "source_documents"):
            bad = deepcopy(self.content)
            bad[key].append(deepcopy(bad[key][0]))
            self.assertTrue(build.validate(bad), key)
        for key, value in (
            ("claim_ids", ["missing"]),
            ("claim_ids", "C1"),
            ("prerequisites", ["transfer"]),
            ("next", "missing"),
        ):
            bad = deepcopy(self.content)
            bad["beats"][0][key] = value
            self.assertTrue(build.validate(bad), key)
        bad = deepcopy(self.content)
        bad["threads"][0]["body"] = "2/2 wrong numbering"
        self.assertTrue(build.validate(bad))

    def test_unsupported_interactions_boolean_bounds_and_unknown_status(self):
        for key, value in (("total", True), ("initial", -1), ("total", 101)):
            bad = deepcopy(self.content)
            bad["beats"][1][key] = value
            self.assertTrue(build.validate(bad))
        bad = deepcopy(self.content)
        bad["beats"][0]["type"] = "supplied-code"
        self.assertTrue(build.validate(bad))
        bad = deepcopy(self.content)
        bad["claims"][0]["status"] = "automatically-proved"
        self.assertTrue(build.validate(bad))

    def test_unicode_lengths_and_unpaired_surrogate_are_rejected(self):
        for body in ("1/2 " + "a" * 500, "1/2 " + "😀" * 249, "1/2 \ud800"):
            bad = deepcopy(self.content)
            bad["threads"][0]["body"] = body
            self.assertTrue(build.validate(bad))

    def test_source_url_and_approval_boundaries(self):
        for url in (
            "javascript:alert(1)",
            " data:text/html,bad",
            "http://example.org",
            "https://user:secret@example.org",
            "https://example.org/\nfoo",
        ):
            bad = deepcopy(self.content)
            bad["source_documents"][0]["location"] = url
            self.assertTrue(build.validate(bad), url)
        self.assertTrue(build.validate(self.content, publication=True))
        bad = deepcopy(self.content)
        bad["status"] = "approved"
        self.assertTrue(build.validate(bad))
        bad["source_documents"][0].update(
            approved=True, sha256="a" * 64, location="https://example.org/source"
        )
        bad["claims"][0]["approved"] = True
        self.assertEqual(build.validate(bad, publication=True), [])
        bad["claims"][0]["approved"] = 1
        self.assertTrue(build.validate(bad, publication=True))

    def test_packaging_generates_reproducible_safe_assets_and_companions(self):
        content = deepcopy(self.content)
        content["title"] = "</script><script>alert(1)</script>"
        with tempfile.TemporaryDirectory(prefix="aps-package-") as tmp:
            dest = Path(tmp) / "preview"
            receipt = build.package(content, dest)
            payload = (dest / "content.js").read_text(encoding="utf-8")
            self.assertNotIn("</script>", payload)
            self.assertIn("\\u003c", payload)
            self.assertIn("APS_PUBLICATION = false", payload)
            self.assertIn('content="noindex"', (dest / "index.html").read_text(encoding="utf-8"))
            for name in ("explanation.md", "mathematics.md"):
                text = (dest / name).read_text(encoding="utf-8")
                self.assertIn(content["boundary"], text)
                for beat in content["beats"]:
                    self.assertIn(beat["reveal"], text)
                    self.assertIn(beat["boundary"], text)
            for name, item in receipt["assets"].items():
                self.assertEqual(
                    hashlib.sha256((dest / name).read_bytes()).hexdigest(),
                    item["sha256"],
                )
            self.assertEqual(receipt, build.package(content, dest))

    def test_invalid_package_writes_nothing_and_local_build_does_not_promote(self):
        with tempfile.TemporaryDirectory(prefix="aps-rejection-") as tmp:
            dest = Path(tmp) / "preview"
            with self.assertRaises(ValueError):
                build.package(self.content, dest, publication=True)
            self.assertFalse(dest.exists())
            approved = deepcopy(self.content)
            approved["status"] = "approved"
            approved["source_documents"][0].update(
                approved=True, sha256="a" * 64, location="https://example.org/source"
            )
            approved["claims"][0]["approved"] = True
            build.package(approved, dest)
            self.assertIn('content="noindex"', (dest / "index.html").read_text(encoding="utf-8"))
            build.package(approved, dest, publication=True)
            self.assertIn('content="index,follow"', (dest / "index.html").read_text(encoding="utf-8"))

    def test_check_cli_does_not_rewrite_recovered_assets(self):
        paths = list((ROOT / "dag/derivations/anomalon_pedagogy/aps/site/dist").iterdir())
        before = {p.name: p.read_bytes() for p in paths if p.is_file()}
        run = subprocess.run(
            [sys.executable, "-B", "dag/derivations/anomalon_pedagogy/aps/site/build.py", "--check"],
            cwd=ROOT,
            capture_output=True,
        )
        self.assertEqual(run.returncode, 0, run.stderr)
        self.assertEqual(before, {p.name: p.read_bytes() for p in paths if p.is_file()})

    def test_checked_in_preview_and_receipt_match_current_authoring_content(self):
        with tempfile.TemporaryDirectory(prefix="aps-preview-drift-") as tmp:
            generated = Path(tmp)
            receipt = build.package(self.content, generated)
            for name in receipt["assets"]:
                self.assertEqual(
                    (generated / name).read_bytes(),
                    (ROOT / "dag/derivations/anomalon_pedagogy/aps/site/dist" / name).read_bytes(),
                    name,
                )
            self.assertEqual(
                receipt, json.loads((ROOT / "dag/derivations/anomalon_pedagogy/aps/site/build_receipt.json").read_text(encoding="utf-8"))
            )
