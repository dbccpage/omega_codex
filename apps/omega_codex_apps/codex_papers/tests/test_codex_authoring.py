"""Exercise the Codex CLI and the native paper-rules boundary."""

import contextlib
import io
import json
import os
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
import zipfile
from pathlib import Path
from unittest.mock import patch

from omega_engine_applications.omega_codex_apps.codex_papers.controllers.codex_cli import main
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.rules.symbol_game_host import HOST_VARIABLE, OUTCOME_SCHEMA

REFERENCE = (
    Path(__file__).resolve().parents[1]
    / "infrastructure/workbench/reference_sources/discrete_deformation_calculus_package"
)


class PaperAuthoringTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix="codex-paper-")
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)

    def cli(self, *args):
        out, err = io.StringIO(), io.StringIO()
        with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            status = main([str(arg) for arg in args])
        return status, out.getvalue() + err.getvalue()

    def test_scaffold_and_refuse_nonempty_destination(self):
        destination = self.root / "paper with spaces"
        title = 'A "Quoted" Paper'
        status, output = self.cli(
            "edition", "scaffold", "--dest", destination, "--slug", "paper_one",
            "--title", title, "--date", "2026-11-20",
        )
        self.assertEqual(status, 0, output)
        manuscript = (destination / "paper_one_monograph.md").read_text(encoding="utf-8")
        self.assertIn(title, manuscript)
        self.assertNotIn(r"\\[", manuscript.splitlines())
        self.assertNotIn(r"\\]", manuscript.splitlines())
        metadata = json.loads((destination / "zenodo_metadata.json").read_text(encoding="utf-8"))
        self.assertEqual(metadata["title"], title)
        tomllib.loads((destination / "pyproject.toml").read_text(encoding="utf-8"))
        json.loads((destination / "jupyter_notebooks/000_paper_one_walkthrough.ipynb").read_text(encoding="utf-8"))
        status, output = self.cli(
            "edition", "scaffold", "--dest", destination, "--slug", "another", "--title", "Another",
        )
        self.assertEqual(status, 1, output)
        self.assertFalse((destination / "another_monograph.md").exists())

    def test_backdated_release_is_reproducible(self):
        package = self.root / "backdated"
        status, output = self.cli(
            "edition", "scaffold", "--dest", package, "--slug", "backdated",
            "--title", "Backdated", "--date", "2020-02-29",
        )
        self.assertEqual(status, 0, output)
        command = [sys.executable, str(package / "tools/rebuild_release.py"), str(package)]
        subprocess.run(command, check=True, capture_output=True)
        path = package / "backdated_2020-02-29.zip"
        first = path.read_bytes()
        with zipfile.ZipFile(path) as archive:
            self.assertTrue(all(member.date_time[:3] == (2020, 2, 29) for member in archive.infolist()))
        subprocess.run(command, check=True, capture_output=True)
        self.assertEqual(path.read_bytes(), first)
        subprocess.run([*command, "--check"], check=True, capture_output=True)

    def test_path_like_slug_is_refused_before_writing(self):
        destination = self.root / "new"
        status, output = self.cli(
            "edition", "scaffold", "--dest", destination, "--slug", "../escape", "--title", "A",
        )
        self.assertEqual(status, 1, output)
        self.assertFalse(destination.exists())

    def test_align_adds_missing_files_and_keeps_authored_bytes(self):
        (self.root / "paper.md").write_text('# My "Paper"\n', encoding="utf-8")
        verifier = self.root / "verify_deposit.py"
        verifier.write_bytes(b"# The author's verifier")
        status, output = self.cli("edition", "align", "--paper-path", self.root)
        self.assertEqual(status, 0, output)
        self.assertIn("Added scripts/build_deposit_zip.py", output)
        self.assertEqual(verifier.read_bytes(), b"# The author's verifier")
        metadata = json.loads((self.root / "zenodo_metadata.json").read_text(encoding="utf-8"))
        self.assertEqual(metadata["title"], 'My "Paper"')
        status, output = self.cli("edition", "align", "--paper-path", self.root)
        self.assertEqual(status, 0, output)
        self.assertIn("Added 0 files", output)

    def test_missing_native_engine_blocks_preflight(self):
        with patch.dict(os.environ, {HOST_VARIABLE: str(self.root / "missing-host.exe")}):
            status, output = self.cli("preflight", "--paper-path", self.root)
        self.assertEqual(status, 1, output)
        self.assertIn("**BLOCKED**", output)
        self.assertIn("PAPER_RULES_HOST_UNAVAILABLE", output)

    def test_incompatible_native_outcome_blocks_preflight(self):
        response = {
            "schema_version": OUTCOME_SCHEMA,
            "action": "paper_rules_evaluate",
            "success": True,
            "result": {"results": []},
            "error": None,
            "authority_effect": "None",
        }
        with (
            patch.dict(os.environ, {HOST_VARIABLE: sys.executable}),
            patch("omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.rules.symbol_game_host.subprocess.run") as run,
        ):
            run.return_value = subprocess.CompletedProcess([], 0, json.dumps(response).encode())
            status, output = self.cli("preflight", "--paper-path", self.root)
        self.assertEqual(status, 1, output)
        self.assertIn("**BLOCKED**", output)
        self.assertIn("HOST_RUNTIME_OUTCOME_INVALID", output)

    @unittest.skipUnless(os.environ.get(HOST_VARIABLE), "Prebuilt Anomalon engine is required")
    def test_real_native_preflight_accepts_and_blocks_expected_packages(self):
        package = self.root / "paper with spaces"
        package.mkdir()
        pdf = package / "paper.pdf"
        verifier = package / "verify_deposit.py"
        shutil.copyfile(REFERENCE / "discrete_deformation_calculus.pdf", pdf)
        shutil.copyfile(REFERENCE / "verify_deposit.py", verifier)

        status, output = self.cli("preflight", "--paper-path", package)
        self.assertEqual(status, 0, output)
        self.assertIn("**PASS**", output)

        verifier.unlink()
        status, output = self.cli("preflight", "--paper-path", package)
        self.assertEqual(status, 1, output)
        self.assertIn("UNVERIFIED_RELEASE_SCRIPT", output)

        shutil.copyfile(REFERENCE / "verify_deposit.py", verifier)
        pdf.write_bytes(b"This is not a PDF")
        status, output = self.cli("preflight", "--paper-path", package)
        self.assertEqual(status, 1, output)
        self.assertIn("TEX_PDF_HASH_DESYNCHRONIZATION", output)


if __name__ == "__main__":
    unittest.main()
