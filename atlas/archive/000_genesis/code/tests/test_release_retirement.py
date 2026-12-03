"""The retained release commands must refuse retired source packages before writing."""

from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

EDITION = Path(__file__).resolve().parents[2]
SOURCE = EDITION / "001_pregenesis_mssn"
U1 = EDITION / "003_u1_genesis"
COMMANDS = ("scripts/regen_sha256sums.py", "tools/rebuild_release.py")
MESSAGE = "This package was consolidated. Its README links to the historical release tree."


def copy_files(source, package, names):
    for name in names:
        destination = package / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source / name, destination)


class ReleaseRetirement(unittest.TestCase):
    def check_refusal(self, package, *, marked, source=SOURCE, preserved=()):
        files = (*COMMANDS, "code/deposit_paths.py", *preserved)
        if marked:
            files = (*files, "RELEASE_RETIRED")
        copy_files(source, package, files)

        expected = {relative: (package / relative).read_bytes() for relative in files}
        for script in COMMANDS:
            for flags in ([], ["--check"]):
                with self.subTest(script=script, flags=flags):
                    run = subprocess.run(
                        [sys.executable, script, *flags],
                        cwd=package,
                        capture_output=True,
                        text=True,
                    )
                    self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
                    self.assertEqual(run.stdout.strip(), MESSAGE)
                    actual = {
                        path.relative_to(package).as_posix(): path.read_bytes()
                        for path in package.rglob("*")
                        if path.is_file()
                    }
                    self.assertEqual(actual, expected)

    def test_relocated_package_refuses_release_commands(self):
        with TemporaryDirectory() as scratch:
            edition = Path(scratch) / "000_genesis"
            edition.mkdir()
            (edition / "paper").mkdir()
            (edition / "paper" / "paper.md").touch()
            self.check_refusal(edition / "001_pregenesis_mssn", marked=True)
            self.check_refusal(edition / "003_u1_genesis", marked=False, source=U1)

    def test_sparse_u1_archive_refuses_without_the_sibling_monograph(self):
        with TemporaryDirectory() as scratch:
            package = Path(scratch) / "atlas/archive/000_genesis/003_u1_genesis"
            self.check_refusal(package, marked=False, source=U1, preserved=("MANIFEST.sha256", "SHA256SUMS"))

    def test_standalone_u1_deposit_with_the_same_name_can_rebuild(self):
        with TemporaryDirectory() as scratch:
            package = Path(scratch) / "000_genesis/003_u1_genesis"
            copy_files(U1, package, (*COMMANDS, "code/deposit_paths.py"))
            (package / "paper.md").write_text("Standalone test paper.\n", encoding="utf-8")
            (package / "zenodo_metadata.json").write_text('{"publication_date":"2026-10-09"}\n', encoding="utf-8")
            for command in ([COMMANDS[0]], [COMMANDS[1]], [COMMANDS[1], "--check"]):
                run = subprocess.run([sys.executable, "-B", *command], cwd=package, capture_output=True, text=True)
                self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
            self.assertTrue((package / "003_u1_genesis_2026-10-09.zip").is_file())

    def test_former_sibling_layout_still_refused(self):
        with TemporaryDirectory() as scratch:
            archive = Path(scratch)
            edition = archive / "000_genesis"
            edition.mkdir()
            (edition / "paper").mkdir()
            (edition / "paper" / "paper.md").touch()
            self.check_refusal(archive / "010_pregenesis_to_minimal_symbol_systems", marked=False)
