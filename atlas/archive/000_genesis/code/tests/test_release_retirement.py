"""The retained release commands must refuse retired source packages before writing."""

from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

EDITION = Path(__file__).resolve().parents[2]
SOURCE = EDITION / "001_pregenesis_mssn"
COMMANDS = ("scripts/regen_sha256sums.py", "tools/rebuild_release.py")
MESSAGE = "This package was consolidated. Its README links to the historical release tree."


class ReleaseRetirement(unittest.TestCase):
    def check_refusal(self, package, *, marked, source=SOURCE):
        files = (*COMMANDS, "code/deposit_paths.py")
        if marked:
            files = (*files, "RELEASE_RETIRED")
        for relative in files:
            destination = package / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source / relative, destination)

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
            self.check_refusal(edition / "003_u1_genesis", marked=False, source=EDITION / "003_u1_genesis")

    def test_former_sibling_layout_still_refused(self):
        with TemporaryDirectory() as scratch:
            archive = Path(scratch)
            edition = archive / "000_genesis"
            edition.mkdir()
            (edition / "paper").mkdir()
            (edition / "paper" / "paper.md").touch()
            self.check_refusal(archive / "010_pregenesis_to_minimal_symbol_systems", marked=False)
