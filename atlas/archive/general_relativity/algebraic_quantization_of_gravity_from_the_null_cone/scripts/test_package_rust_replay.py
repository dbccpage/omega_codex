"""Exercise the archive inventory with Windows path spelling on any host."""

import hashlib
from pathlib import Path, PureWindowsPath
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from zipfile import ZipFile

import package_rust_replay as package


class ArchivePathsTest(unittest.TestCase):
    def test_discovered_paths_match_the_manifest_on_windows(self):
        relative_to = Path.relative_to

        def windows_relative(path, *args, **kwargs):
            return PureWindowsPath(relative_to(path, *args, **kwargs))

        with TemporaryDirectory() as directory:
            output = Path(directory) / "replay.zip"
            with patch.object(Path, "relative_to", windows_relative), patch.object(
                sys, "argv", ["package_rust_replay", str(output)]
            ):
                package.main()

            with ZipFile(output) as archive:
                manifest = package.PREFIX + "SHA256SUMS"
                entries = [manifest]
                for row in archive.read(manifest).decode().splitlines():
                    digest, name = row.split("  ", 1)
                    self.assertNotIn("\\", name)
                    entry = package.PREFIX + name
                    self.assertEqual(hashlib.sha256(archive.read(entry)).hexdigest(), digest)
                    entries.append(entry)
                self.assertCountEqual(archive.namelist(), set(entries))
                self.assertEqual(len(entries), len(set(entries)))


if __name__ == "__main__":
    unittest.main()
