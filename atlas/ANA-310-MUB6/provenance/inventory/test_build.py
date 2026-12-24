import csv
import unittest
from unittest.mock import patch

from atlas.papers.006_quantum_mechanics_and_gravity.006_mub.inventory import build


class LeanInventoryTests(unittest.TestCase):
    def test_lean_map_reproduces_the_committed_inventory(self):
        inventory = build.ROOT / "fm/lean/Math/MUB/source_map.tsv"
        with patch.object(build, "save") as save:
            build.lean_map(build.PIN)
        save.assert_called_once()
        directory, filename, generated = save.call_args.args
        self.assertEqual(directory / filename, inventory)
        self.assertEqual(generated.encode().splitlines(keepends=True),
                         inventory.read_bytes().splitlines(keepends=True))

    def test_moved_sources_keep_their_original_inventory_ids(self):
        with (build.ROOT / "fm/lean/Math/MUB/source_map.tsv").open(encoding="utf-8", newline="") as stream:
            rows = {row["original_path"]: row["current_path"] for row in csv.DictReader(stream, delimiter="\t")}
        expected = {
            "fm/lean/mub/MUB/CenterLocus.lean": "fm/lean/Math/MUB/CenterLocus.lean",
            "fm/lean/mub/MUB/FramePotential.lean": "fm/lean/Math/MUB/FramePotential.lean",
            "fm/lean/mub/tests/CubeFibersOracle.lean": "fm/lean/Math/MUB/Tests_CubeFibersOracle.lean",
            "lean4/Tfqm/Contract/Challenge/Mub6Balanced648Quadratic.lean":
                "fm/lean/Math/MUB/Ref_ChallengeMub6Balanced648Quadratic.lean",
            "lean4/Tfqm/Contract/Solution/Mub6Balanced648Quadratic.lean":
                "fm/lean/Math/MUB/SolutionMub6Balanced648Quadratic.lean",
            "lean4/DerivationSources/Integration/ReadyIntake50/OddCharacteristic/MubPrimePowerOddCharacteristic.lean":
                "fm/lean/Math/MUB/MubPrimePowerOddCharacteristic.lean",
        }
        for original, dest in expected.items():
            with self.subTest(original=original):
                self.assertEqual(rows[original], dest)
        relocated_experiment = [
            (orig, curr)
            for orig, curr in rows.items()
            if orig.startswith(build.LEGACY_PROJECT.as_posix() + "/")
        ]
        self.assertEqual(len(relocated_experiment), 14)
        for orig, curr in relocated_experiment:
            with self.subTest(original=orig):
                self.assertEqual(curr, build.relocate_project_path(orig))
                self.assertTrue((build.ROOT / curr).is_file())


class DecompositionTests(unittest.TestCase):
    def test_dispositions_cover_both_original_editions(self):
        from atlas.papers.006_quantum_mechanics_and_gravity.006_mub.inventory import check_decomposition_bijection as check
        rows, pin = check.load_editions()
        self.assertEqual((len(rows), len(pin)), (429, 607))
        for name in build.PROGRAMS[:3]:
            self.assertFalse((check.PROJECT / name).exists())
            self.assertFalse((check.PROJECT / name).is_symlink())
        for entry in pin:
            original = check.relative(entry["repository_path"], check.PIN_PREFIX)
            self.assertTrue(check.current_path(check.pin_owner(original, rows)["current_path"]).exists())

    def test_equal_size_mutation_is_rejected(self):
        from hashlib import sha256
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from atlas.papers.006_quantum_mechanics_and_gravity.006_mub.inventory import check_decomposition_bijection as check
        with TemporaryDirectory() as temp:
            source = Path(temp) / "receipt"
            source.write_bytes(b"125")
            with self.assertRaisesRegex(ValueError, "SHA-256 differs"):
                check.validate_file(source, sha256(b"124").hexdigest(), 3)
