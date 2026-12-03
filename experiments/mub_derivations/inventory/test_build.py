import csv
import unittest
from unittest.mock import patch

from experiments.mub_derivations.inventory import build


class LeanInventoryTests(unittest.TestCase):
    def test_lean_map_reproduces_the_committed_inventory(self):
        inventory = build.ROOT / "fm/lean/MUB/source_map.tsv"
        with patch.object(build, "save") as save:
            build.lean_map(build.PIN)
        save.assert_called_once()
        directory, filename, generated = save.call_args.args
        self.assertEqual(directory / filename, inventory)
        self.assertEqual(generated.encode().splitlines(keepends=True),
                         inventory.read_bytes().splitlines(keepends=True))

    def test_moved_sources_keep_their_original_inventory_ids(self):
        with (build.ROOT / "fm/lean/MUB/source_map.tsv").open(encoding="utf-8", newline="") as stream:
            rows = {row["original_path"]: row["current_path"] for row in csv.DictReader(stream, delimiter="\t")}
        expected = {
            "fm/lean/mub/MUB/CenterLocus.lean": "CenterLocus.lean",
            "fm/lean/mub/MUB/FramePotential.lean": "FramePotential.lean",
            "fm/lean/mub/tests/CubeFibersOracle.lean": "Tests/CubeFibersOracle.lean",
            "lean4/Tfqm/Contract/Challenge/Mub6Balanced648Quadratic.lean": "ChallengeMub6Balanced648Quadratic.lean",
            "lean4/Tfqm/Contract/Solution/Mub6Balanced648Quadratic.lean": "SolutionMub6Balanced648Quadratic.lean",
            "lean4/DerivationSources/Integration/ReadyIntake50/OddCharacteristic/MubPrimePowerOddCharacteristic.lean":
                "MubPrimePowerOddCharacteristic.lean",
        }
        for original, flat in expected.items():
            with self.subTest(original=original):
                self.assertEqual(rows[original], "fm/lean/MUB/" + flat)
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
