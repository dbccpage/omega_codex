import unittest
from unittest.mock import patch

from experiments.noah_invariant_systems_mub.inventory import build


class LeanInventoryTests(unittest.TestCase):
    def test_lean_map_reproduces_the_committed_inventory(self):
        inventory = build.ROOT / "fm/lean/mub/source_map.tsv"
        with patch.object(build, "save") as save:
            build.lean_map(build.PIN)
        save.assert_called_once()
        directory, filename, generated = save.call_args.args
        self.assertEqual(directory / filename, inventory)
        self.assertEqual(generated.encode().splitlines(keepends=True),
                         inventory.read_bytes().splitlines(keepends=True))
