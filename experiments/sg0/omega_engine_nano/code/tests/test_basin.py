import unittest
from omega_engine_nano.code.basins import next_basin, validate_basin_streak
from omega_engine_nano.code.records import Basin

class BasinTests(unittest.TestCase):
    def test_next_basin_rotates(self):
        self.assertEqual(next_basin([Basin.SYMBOL_GAME, Basin.ANTIBODY, Basin.OPERAD]), Basin.CROSS_EXAMINATION)
    def test_fourth_same_basin_is_refused(self):
        with self.assertRaises(ValueError):
            validate_basin_streak([Basin.ANTIBODY] * 3, Basin.ANTIBODY)
    def test_other_basin_resets_streak(self):
        validate_basin_streak([Basin.ANTIBODY] * 3 + [Basin.OPERAD], Basin.ANTIBODY)
