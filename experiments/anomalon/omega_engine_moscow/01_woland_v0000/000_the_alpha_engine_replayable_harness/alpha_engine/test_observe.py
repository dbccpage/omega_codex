from __future__ import annotations

import unittest

from alpha_engine.kernel import GENESIS_F, GENESIS_L, replay
from alpha_engine.observe import collapsed_pairs, separable


class TestObserve(unittest.TestCase):
    def test_genesis_l_collapsed(self) -> None:
        r = replay(GENESIS_L)
        self.assertEqual(collapsed_pairs(r), ((0, 1),))
        self.assertFalse(separable(r, 0, 1))

    def test_genesis_f_collapsed_all_three_pairs(self) -> None:
        r = replay(GENESIS_F)
        self.assertEqual(collapsed_pairs(r), ((0, 1), (0, 2), (1, 2)))
        self.assertFalse(separable(r, 1, 2))


if __name__ == "__main__":
    unittest.main()
