# SPDX-License-Identifier: Apache-2.0
"""Compare packed operations to scalar field arithmetic near lane boundaries."""
from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from macaulay import ModularBasis


class ModularBasisTests(unittest.TestCase):
    def test_guard_bits_and_adjacent_lanes(self):
        for p in (7, 241, 1201):
            edge = [0, p-1, p, 2*p-1, p*p-p, p*p, p*p+p-1]
            for order in (edge, list(reversed(edge)), edge*7):
                with self.subTest(prime=p, size=len(order)):
                    basis = ModularBasis(p, len(order))
                    self.assertEqual(basis.reduce(basis.pack(order)), basis.pack([v % p for v in order]))

    def test_dependent_rows_and_nonunit_pivots(self):
        for p in (7, 241, 1201):
            rng = random.Random(p)
            columns = 41
            basis = ModularBasis(p, columns)
            # Each row has its own leftmost nonzero column.
            rows = [[0]*i+[p-1]+[rng.randrange(p) for _ in range(columns-i-1)] for i in range(17)]
            for row in reversed(rows):
                self.assertTrue(basis.insert(basis.pack(row)))
            for _ in range(25):
                weights = [rng.randrange(p) for _ in rows]
                dependent = [sum(a*b for a, b in zip(column, weights)) % p for column in zip(*rows)]
                self.assertFalse(basis.insert(basis.pack(dependent)))
            self.assertEqual(len(basis.pivots), len(rows))
