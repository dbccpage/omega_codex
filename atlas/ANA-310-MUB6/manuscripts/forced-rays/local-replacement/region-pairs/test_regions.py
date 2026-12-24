"""Boundary and rejection tests for the real-label region computation."""
from fractions import Fraction
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from box_products import midpoint_test, vertex_bounds, vertices
from region_pairs import (
    KIT, ROOT, UNIT, candidates, check_pairings, cos_point, cosine, overlap_table,
    possible, read_tile, region_gaps, rule_out_one_product,
)


class RegionChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.spec = json.loads((KIT/"regions.json").read_bytes())["reflected"]
        rays, graph = read_tile("reflected", cls.spec, ROOT, None)
        cls.table = overlap_table(rays, 64, 0, True)
        cls.cands = candidates(len(rays), graph["ortho_edges"])
        cls.unbiased = possible(cls.table, 6)

    def test_periodic_extrema_include_endpoints(self):
        self.assertEqual(cosine(-1,1)[1], UNIT)
        self.assertEqual(cosine(256,260)[0], -UNIT)
        self.assertEqual(cosine(-256,256), (-UNIT,UNIT))
        self.assertEqual(cosine(127,128)[0], 0)
        self.assertEqual(cos_point(512+64), cos_point(-64))

    def test_known_unit_phasor(self):
        zero = [(0,0)]*6
        alternating = [(0,0),(256,256)]*3
        value = overlap_table([zero,alternating],64,0,True)
        self.assertEqual(value[0,0], (36,36))
        self.assertEqual(value[0,1], (0,0))

    def test_fourier_center_permutations_and_column_radius(self):
        rows = [(3 * (r // 3) + 2 * (r % 3)) % 6 for r in range(6)]
        cols = [(3 * (c // 3) + 4 * (c % 3)) % 6 for c in range(6)]
        self.assertEqual(sorted(rows), list(range(6)))
        self.assertEqual(sorted(cols), list(range(6)))
        for r, j in enumerate(rows):
            for c, k in enumerate(cols):
                self.assertEqual((j*k) % 6, (3*(r//3)*(c//3) + 2*(r%3)*(c%3)) % 6)
        self.assertLess(6 * Fraction(3,5000)**2, Fraction(3,2000)**2)

    def test_safety_only_requires_cross_edges(self):
        table = {(0,1): (6,6), (2,3): (6,6),
                 **{(i,j):(0,0) for i in (0,1) for j in (2,3)}}
        self.assertEqual(region_gaps(table, [([0,1],[2,3])], Fraction(1,64))[0]["labels"], [0,2])

    def test_claimed_gap_cannot_be_raised_arbitrarily(self):
        with self.assertRaisesRegex(ValueError, "fails the stated strict gap"):
            region_gaps(self.table, self.spec["regions"], Fraction(1,30))

    def test_omitting_a_product_is_detected(self):
        with self.assertRaisesRegex(ValueError, "unexpected basis signature"):
            check_pairings(self.cands, [self.spec["regions"][0], [[],[]]])

    def test_triangle_gap_includes_both_signs(self):
        same = [(0,0)]*6
        opposite = [(0,0),(512,512)]*3
        self.assertEqual(vertex_bounds(same), (36,36))
        self.assertEqual(vertex_bounds(opposite), (0,0))
        self.assertEqual(midpoint_test(opposite, Fraction(1,6)), "unresolved")
        self.assertEqual(midpoint_test(same, Fraction(1,40)), "above")
        with self.assertRaisesRegex(ValueError, "positive cosine"):
            vertices(-256,256)

    def test_tangent_vertex_uses_multiaffine_value(self):
        # Five phases zero, one free arc: Q=26+10 cos(t), including at its two endpoints.
        d = [(0,0)]*5 + [(-128,128)]
        lo, hi = vertex_bounds(d)
        self.assertLess(lo, 34)
        self.assertGreater(lo, 33)
        self.assertTrue(36 < hi < 41)
        # The tangent vertex is (√2,0); the squared sum there would exceed 41.
        self.assertTrue(40 < hi < Fraction(40143,1000))

    def test_single_product_obstruction_needs_possible_edges(self):
        left, right = (self.spec[k] for k in ("single_product_left_cliques","single_product_right_cliques"))
        self.assertEqual(rule_out_one_product(self.cands, self.unbiased, left, right), 36)
        with self.assertRaisesRegex(ValueError, "counterexample fails"):
            rule_out_one_product(self.cands, set(), left, right)


if __name__ == "__main__":
    unittest.main()
