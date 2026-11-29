"""Controls for the shared finite S4b comparison."""

import unittest

from s4b_coupled_capstone import Q, edge_table, evaluate, replay


class S4bTest(unittest.TestCase):
    def test_stationary_pair_uses_the_same_metric_boundary(self):
        small, large, crossed = replay()
        self.assertEqual(small["boundary_edges"], 64)
        self.assertEqual(small["boundary_faces"], 48)
        self.assertEqual(small["rational_sectors"], 0)
        self.assertEqual(large["rational_sectors"], 0)
        self.assertGreater(crossed.lo, 0)
        self.assertEqual(len(small["active_hinges"]), 8)

    def test_changed_boundary_edge_refused(self):
        offset = Q(1, 10)
        edges = edge_table(offset)
        edges[0, 1] += Q(1, 10)
        with self.assertRaisesRegex(ValueError, "boundary squared intervals changed"):
            evaluate(offset, edges)

    def test_changed_signature_refused(self):
        with self.assertRaisesRegex(ValueError, "INVALID_LORENTZIAN_1_3_SIGNATURE"):
            evaluate(Q(3))

    def test_wrong_sheet_and_incoherent_detector_fail_phase_controls(self):
        small, large, _ = replay()
        self.assertLess(small["phase_readout"].hi, large["phase_readout"].lo)
        for row in (small, large):
            self.assertLess(row["phase_readout"].hi, 2)
            self.assertGreater(row["opposite_sheet_readout"].lo, 2)
