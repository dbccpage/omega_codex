"""Controls for the shared finite S4b comparison."""

import unittest

from gr_l1.domain.regge.lorentzian_regge import IntrinsicLorentzian4Complex
from s4b_coupled_capstone import Q, cells, edge_table, evaluate, lift_cycle, replay, unwrap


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

    def test_flat_spin_reference_and_alternate_sheet_matter(self):
        flat = unwrap(IntrinsicLorentzian4Complex.from_edge_squares(edge_table(Q(0)), cells()))
        for flip, expected in ((False, -1), (True, 1)):
            (real, imag), _, sectors, _ = lift_cycle(flat, Q(0), flip_first_lift=flip)
            self.assertEqual(sectors, 6)
            for enclosure, value in ((real, expected), (imag, 0)):
                self.assertLessEqual(enclosure.lo, value)
                self.assertGreaterEqual(enclosure.hi, value)
                self.assertLess(enclosure.hi - enclosure.lo, Q(1, 2**55))

        for offset, lo, hi in ((Q(1, 10), 9978, 9979), (Q(1, 5), 2384, 2385)):
            original = evaluate(offset)
            alternate = evaluate(offset, flip_first_lift=True)
            self.assertEqual(original["gravity"], alternate["gravity"])
            self.assertEqual(original["opposite_sheet_readout"], alternate["phase_readout"])
            self.assertLess(original["stress_per_intensity"].hi, alternate["stress_per_intensity"].lo)
            load = alternate["candidate_intensity"]
            self.assertIsNotNone(load)
            self.assertLess(lo, load.lo)
            self.assertLess(load.hi, hi)
