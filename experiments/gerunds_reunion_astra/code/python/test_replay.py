"""Exact, standard-library controls for the camera, calibration and decision rules."""

import unittest
from fractions import Fraction as F

from replay import (
    AffineClock, branch_from_bounds, branch_map_payoffs, branch_values,
    camera_record, camera_spacing, cutoff_bounds, post_cue_guarantee,
    pre_cue_guarantee, source_flight_bounds,
)


class DecisionControls(unittest.TestCase):
    def test_one_pulse_collision_and_two_pulse_affine_repair(self):
        rate = F(805, 807)
        clocks = (AffineClock(F(1), F(0)), AffineClock(rate, 102 * (rate - 1)))
        arrival = source_flight_bounds()
        branches = []
        second_epochs = []
        for clock, cutoff in zip(clocks, (F(601, 2), F(603, 2))):
            self.assertEqual(clock.display(-102), -102)
            self.assertEqual(clock.event(-102), -102)
            self.assertEqual(clock.event(F(601, 2)), cutoff)
            branches.append(branch_from_bounds(arrival, (cutoff, cutoff)))
            # Subtract the same calibrated flight delay from both receipt times.
            # The second pulse is also pretrial and arrives before the fresh cue at L.
            second = clock.event(-101)
            second_epochs.append(second)
            self.assertLess(second + 201, F(201, 2))
            self.assertEqual(AffineClock.from_pulses((-102, -102), (second, -101)), clock)
        self.assertEqual(branches, ["measure", "communicate"])
        self.assertEqual(second_epochs[1] - second_epochs[0], F(2, 805))
        with self.assertRaises(ValueError):
            AffineClock.from_pulses((-102, -102), (-102, -102))

    def test_bounded_rate_or_timestamp_preserves_ambiguity(self):
        cutoff = F(601, 2)
        bounds = cutoff_bounds((-102, -102), -102, cutoff, (F(805, 807), 1))
        self.assertEqual(bounds, (cutoff, cutoff + 1))
        arrival = source_flight_bounds()
        self.assertEqual(branch_from_bounds(arrival, bounds), "unresolved")
        uncertain_stamp = cutoff_bounds((-103, -101), -102, cutoff, (1, 1))
        self.assertEqual(branch_from_bounds(arrival, uncertain_stamp), "unresolved")
        tight = cutoff_bounds((-102, -102), -102, cutoff, (1, 1))
        self.assertEqual(branch_from_bounds(arrival, tight), "measure")
        self.assertEqual(branch_from_bounds((1, 2), (2, 3)), "communicate")
        self.assertEqual(branch_from_bounds((2, 3), (1, 2)), "unresolved")

    def test_integrated_films_collide_and_half_exposure_separates(self):
        for ratio in (20, 175320):
            origin, frame = F(7), 13
            width = camera_spacing(ratio)
            opening = origin + ratio * F(frame, 30)
            early = [(opening, opening + width / 2)]
            late = [(opening + width / 2, opening + width)]
            def film(history, readout):
                return camera_record(history, ratio, source_origin=origin, readout=readout)
            self.assertEqual(film(early, "full"), (216_000, ((frame, F(2)),)))
            self.assertEqual(film(early, "full"), film(late, "full"))
            self.assertTrue(early[0][0] <= opening + width / 4 < early[0][1])
            self.assertFalse(late[0][0] <= opening + width / 4 < late[0][1])
            self.assertEqual(film(early, "first_half"), (216_000, ((frame, F(2)),)))
            self.assertEqual(film(late, "first_half"), (216_000, ()))

    def test_instantaneous_samples_miss_a_gesture_between_openings(self):
        width = camera_spacing(175320)
        gesture = [(width / 4, 3 * width / 4)]
        self.assertEqual(camera_record(gesture, 175320, readout="instant"),
                         camera_record([], 175320, readout="instant"))
        self.assertNotEqual(camera_record(gesture, 175320), camera_record([], 175320))
        # A pulse at a shutter opening supplies an independent positive control.
        self.assertEqual(camera_record([(width, width * 2)], 175320, readout="instant")[1],
                         ((1, 1),))

    def test_all_four_cue_to_branch_maps(self):
        biases, common_value = pre_cue_guarantee()
        self.assertEqual(common_value, F(23, 32))
        self.assertEqual(branch_values(0, biases[0]), (F(15, 16), F(43, 80)))
        self.assertEqual(branch_values(1, biases[1]), (F(1, 2), F(9, 10)))
        self.assertEqual(branch_map_payoffs(biases), {
            ("early", "early"): F(23, 32), ("early", "late"): F(147, 160),
            ("late", "early"): F(83, 160), ("late", "late"): F(23, 32),
        })
        robust = tuple(post_cue_guarantee(x)[0] for x in (0, 1))
        self.assertEqual(list(branch_map_payoffs(robust).values()), [F(203, 288)] * 4)


if __name__ == "__main__":
    unittest.main()
