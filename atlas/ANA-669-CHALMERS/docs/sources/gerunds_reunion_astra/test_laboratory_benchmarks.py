"""Exact controls for the proposed laboratory appendix. No participant or device data."""

import unittest
from fractions import Fraction as F
from itertools import combinations, product

PACKETS = tuple(product((0, 1), repeat=3))
SIGNS = (-1, 1)
HALF = F(1, 2)


def parity(packet):
    p, g, c = packet
    return p ^ g ^ c


def sign(bit):
    return 1 - 2 * bit


def score(bias, choose_plus):
    """Enumerate the eight equiprobable settings and independent choice/outcome signs."""
    success = alignment = F(0)
    for packet in PACKETS:
        p, g, c = packet
        ideal = sign(parity(packet))
        prob_k_plus = HALF * (1 + bias(packet) * sign(p ^ g))
        prob_d_plus = choose_plus(packet)
        for d in SIGNS:
            prob_d = prob_d_plus if d == 1 else 1 - prob_d_plus
            alignment += F(1, 8) * prob_d * d * ideal
            for k in SIGNS:
                prob_k = prob_k_plus if k == 1 else 1 - prob_k_plus
                if d == sign(c) * k:
                    success += F(1, 8) * prob_d * prob_k
    return success, alignment


def reset(packet, coordinates):
    return tuple(0 if i in coordinates else b for i, b in enumerate(packet))


class LaboratoryBenchmarks(unittest.TestCase):
    def test_calibrated_decision_law(self):
        visibility, accuracy = F(9, 10), F(9, 10)
        success, alignment = score(
            lambda packet: visibility,
            lambda packet: accuracy if parity(packet) == 0 else 1 - accuracy,
        )
        self.assertEqual(alignment, 2 * accuracy - 1)
        self.assertEqual(alignment, F(4, 5))
        self.assertEqual(success, HALF * (1 + visibility * alignment))
        self.assertEqual(success, F(43, 50))

    def test_dephasing_for_every_full_information_policy(self):
        # In the clock-alternative basis, <+|rho|+> is half the sum of all entries.
        for coherence in (-HALF, HALF):
            rho = ((HALF, coherence), (coherence, HALF))
            dephased = ((rho[0][0], 0), (0, rho[1][1]))
            self.assertEqual(HALF * sum(map(sum, rho)), HALF + coherence)
            self.assertEqual(HALF * sum(map(sum, dephased)), HALF)
        for choices in product((0, 1), repeat=8):
            policy = dict(zip(PACKETS, choices))
            success, _ = score(lambda packet: 0, policy.__getitem__)
            self.assertEqual(success, HALF, choices)

    def test_one_fair_bit_missing_from_every_channel(self):
        for omitted in range(3):
            for outputs in product((0, 1), repeat=4):
                policy = dict(zip(product((0, 1), repeat=2), outputs))

                def choose_plus(packet):
                    return policy[packet[:omitted] + packet[omitted + 1:]]

                success, _ = score(lambda packet: F(9, 10), choose_plus)
                self.assertEqual(success, HALF, (omitted, outputs))
        # When the partner supplies the third bit the ideal action is available.
        restored, _ = score(lambda packet: F(9, 10), lambda packet: 1 - parity(packet))
        self.assertEqual(restored, F(19, 20))

    def test_bias_and_alignment_must_be_averaged_together(self):
        # The decision is aligned for p=0 and reversed for p=1.
        def bias(packet):
            return F(1) if packet[0] == 0 else HALF

        def choose_plus(packet):
            return int(parity(packet) == packet[0])

        success, alignment = score(bias, choose_plus)
        weighted = sum(bias(packet) * sign(packet[0]) for packet in PACKETS) / 8
        mean_bias = sum(bias(packet) for packet in PACKETS) / 8
        self.assertEqual(success, HALF * (1 + weighted))
        self.assertEqual(success, F(5, 8))
        self.assertEqual(HALF * (1 + mean_bias * alignment), HALF)

    def test_minimal_records_and_repeated_resets(self):
        first, second = (0, 0, 0), (1, 1, 0)
        self.assertEqual(parity(first), parity(second))
        self.assertNotEqual(parity(reset(first, (0,))), parity(reset(second, (0,))))
        for menu, minimum in [((), 2), ((0,), 4), ((0, 1, 2), 8)]:
            # Resets commute and are idempotent, so every word has one of these effects.
            effects = [subset for n in range(len(menu) + 1) for subset in combinations(menu, n)]
            signatures = {tuple(parity(reset(x, e)) for e in effects) for x in PACKETS}
            self.assertEqual(len(signatures), minimum, menu)
        for x in PACKETS:
            q, tail = parity(x), x[1] ^ x[2]
            after = reset(x, (0,))
            self.assertEqual((parity(after), after[1] ^ after[2]), (tail, tail))
            self.assertEqual(tuple(q ^ parity(reset(x, (i,))) for i in range(3)), x)

    def test_supported_schwarzschild_clocks_and_upward_wavelength(self):
        r_upper, r_lower = F(100, 19), F(16, 7)  # in units of the Schwarzschild radius
        alpha_upper, alpha_lower = F(9, 10), F(3, 4)
        self.assertEqual(1 - 1 / r_upper, alpha_upper**2)
        self.assertEqual(1 - 1 / r_lower, alpha_lower**2)
        self.assertEqual(alpha_lower / alpha_upper, F(5, 6))
        self.assertEqual(alpha_upper / alpha_lower, F(6, 5))
        self.assertEqual(540 * alpha_upper / alpha_lower, 648)


if __name__ == "__main__":
    unittest.main()
