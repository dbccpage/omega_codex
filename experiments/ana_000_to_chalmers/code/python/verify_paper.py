"""Run with py -3.12 experiments/ana_000_to_chalmers/code/python/verify_paper.py (standard library, zero-float)."""

import unittest
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod

PhasePair = tuple[int, int]


def phase_add(left: PhasePair, right: PhasePair) -> PhasePair:
    return (left[0] + right[0], left[1] + right[1])


def phase_sub(left: PhasePair, right: PhasePair) -> PhasePair:
    return (left[0] - right[0], left[1] - right[1])


def phase_mul(left: PhasePair, right: PhasePair) -> PhasePair:
    return (
        left[0] * right[0] - left[1] * right[1],
        left[0] * right[1] + left[1] * right[0],
    )


def phase_conj(val: PhasePair) -> PhasePair:
    return (val[0], -val[1])


def phase_norm_sq(val: PhasePair) -> int:
    return val[0] * val[0] + val[1] * val[1]


def phase_prod(items) -> PhasePair:
    acc: PhasePair = (1, 0)
    for item in items:
        acc = phase_mul(acc, item)
    return acc


def phase_sum(items) -> PhasePair:
    re = 0
    im = 0
    for r_i, i_i in items:
        re += r_i
        im += i_i
    return (re, im)


def free_phase(quarter_turns):
    """A freely evolving excited ket picks up exp(-i omega tau) as exact (re, im) integer pairs."""
    return ((1, 0), (0, -1), (-1, 0), (0, 1))[quarter_turns % 4]


def lab_modes(tails):
    """Computational labels 00, 01, 10, 11 in incoming, outgoing order."""
    return tuple(2 * (1 - tails[i - 1]) + tails[i] for i in range(3))


def triangle(phase_steps):
    """Eight amplitudes in units of 1/sqrt(8), with edge phases in quarter turns."""
    amplitudes = {}
    for tails in product((0, 1), repeat=3):
        angle = sum(tail * phase for tail, phase in zip(tails, phase_steps))
        amplitudes[lab_modes(tails)] = free_phase(angle)
    return amplitudes


class PaperCalculations(unittest.TestCase):
    def test_five_spin_ring(self):
        sites = range(5)
        signs = {}
        for bits in product((0, 1), repeat=5):
            changes = sum(bits[i] != bits[(i + 1) % 5] for i in sites)
            self.assertEqual(changes % 2, 0)
            signs[bits] = (-1) ** (changes // 2)

        for pair in combinations(sites, 2):
            discarded = [i for i in sites if i not in pair]
            density = Counter()
            for bra, ket in product(signs, repeat=2):
                if all(bra[i] == ket[i] for i in discarded):
                    row = tuple(bra[i] for i in pair)
                    col = tuple(ket[i] for i in pair)
                    density[row, col] += signs[bra] * signs[ket]
            for row, col in product(product((0, 1), repeat=2), repeat=2):
                self.assertEqual(density[row, col], 8 if row == col else 0)

        for j in sites:
            for bits, sign in signs.items():
                flipped = bits[:j] + (1 - bits[j],) + bits[j + 1:]
                z_sign = (-1) ** (bits[j - 1] + bits[(j + 1) % 5])
                self.assertEqual(z_sign * signs[flipped], -sign)
                # Z^{\otimes 5} bridge maps -1 Ising convention (CH-05) to +1 graph convention (PI-02A).
                z5_ket = (-1) ** sum(bits)
                z5_flipped = (-1) ** sum(flipped)
                self.assertEqual(
                    z_sign * (z5_flipped * signs[flipped]),
                    (z5_ket * sign),
                )

    def test_two_mass_rate_and_concurrence(self):
        # Distances in branch order 00, 01, 10, 11. G*m_A*m_B/hbar = 1.
        energies = [Fraction(-1, b - a) for a in (0, 1) for b in (3, 4)]
        e00, e01, e10, e11 = energies
        self.assertEqual(abs(e00 - e01 - e10 + e11) * Fraction(1, 2), Fraction(1, 24))

        # At t = 12*pi, E*t is exactly 24*E quarter turns.
        amplitudes = []
        for energy in energies:
            turns = 24 * energy
            self.assertEqual(turns.denominator, 1)
            re_ph, im_ph = free_phase(turns.numerator)
            self.assertEqual(im_ph, 0)
            amplitudes.append(Fraction(re_ph, 2))
        a, b, c, d = amplitudes
        concurrence = 2 * abs(a * d - b * c)
        self.assertEqual(concurrence, 1)
        # First diagonal entry and off-diagonal entry of each real marginal.
        marginal_entries = (
            (a * a + b * b, a * c + b * d),
            (a * a + c * c, a * b + c * d),
        )
        for diagonal, off_diagonal in marginal_entries:
            self.assertEqual((diagonal, off_diagonal), (Fraction(1, 2), 0))

        # Dynamically construct |psi><psi| - rho_A tensor rho_B from amplitudes and extract eigenvalues.
        rho = [[amplitudes[i] * amplitudes[j] for j in range(4)] for i in range(4)]
        rho_a = [
            [
                sum(rho[2 * i0 + k][2 * i1 + k] for k in range(2))
                for i1 in range(2)
            ]
            for i0 in range(2)
        ]
        rho_b = [
            [
                sum(rho[2 * k + j0][2 * k + j1] for k in range(2))
                for j1 in range(2)
            ]
            for j0 in range(2)
        ]
        prod_marg = [
            [
                rho_a[i // 2][j // 2] * rho_b[i % 2][j % 2]
                for j in range(4)
            ]
            for i in range(4)
        ]
        delta = [[rho[i][j] - prod_marg[i][j] for j in range(4)] for i in range(4)]

        # Orthogonal eigenbasis via exact rational Gram-Schmidt starting from psi.
        basis = [tuple(amplitudes)]
        for candidate in ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)):
            w = [Fraction(c_i) for c_i in candidate]
            for b_vec in basis:
                b_norm_sq = sum(x * x for x in b_vec)
                dot = sum(w[k] * b_vec[k] for k in range(4))
                w = [w[k] - (dot / b_norm_sq) * b_vec[k] for k in range(4)]
            if any(x != 0 for x in w):
                basis.append(tuple(w))
            if len(basis) == 4:
                break
        self.assertEqual(len(basis), 4)
        eigenvalues = []
        for idx, vec in enumerate(basis):
            norm_sq = sum(v * v for v in vec)
            self.assertGreater(norm_sq, 0)
            for other in basis[idx + 1:]:
                self.assertEqual(sum(v * w for v, w in zip(vec, other)), 0)
            img = tuple(sum(delta[r][col] * vec[col] for col in range(4)) for r in range(4))
            lam = sum(v * mv for v, mv in zip(vec, img)) / norm_sq
            self.assertEqual(img, tuple(lam * v for v in vec))
            eigenvalues.append(lam)

        defect = sum(abs(lam) for lam in eigenvalues)
        self.assertEqual(defect, Fraction(3, 2))
        self.assertEqual(defect, concurrence + concurrence * concurrence * Fraction(1, 2))

    def test_schwarzschild_frequency_ratio(self):
        # Radii in units of L, with the Schwarzschild radius set to 1.
        inner, outer = Fraction(4, 3), Fraction(16, 7)
        lapse_inner_sq = Fraction(1, 1) - Fraction(1, 1) / inner
        lapse_outer_sq = Fraction(1, 1) - Fraction(1, 1) / outer
        self.assertEqual(
            (lapse_inner_sq, lapse_outer_sq), (Fraction(1, 2)**2, Fraction(3, 4)**2)
        )
        ratio_sq = lapse_inner_sq / lapse_outer_sq
        self.assertEqual(ratio_sq, Fraction(2, 3)**2)
        self.assertEqual(
            (Fraction(1, 1) - ratio_sq) / (Fraction(1, 1) / inner - ratio_sq / outer),
            1,
        )

    def test_pink_lamp(self):
        def flash(tail_time, head_time, dial):
            # The two matching outcomes have opposite amplitudes.
            numerator = phase_add(
                phase_mul(free_phase(head_time), free_phase(dial)),
                free_phase(tail_time),
            )
            return Fraction(phase_norm_sq(numerator), 4)

        routes = ((2, 1), (1, 2))
        table = [[flash(*route, dial) for dial in (0, 1)] for route in routes]
        self.assertEqual(table, [[Fraction(1, 2), 1], [Fraction(1, 2), 0]])
        for dial in range(4):
            self.assertEqual(
                sum(flash(*route, dial) for route in routes) * Fraction(1, 2),
                Fraction(1, 2),
            )
        for tail, head in routes:
            self.assertEqual(flash(tail, head, tail - head), 1)

    def test_oriented_triangle_phase(self):
        # Evolve the occupied endpoint clocks separately and remove the all-heads phase.
        routes = ((2, 1), (1, 3), (2, 0))
        edge_state = triangle(tuple(tail - head for tail, head in routes))
        heads_phase = phase_prod(free_phase(head) for _, head in routes)
        for tails in product((0, 1), repeat=3):
            elapsed = [tail if occupied else head for occupied, (tail, head) in zip(tails, routes)]
            evolved = phase_prod(free_phase(time) for time in elapsed)
            self.assertEqual(
                edge_state[lab_modes(tails)],
                phase_mul(evolved, phase_conj(heads_phase)),
            )
        self.assertEqual(edge_state[lab_modes((1, 1, 1))], (0, -1))

    def test_triangle_outcomes(self):
        states = (triangle((0, 0, 0)), triangle((0, 0, 2)))
        # Omit the 1/sqrt(2) factor for each sign until squaring the amplitude.
        rows = {
            "0": (1, 0, 0, 0),
            "2": (0, 0, 0, 1),
            "+": (0, 1, 1, 0),
            "-": (0, -1, 1, 0),
        }
        totals = [0, 0]
        best = 0
        for record in product(rows, repeat=3):
            signs = record.count("+") + record.count("-")
            probabilities = []
            for h, state in enumerate(states):
                amplitude = phase_sum(
                    (
                        weight[0] * prod(rows[outcome][mode] for outcome, mode in zip(record, modes)),
                        weight[1] * prod(rows[outcome][mode] for outcome, mode in zip(record, modes)),
                    )
                    for modes, weight in state.items()
                )
                self.assertEqual(amplitude[1], 0)
                probability = Fraction(amplitude[0] ** 2, 8 * 2**signs)
                probabilities.append(probability)
                totals[h] += probability
            if signs == 3:
                parity_guess = record.count("-") % 2
                self.assertEqual(probabilities[1 - parity_guess], 0)
            else:
                self.assertEqual(probabilities[0], probabilities[1])
            best += max(probabilities)
        self.assertEqual(totals, [1, 1])
        self.assertEqual(best * Fraction(1, 2), Fraction(5, 8))

    def test_triangle_bound_and_missing_lab(self):
        zero, pi = triangle((0, 0, 0)), triangle((0, 0, 2))
        numbers = {modes: tuple(m.bit_count() for m in modes) for modes in zero}
        sectors = Counter(numbers.values())
        self.assertEqual(sectors[(1, 1, 1)], 2)
        self.assertEqual(sorted(sectors.values()), [1, 1, 1, 1, 1, 1, 2])

        difference = {}
        for bra, ket in product(zero, repeat=2):
            if numbers[bra] == numbers[ket]:
                diff_pair = phase_sub(
                    phase_mul(zero[bra], phase_conj(zero[ket])),
                    phase_mul(pi[bra], phase_conj(pi[ket])),
                )
                self.assertEqual(diff_pair[1], 0)
                entry = Fraction(diff_pair[0], 8)
                if entry:
                    difference[bra, ket] = entry
        heads, tails = lab_modes((0, 0, 0)), lab_modes((1, 1, 1))
        quarter = Fraction(1, 4)
        self.assertEqual(difference, {(heads, tails): quarter, (tails, heads): quarter})
        # The two eigenvalues of this off-diagonal block are +entry and -entry.
        trace_norm = 2 * abs(difference[heads, tails])
        self.assertEqual(Fraction(1, 2) + trace_norm * Fraction(1, 4), Fraction(5, 8))
        for missing in range(3):
            for bra, ket in difference:
                # Tracing the missing lab keeps a matrix unit only if these labels agree.
                self.assertNotEqual(bra[missing], ket[missing])

    def test_ca_with_shared_phase_reference(self):
        for phase, expected_parity in ((0, 1), (2, -1)):
            state = triangle((0, 0, phase))
            # X at each end of CA flips A's incoming bit and C's outgoing bit.
            parity = phase_sum(
                phase_mul(weight, phase_conj(state[a ^ 2, b, c ^ 1]))
                for (a, b, c), weight in state.items()
            )
            self.assertEqual(parity[1], 0)
            self.assertEqual(Fraction(parity[0], 8), expected_parity)


if __name__ == "__main__":
    unittest.main()
