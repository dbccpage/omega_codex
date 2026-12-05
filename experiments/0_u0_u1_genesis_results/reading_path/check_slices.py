"""Replay the finite controls for the Genesis reading path with exact arithmetic."""

from fractions import Fraction
from itertools import combinations, product
from math import prod
import unittest


class ReadingPathControls(unittest.TestCase):
    def test_indexed_report_does_not_count_everyone(self):
        index = ("p", "q")
        carriers = ({"p": False, "q": True}, {"p": False, "q": True, "z": False})
        observations = [
            (
                tuple(report[x] for x in index),
                tuple(x == y for x, y in product(index, repeat=2)),
            )
            for report in carriers
        ]
        self.assertEqual(observations[0], observations[1])
        counts = [tuple(list(report.values()).count(v) for v in (False, True)) for report in carriers]
        self.assertEqual(counts, [(1, 1), (2, 1)])

    def test_filling_coloring_and_partner_are_separate(self):
        cases = (
            ("edge", ((0, 1),), (True, True, True)),
            ("triangle", ((0, 1), (1, 2), (2, 0)), (True, False, False)),
            ("square", ((0, 1), (1, 2), (2, 3), (3, 0)), (True, True, False)),
            ("self-link", ((0, 0),), (False, False, False)),
        )
        for name, edges, expected in cases:
            with self.subTest(name=name):
                vertices = sorted({vertex for edge in edges for vertex in edge})
                distinct = all(left != right for left, right in edges)
                coloring = any(
                    all(colors[left] != colors[right] for left, right in edges)
                    for colors in (
                        dict(zip(vertices, bits, strict=True))
                        for bits in product((0, 1), repeat=len(vertices))
                    )
                )
                neighbors = {vertex: set() for vertex in vertices}
                for left, right in edges:
                    neighbors[left].add(right)
                    neighbors[right].add(left)
                free_partner = all(len(ends) == 1 and vertex not in ends for vertex, ends in neighbors.items())
                self.assertEqual((distinct, coloring, free_partner), expected)

    def test_pairwise_agreement_does_not_select_a_common_edit(self):
        rows = ({"a", "b"}, {"b", "c"}, {"a", "c"})
        self.assertEqual([left & right for left, right in combinations(rows, 2)],
                         [{"b"}, {"a"}, {"c"}])
        self.assertEqual(set.intersection(*rows), set())
        decoder = {0: "b", 1: "a"}
        for tag, allowed in zip((0, 0, 1), rows, strict=True):
            self.assertIn(decoder[tag], allowed)

    def test_sign_frame_changes_preserve_the_loop(self):
        edges = ((0, 1), (1, 2), (2, 0))
        for signs, frames in product(product((-1, 1), repeat=3), repeat=2):
            changed = tuple(
                frames[u] * sign * frames[v]
                for (u, v), sign in zip(edges, signs, strict=True)
            )

            # Start at +1 and walk the changed edges twice.
            endpoint = 1
            readings = [endpoint]
            for _ in range(2):
                for sign in changed:
                    endpoint *= sign
                readings.append(endpoint)
            self.assertEqual(readings, [1, prod(signs), 1])

    def test_priced_edits_repair_the_negative_triangle(self):
        signs = (1, 1, -1)
        outcomes = {}
        for size in range(len(signs) + 1):
            for edit in combinations(range(1, len(signs) + 1), size):
                outcomes[edit] = prod(
                    -sign if edge in edit else sign
                    for edge, sign in enumerate(signs, start=1)
                )

        self.assertEqual(len(outcomes), 8)
        successful = {edit for edit, sign in outcomes.items() if sign == 1}
        self.assertEqual(successful, {(1,), (2,), (3,), (1, 2, 3)})

        for prices, expected_edit in (((1, 2, 3), (1,)), ((3, 2, 1), (3,))):
            costs = {edit: sum(prices[i - 1] for i in edit) for edit in successful}
            best = min(costs.values())
            self.assertEqual(best, 1)
            self.assertEqual({edit for edit, cost in costs.items() if cost == best}, {expected_edit})

    def test_the_shared_point_and_the_unit_hinge(self):
        # For these quadratic Hamiltonians the centered difference is the exact derivative.
        def free(q, p):
            return Fraction(p * p, 2)

        def spring(q, p):
            return Fraction(q * q + p * p, 2)

        velocities = [
            ((h(1, 1) - h(1, -1)) / 2, -(h(2, 0) - h(0, 0)) / 2)
            for h in (free, spring)
        ]
        self.assertEqual(velocities, [(0, 0), (0, -1)])
        radial_squared_length = 1 - Fraction(1, 2)**2
        radial_dot = (2 * radial_squared_length - 1) / 2
        self.assertEqual(radial_dot / radial_squared_length, Fraction(1, 3))


if __name__ == "__main__":
    unittest.main()
