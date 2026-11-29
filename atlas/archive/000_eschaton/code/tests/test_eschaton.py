"""Independent finite enumerations checked against each archive's implementation."""

from itertools import combinations, product
from pathlib import Path
import sys
import unittest

ARCHIVE = Path(__file__).resolve().parents[3]
for program in ("010_pregenesis_to_minimal_symbol_systems",
                "020_symmetric_groups_and_minimal_symbol_systems", "030_genesis"):
    sys.path.insert(0, str(ARCHIVE / program / "code"))

import genesis_checks as genesis
import preservation as pre
import sn_mssn_checks as sn
from derivation.model import AdmitDatum, Impose, Supply, certify, replay
from derivation.observe import profiles, separable


class PaperExamples(unittest.TestCase):
    def test_factorization_on_realized_reports(self):
        histories = ("01", "10", "11")
        counts = tuple(h.count("1") for h in histories)
        for answers in product((0, 1), repeat=len(histories)):
            possible = {tuple(f[c - 1] for c in counts) for f in product((0, 1), repeat=2)}
            factor = pre.report_factor(counts, answers)
            self.assertEqual(factor is not None, answers in possible)
            if factor is not None:
                self.assertEqual(tuple(factor[c] for c in counts), answers)
            self.assertEqual(genesis.quotient_factor(dict(zip(histories, counts)),
                                                    dict(zip(histories, answers))), factor)

    def test_refinement_preserves_count_and_exposes_first_mark(self):
        histories = ("01", "10", "11")
        reports = tuple(h.count("1") for h in histories)
        first = tuple(int(h[0]) for h in histories)
        self.assertIsNone(pre.report_factor(reports, first))
        refined = pre.refine(reports, first)
        self.assertEqual(tuple(q for q, _ in refined), reports)
        self.assertEqual(pre.report_factor(refined, first), dict(zip(refined, first)))

    def test_old_image_and_off_image(self):
        for word in ("", "a", "ab", "bba"):
            self.assertEqual(pre.recover_word(word), word)
            self.assertEqual(pre.erase_word(word), word)
        self.assertIsNone(pre.recover_word("axb"))
        self.assertEqual(pre.erase_word("axb"), "ab")
        self.assertEqual(sn.erase_word("axb", frozenset("ab")), "ab")

    def test_boundaries_before_and_after_attachment(self):
        self.assertEqual(pre.graph_homology_ranks(2, ()), (2, 0))
        self.assertEqual(pre.graph_homology_ranks(2, ((0, 1),)), (1, 0))
        edges = ((0, 1), (1, 2), (2, 0))
        self.assertEqual(pre.boundary(3, edges, (1, 1, 1)), (0, 0, 0))
        self.assertEqual(pre.triangle_h1_class(False, (1, 1, 1)), 1)
        self.assertEqual(pre.triangle_h1_class(True, (1, 1, 1)), 0)

    def test_initial_unresolved_requirement_blocks_fresh_closure(self):
        history = [Supply("<>"), AdmitDatum("a"), AdmitDatum("b"), Impose(0, 1)]
        regime = replay(history)
        self.assertTrue(certify(history, regime))
        self.assertEqual(regime.reqs, {(0, 1)})
        self.assertEqual(profiles(regime), (frozenset(), frozenset()))
        self.assertFalse(separable(regime, 0, 1))
        n = len(regime.data)
        fresh = set(combinations(range(n), 2)) - regime.reqs
        self.assertEqual(fresh, set())
        self.assertLessEqual(2 * len(regime.reqs), n * (n - 1))

    def test_unit_cost_actions(self):
        acts = ("datum", "form", "inst")
        successes = []
        for length in range(3):
            for trace in product(acts, repeat=length):
                state = (False, False)
                for act in trace:
                    state = genesis.apply_act(*state, act)
                if genesis.separates(*state):
                    successes.append(trace)
        self.assertEqual(successes, [("form", "inst")])


if __name__ == "__main__":
    unittest.main()
