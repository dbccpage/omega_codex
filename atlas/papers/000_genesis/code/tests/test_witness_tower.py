"""Finite witnesses for the glyph, repair and address counts in the Genesis Atlas."""

from collections import Counter
from fractions import Fraction
import gzip
from itertools import product
import json
from pathlib import Path
import sys
import tarfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from replay import GENESIS, PRE, REPO

sys.path.insert(0, str(GENESIS / "code"))
sys.path.insert(0, str(PRE / "code/grammar"))
from check_grammars import Grammar
from derivation.candidates import Bounds
from derivation.engine import READINGS, challenge3_report
from derivation.model import AdmitForm, AdmitInst, Impose, replay
from derivation.observe import collapsed_pairs, derivable, plug, profiles, satisfies


class WitnessTowerExamples(unittest.TestCase):
    def test_original_spellings_and_three_outcome_task(self):
        sn = Grammar((REPO / "education/002_sn/grammar/sn.ebnf").read_text(encoding="utf-8"))
        mss = Grammar((REPO / "education/003_mssn/grammar/mssn.ebnf").read_text(encoding="utf-8"))
        self.assertTrue(sn.accepts("ground_token", "<>"))
        self.assertTrue(mss.accepts("raw_glyphs", "<>"))
        self.assertFalse(mss.accepts("word", "<>"))
        self.assertTrue(sn.accepts("retained_pair", "<ab>"))
        self.assertFalse(sn.accepts("sn_presentation", "a"))
        sample = "a0>b2>c1>a0"
        self.assertFalse(mss.accepts("glyph_path", sample))
        self.assertTrue(mss.accepts("label_path", sample))
        self.assertTrue(mss.accepts("suffix_path", sample))

        # The first outcome keeps 'a'. Try all single-glyph codes for the others.
        for alphabet in ("a", "ab", "abc"):
            feasible = any(len({"a", second, third}) == 3
                           for second, third in product(alphabet, repeat=2))
            self.assertEqual(feasible, len(alphabet) >= 3)
        words = ("a", "aa", "aaa")
        self.assertTrue(all(mss.accepts("word", word) for word in words))
        self.assertEqual(set("".join(words)), {"a"})
        self.assertEqual(tuple(map(len, words)), (1, 2, 3))

    def test_minimum_tag_alphabet_for_one_question(self):
        # Ask a three-valued question of three histories with a two-valued report.
        for reports in product(range(2), repeat=3):
            for answers in product(range(3), repeat=3):
                fibers = [{a for r, a in zip(reports, answers) if r == value} for value in reports]
                width = max(map(len, fibers))
                for alphabet in range(1, 4):
                    feasible = False
                    for tags in product(range(alphabet), repeat=3):
                        inputs = list(zip(reports, tags))
                        decoder = dict(zip(inputs, answers))
                        if tuple(decoder[key] for key in inputs) == answers:
                            feasible = True
                            break
                    self.assertEqual(feasible, alphabet >= width)

    def test_two_item_repairs_by_arity_and_endpoint_exchange(self):
        for reading in READINGS:
            base = replay(reading.genesis)
            a, b = reading.target
            exchange = dict(enumerate(range(base.n_data())))
            exchange[a], exchange[b] = b, a
            class_counts = []
            for arity in range(1, 9):
                representatives = set()
                for args in product(range(base.n_data()), repeat=arity):
                    swapped = tuple(exchange[d] for d in args)
                    if swapped != args:
                        representatives.add(min(args, swapped))
                expected = 2 ** (arity - 1) if reading.name == "L" else (3 ** arity - 1) // 2
                self.assertEqual(len(representatives), expected)
                class_counts.append(len(representatives))
            # Compare the two lowest arities with the original semantic enumerator.
            original = challenge3_report(reading, Bounds(max_items=2, max_arity=2))["mu1"]
            self.assertEqual(len(original["iso_classes"]), sum(class_counts[:2]))

            symmetric = replay(
                (Impose(a, b), AdmitForm(2), AdmitInst(0, (a, b)), AdmitInst(0, (b, a))),
                base,
            )
            swapped_facts = {(form, tuple(exchange[d] for d in args))
                             for form, args in symmetric.insts}
            self.assertEqual(swapped_facts, symmetric.insts)
            context = (0, (None, a))
            self.assertFalse(derivable(symmetric, plug(context, a)))
            self.assertTrue(derivable(symmetric, plug(context, b)))

    def test_fresh_unary_rounds_from_each_repaired_reading(self):
        for reading in READINGS:
            a, b = reading.target
            state = replay((*reading.genesis, Impose(a, b), AdmitForm(1), AdmitInst(0, (a,))))
            initial_classes = len(set(profiles(state)))
            rounds = 0
            while pairs := collapsed_pairs(state):
                target = pairs[0]
                before = len(set(profiles(state)))
                fresh = len(state.forms)
                state = replay((Impose(*target), AdmitForm(1), AdmitInst(fresh, (target[0],))), state)
                self.assertTrue(satisfies(state))
                self.assertEqual(len(set(profiles(state))), before + 1)
                rounds += 1
            self.assertEqual(rounds, state.n_data() - initial_classes)
            self.assertEqual(rounds, 0 if reading.name == "L" else 1)

    def test_seed_2312_coordinate_projections(self):
        seed = REPO / "experiments/product_paper_ripper/mub6_classification/evidence/b2312"
        tree = json.loads((seed / "tree.json").read_bytes())
        counts = {}
        with tarfile.open(seed / "leaves.tar") as archive:
            for child in tree["tree"]["children"]:
                name = child["normal_form"]
                with archive.extractfile(f"leaves/{name}.json.gz") as leaf:
                    data = json.loads(gzip.decompress(leaf.read()))
                address = tuple(data["cell"])
                self.assertEqual(name, "_".join(map(str, (1, *address))))
                self.assertEqual(data["ball"], 2312)
                self.assertNotIn(address, counts)
                normal = data["normal_form"]
                decisions = Counter(p["status"] for p in normal["patterns"].values())
                self.assertEqual(decisions.total(), normal["pattern_count"])
                self.assertLessEqual(set(decisions), {"CLASSIFIED", "EXCLUDED"})
                counts[address] = decisions
        self.assertEqual(set(counts), set(product(range(2), repeat=4)))
        verdicts = {address: row["CLASSIFIED"] > 0 for address, row in counts.items()}
        for bit, totals in enumerate(((28, 0), (164, 23))):
            matching = [row for addr, row in counts.items() if addr[2] == bit]
            actual = tuple(sum(r[key] for r in matching) for key in ("EXCLUDED", "CLASSIFIED"))
            self.assertEqual(actual, totals)
        for mask in product((False, True), repeat=4):
            possible = {}
            for address, verdict in verdicts.items():
                kept = tuple(d for d, retain in zip(address, mask) if retain)
                possible.setdefault(kept, set()).add(verdict)
            self.assertEqual(all(len(values) == 1 for values in possible.values()), mask[2])
        self.assertNotEqual(verdicts[0, 0, 0, 0], verdicts[0, 0, 1, 0])
        self.assertEqual(counts[0, 0, 1, 0]["CLASSIFIED"], 4)
        self.assertEqual(counts[0, 0, 1, 1]["CLASSIFIED"], 1)

    def test_squared_overlap_for_the_inner_phase_box(self):
        # For 0 <= t <= 2, cos(t) >= 1 - t²/2 + t⁴/24 - t⁶/720.
        # Each coordinate difference is <= pi*h/48 < (22/7)*h/48 < 2.
        lower_sum = Fraction(1)
        for h in (15, 16, 29, 13, 11):
            t = Fraction(22 * h, 7 * 48)
            self.assertLess(t, 2)
            lower_sum += 1 - t**2 / 2 + t**4 / 24 - t**6 / 720
        self.assertGreater(lower_sum, 3)
        self.assertGreater((lower_sum / 6) ** 2, Fraction(1, 4))
