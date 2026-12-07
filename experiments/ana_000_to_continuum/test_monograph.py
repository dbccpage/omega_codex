"""Exact worked examples and controls for the repository edition."""

import json
import unittest
from fractions import Fraction
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory

import check_monograph as book


class WorkedExamples(unittest.TestCase):
    def test_split_lift_and_overlapping_writes_separately(self):
        for start in range(4):
            for steps in range(25):
                split = start ^ (steps % 2)
                cyclic = (start + steps) % 4
                self.assertEqual(split % 2, cyclic % 2)
            self.assertNotEqual((start + 2) % 4, start)
        # Bit zero of the shifted board is the first address in the window.
        for starts, joint in [((0, 1, 2), False), ((0, 3, 6), True)]:
            for anchor in (0, 1):
                boards = [b for b in range(1024) if (b >> 9) & 1 == anchor]
                for pos in starts:
                    self.assertTrue(any((b >> pos) & 7 == 1 for b in boards))
                self.assertEqual(any(all((b >> pos) & 7 == 1 for pos in starts) for b in boards), joint)

    def test_coarse_probe_fibre_count(self):
        for order in (1, 2, 4, 8, 16):
            for factor in (1, 2, 4, 8, 16):
                fine = order * factor
                for residue in range(order):
                    for mark in range(fine):
                        answers = {mark * probe % fine for probe in range(residue, fine, order)}
                        self.assertEqual(len(answers), factor // gcd(mark, factor))

    def test_inverse_of_three_prefixes(self):
        residues = [pow(3, -1, 2**n) for n in range(1, 65)]
        self.assertEqual(residues[:4], [1, 3, 3, 11])
        for depth, value in enumerate(residues, 1):
            for prefix in range(1, depth + 1):
                self.assertEqual(value % 2**prefix, residues[prefix - 1])
                self.assertEqual(3 * value % 2**prefix, 1)

    def test_named_square_quadrature(self):
        for n in range(1, 129):
            numerator = n**2 + 2 * sum(i**2 for i in range(1, n))
            error = Fraction(numerator, 2 * n**3) - Fraction(1, 3)
            self.assertEqual(error, Fraction(2, 12 * n**2))
            self.assertGreater(error, Fraction(1, 12 * n**2))

    def test_square_and_threshold_on_one_cell(self):
        for depth in range(33):
            mesh = 2**depth
            cell = mesh // 3
            left = Fraction(4 * cell + 1, 4 * mesh)
            right = Fraction(4 * cell + 3, 4 * mesh)
            self.assertEqual(int(left * mesh), int(right * mesh))
            self.assertLess(left, Fraction(1, 3))
            self.assertLess(Fraction(1, 3), right)
            self.assertLessEqual(right**2 - left**2, Fraction(2, mesh))

    def test_wrong_power_neville(self):
        x1, x2 = Fraction(1), Fraction(1, 2)
        g1, g2 = x1**2, x2**2
        self.assertEqual((g2 * x1 - g1 * x2) / (x1 - x2), Fraction(-1, 2))


class EditionControls(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ledger = book.LEDGER.read_text(encoding="utf-8")
        cls.graph = json.loads((book.ROOT / "dag/derivation_dag.json").read_text(encoding="utf-8"))
        cls.claims = {label for _, label, _ in book.CLAIM.findall(cls.ledger)}

    def test_home_to_four_derivations(self):
        home = (book.ROOT / "README.md").read_text(encoding="utf-8")
        self.assertIn("experiments/hamilton_noether_sources/ana_000_to_continuum/paper.md", book.LINK.findall(home))
        paper = book.PAPER.read_text(encoding="utf-8")
        self.assertIn("paper_claim_ledger.md", book.LINK.findall(paper))
        destinations = {label: anchor for _, label, anchor in book.CLAIM.findall(self.ledger)}
        routes = {
            "P09": ("refinement", "owe_10_tower_selection.md"),
            "P19": ("integer-thread", "Owe10TowerSelection.lean"),
            "P29": ("integer-dual", "DyadicThreadTopologyPrices.lean"),
            "P30": ("square-budget", "ContractCorrespondence.lean"),
        }
        for label, (anchor, source) in routes.items():
            with self.subTest(claim=label):
                self.assertEqual(destinations[label], anchor)
                proof = paper.split(f'<a id="{anchor}"></a>', 1)[1].split("<a id=", 1)[0]
                row = next(line for line in self.ledger.splitlines() if f'<a id="{label.lower()}">' in line)
                hrefs = book.LINK.findall(proof + "\n" + row)
                self.assertTrue(any(h.partition("#")[0].endswith("/" + source) for h in hrefs))

    def test_rejects_motivation_as_proof(self):
        source = "| OWE-08 | motivates_bridge | OWE-10 |"
        with self.assertRaisesRegex(ValueError, "Graph edge"):
            book.check_graph(self.ledger.replace(source, source.replace("motivates_bridge", "derives")),
                             self.graph, self.claims)

    def test_rejects_omitted_incoming_edge(self):
        with self.assertRaisesRegex(ValueError, "Incoming OWE-10"):
            book.check_graph(self.ledger.replace("| OWE-47 | motivates_bridge | OWE-10 |", ""),
                             self.graph, self.claims)

    def test_rejects_haar_status_promotion(self):
        original = "| OWE-48 | OWED | OPEN_PROOF_OBLIGATION |"
        with self.assertRaisesRegex(ValueError, "Graph status or terms differ"):
            book.check_graph(self.ledger.replace(original, original.replace("OPEN_", "DISCHARGED_")),
                             self.graph, self.claims)

    def test_rejects_wrong_theorem_dependencies(self):
        original = "axis_energy_quadrature` | propext, Quot.sound |"
        with self.assertRaisesRegex(ValueError, "Lean dependencies"):
            book.check_graph(self.ledger.replace(original, "axis_energy_quadrature` | none |"),
                             self.graph, self.claims)

    def test_rejects_dangling_proof_anchor(self):
        with self.assertRaisesRegex(ValueError, "Missing anchor"):
            book.check_link(book.LEDGER, "paper.md#absent-proof")

    def test_fenced_examples_supply_no_link_targets(self):
        with TemporaryDirectory() as directory:
            for marker in ("`", "~"):
                with self.subTest(marker=marker):
                    path = Path(directory) / ("backticks.md" if marker == "`" else "tildes.md")
                    path.write_text("\n".join(("# Before", marker * 4 + "text", "## Ghost", marker * 3,
                                               '<a id="phantom"></a>', marker * 4, "## After")), encoding="utf-8")
                    self.assertEqual(book.anchors(path), {"before", "after"})

    def test_fenced_edges_supply_no_evidence(self):
        row = "| OWE-08 | motivates_bridge | OWE-10 |"
        with self.assertRaisesRegex(ValueError, "Incoming OWE-10"):
            book.check_graph(self.ledger.replace(row, "~~~text\n" + row + "\n~~~"), self.graph, self.claims)

    def test_rejects_wrong_witness_from_correct_receipt(self):
        row = next(line for line in self.ledger.splitlines() if line.startswith("| P30 | DER-16203 |"))
        wrong = row.replace("axis_energy_quadrature", "equal_history_replay")
        with self.assertRaisesRegex(ValueError, "Claim witnesses differ"):
            book.check_graph(self.ledger.replace(row, wrong), self.graph, self.claims)

    def test_rejects_missing_counterexample_and_duplicate_witness(self):
        row = next(line for line in self.ledger.splitlines() if line.startswith("| P26 |")
                   and "group_ring_cancellation_fails" in line)
        for replacement, reason in (("", "Claim witnesses differ"), (row + "\n" + row, "Duplicate declaration")):
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                book.check_graph(self.ledger.replace(row, replacement), self.graph, self.claims)

    def test_rejects_missing_scoped_discharge(self):
        row = "| DER-16216 | extends_to | OWE-49 |"
        with self.assertRaisesRegex(ValueError, "Missing obligation extensions"):
            book.check_graph(self.ledger.replace(row, ""), self.graph, self.claims)


if __name__ == "__main__":
    unittest.main()
