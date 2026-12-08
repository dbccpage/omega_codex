from __future__ import annotations

import unittest

from alpha_engine.grades import Grade
from alpha_engine.ledger import Claim, Ledger


class TestLedger(unittest.TestCase):
    def test_missing_name_fails(self) -> None:
        led = Ledger()
        led.add(
            Claim(
                "AE-X",
                Grade.REPRESENTATION,
                "s",
                "theorem",
                ("no_such_test",),
                "f",
            )
        )
        self.assertEqual(led.check_evidence_resolves(), ["AE-X:no_such_test"])

    def test_grade_inflation_fails(self) -> None:
        led = Ledger()
        led.add_name("test_foo", Grade.REPRESENTATION)
        led.add(
            Claim(
                "AE-Y",
                Grade.DERIVATION,
                "s",
                "theorem",
                ("test_foo",),
                "f",
            )
        )
        self.assertEqual(led.check_grades(), ["AE-Y"])

    def test_theorem_plus_test_supports_derivation(self) -> None:
        led = Ledger()
        led.add_name("test_foo", Grade.REPRESENTATION)
        led.add_name("supply_no_op", Grade.DERIVATION)
        led.add(
            Claim(
                "AE-Z",
                Grade.DERIVATION,
                "s",
                "theorem",
                ("test_foo", "supply_no_op"),
                "f",
            )
        )
        self.assertEqual(led.check_evidence_resolves(), [])
        self.assertEqual(led.check_grades(), [])


if __name__ == "__main__":
    unittest.main()
