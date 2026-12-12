from __future__ import annotations

import unittest

from alpha_engine.grades import Grade, supports


class TestGrades(unittest.TestCase):
    def test_representation_cannot_support_derivation(self) -> None:
        self.assertFalse(supports(Grade.REPRESENTATION, Grade.DERIVATION))

    def test_derivation_supports_representation(self) -> None:
        self.assertTrue(supports(Grade.DERIVATION, Grade.REPRESENTATION))

    def test_equal_ok(self) -> None:
        self.assertTrue(supports(Grade.RECOVERY, Grade.RECOVERY))


if __name__ == "__main__":
    unittest.main()
