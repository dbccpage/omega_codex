from __future__ import annotations

import unittest

from alpha_engine.gates import FunctionGate, Injection, certify


def _ok() -> tuple[bool, str]:
    return True, "ok"


def _fail() -> tuple[bool, str]:
    return False, "seeded-defect-xyz"


class TestGates(unittest.TestCase):
    def test_quiet_without_injection_not_certified(self) -> None:
        quiet = FunctionGate(
            "quiet",
            _ok,
            Injection("seeded-defect-xyz", "run", "passed", 0, True),
        )
        ok, reasons = certify([quiet])
        self.assertFalse(ok)
        self.assertTrue(any("injection" in r for r in reasons))

    def test_biting_and_passing_certifies(self) -> None:
        g = FunctionGate(
            "bite",
            _ok,
            Injection(
                "seeded-defect-xyz",
                "inject",
                "FAIL named seeded-defect-xyz",
                1,
                True,
            ),
        )
        ok, reasons = certify([g])
        self.assertTrue(ok)
        self.assertEqual(reasons, [])

    def test_biting_but_currently_failing(self) -> None:
        g = FunctionGate(
            "live",
            _fail,
            Injection(
                "seeded-defect-xyz",
                "inject",
                "FAIL named seeded-defect-xyz",
                1,
                True,
            ),
        )
        ok, reasons = certify([g])
        self.assertFalse(ok)


if __name__ == "__main__":
    unittest.main()
