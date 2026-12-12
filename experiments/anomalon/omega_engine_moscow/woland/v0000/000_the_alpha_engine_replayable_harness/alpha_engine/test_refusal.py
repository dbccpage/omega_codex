from __future__ import annotations

import unittest

from alpha_engine.refusal import Obstruction, guarded_word_ok


class TestRefusal(unittest.TestCase):
    def test_terminal_shape(self) -> None:
        o = Obstruction("ENDOGENOUS_DEMAND", "Impose or declared policy", "LLM goal")
        text = o.as_terminal()
        self.assertTrue(text.startswith("NO_ENDOGENOUS_DEMAND"))
        self.assertIn("LLM goal", text)

    def test_guarded_word_without_scope(self) -> None:
        self.assertFalse(guarded_word_ok("forced", False))
        self.assertTrue(guarded_word_ok("forced", True))
        self.assertTrue(guarded_word_ok("orange", False))


if __name__ == "__main__":
    unittest.main()
