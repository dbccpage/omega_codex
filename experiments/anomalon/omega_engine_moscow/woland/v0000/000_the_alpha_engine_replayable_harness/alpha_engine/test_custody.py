from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from alpha_engine.custody import CustodyChain, Pin, sha256_bytes


class TestCustody(unittest.TestCase):
    def test_mismatch_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "a.txt").write_bytes(b"hello\n")
            good = sha256_bytes(b"hello\n")
            chain = CustodyChain(root, (Pin("a.txt", good),))
            self.assertEqual(chain.verify(), [])
            (root / "a.txt").write_bytes(b"HELLO\n")
            self.assertEqual(chain.verify(), ["mismatch:a.txt"])

    def test_missing_fails(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            chain = CustodyChain(root, (Pin("gone.txt", "00"),))
            self.assertEqual(chain.verify(), ["missing:gone.txt"])


if __name__ == "__main__":
    unittest.main()
