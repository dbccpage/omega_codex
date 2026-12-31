#!/usr/bin/env python3
"""Tests for the OEOS SHA-256 event-chain checker.

Run: python3 test_event_chain.py
Exercises the running checker (`event_chain_check.py`) as a subprocess
on generated fixtures: a valid chain is accepted; tampered, reordered,
truncated, and wrong-genesis chains are refused. Also pins SHA-256
itself against the published empty-string test vector, so a broken
hash layer cannot silently agree with itself.
"""

import hashlib
import os
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
CHECKER = os.path.join(HERE, "event_chain_check.py")
FIXTURES = os.path.join(HERE, "event_chain_fixtures.py")


def run_checker(path: str) -> tuple[int, str]:
    proc = subprocess.run(
        [sys.executable, CHECKER, path],
        capture_output=True,
        text=True,
        timeout=60,
    )
    return proc.returncode, proc.stdout.strip()


class EventChainTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.dir = tempfile.mkdtemp(prefix="oeos_event_chain_")
        proc = subprocess.run(
            [sys.executable, FIXTURES, cls.dir],
            capture_output=True,
            text=True,
            timeout=60,
        )
        assert proc.returncode == 0, proc.stderr

    def fixture(self, name: str) -> str:
        return os.path.join(self.dir, name)

    def test_sha256_empty_vector(self) -> None:
        self.assertEqual(
            hashlib.sha256(b"").hexdigest(),
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
        )

    def test_valid_accepted(self) -> None:
        code, out = run_checker(self.fixture("valid.json"))
        self.assertEqual(code, 0, out)
        self.assertTrue(out.startswith("ACCEPT"), out)

    def test_tampered_refused(self) -> None:
        code, out = run_checker(self.fixture("tampered.json"))
        self.assertEqual(code, 1, out)
        self.assertTrue(out.startswith("REFUSE"), out)

    def test_reordered_refused(self) -> None:
        code, out = run_checker(self.fixture("reordered.json"))
        self.assertEqual(code, 1, out)
        self.assertTrue(out.startswith("REFUSE"), out)

    def test_truncated_refused(self) -> None:
        code, out = run_checker(self.fixture("truncated.json"))
        self.assertEqual(code, 1, out)
        self.assertTrue(out.startswith("REFUSE"), out)

    def test_wrong_genesis_refused(self) -> None:
        code, out = run_checker(self.fixture("wrong_genesis.json"))
        self.assertEqual(code, 1, out)
        self.assertIn("wrong-genesis", out)


if __name__ == "__main__":
    unittest.main(verbosity=2)
