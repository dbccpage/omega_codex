"""Byte-compare of demonstration receipts. Does not write the committed file."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path

from verify import compare_or_regen, demo_text


class TestVerify(unittest.TestCase):
    def test_compare_or_regen_fails_closed_on_drift(self) -> None:
        payload = {"authority_effect": "None", "k": 1}
        drifted = {"authority_effect": "None", "k": 2}
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "receipt.json"
            wrote = compare_or_regen(payload, True, target)
            self.assertTrue(wrote["wrote"])
            self.assertTrue(wrote["match"])
            original = target.read_text(encoding="utf-8")
            self.assertEqual(original, demo_text(payload))
            matched = compare_or_regen(payload, False, target)
            self.assertTrue(matched["match"])
            self.assertFalse(matched["wrote"])
            drifted_result = compare_or_regen(drifted, False, target)
            self.assertFalse(drifted_result["match"])
            self.assertFalse(drifted_result["wrote"])
            self.assertEqual(target.read_text(encoding="utf-8"), original)

    def test_compare_or_regen_missing_file_fails_closed(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "absent.json"
            result = compare_or_regen({"k": 1}, False, target)
            self.assertFalse(result["match"])
            self.assertFalse(result["wrote"])
            self.assertFalse(target.exists())


class TestLedgerRustCitations(unittest.TestCase):
    def test_rust_and_toml_tokens_are_extracted(self) -> None:
        import verify
        row = '| AE-PROBE | Representation | probe | absent.rs; a/Cargo.toml | x |'
        self.assertEqual(verify.ledger_tokens(row), ['absent.rs', 'a/Cargo.toml'])

    def test_real_repo_relative_rust_file_resolves(self) -> None:
        import verify
        self.assertIs(verify._resolves('omega_engine/crates_rs/alpha_engine/src/receipt.rs', ''), True)

    def test_absent_rust_file_does_not_resolve(self) -> None:
        import verify
        self.assertIs(verify._resolves('omega_engine/crates_rs/alpha_engine/src/absent.rs', ''), False)

    def test_missing_repo_root_fails_closed(self) -> None:
        import verify
        from unittest.mock import patch
        with patch.object(verify, 'REPO_ROOT', None):
            result = verify.check_ledger()
        self.assertEqual(result['reason'], 'REPO_ROOT_NOT_FOUND')
        self.assertIs(result['ok'], False)

    def test_live_ledger_rust_citations_are_resolved(self) -> None:
        import verify
        row = next(line for line in (verify.ROOT / 'paper_claim_ledger.md').read_text(encoding='utf-8').splitlines() if line.startswith('| AE-INDEP-RUST |'))
        tokens = verify.ledger_tokens(row)
        self.assertIn('omega_engine/crates_rs/alpha_engine/src/receipt.rs', tokens)
        self.assertIn('omega_engine/crates_rs/tests/alpha_engine/crosscheck.rs', tokens)
        result = verify.check_ledger()
        self.assertEqual(result['unresolved'], [])
        self.assertIs(result['ok'], True)

    def test_rust_citation_requires_a_tracked_regular_file(self) -> None:
        import subprocess
        import verify
        from unittest.mock import patch
        with tempfile.TemporaryDirectory() as temp:
            repo = Path(temp)
            subprocess.run(['git', 'init', '--quiet'], cwd=repo, check=True)
            (repo / 'tracked.rs').write_text('// tracked\n', encoding='utf-8')
            (repo / 'untracked.rs').write_text('// decoy\n', encoding='utf-8')
            (repo / 'directory.rs').mkdir()
            subprocess.run(['git', 'add', '--', 'tracked.rs'], cwd=repo, check=True)
            with patch.object(verify, 'REPO_ROOT', repo):
                self.assertIs(verify._resolves('tracked.rs', ''), True)
                self.assertIs(verify._resolves('untracked.rs', ''), False)
                self.assertIs(verify._resolves('directory.rs', ''), False)
