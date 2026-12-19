"""Mutation-sensitive unit tests for Chunk 5 cross-artifact binding verifier."""

from __future__ import annotations

import importlib.util
import pathlib
import sys
import unittest

BINDINGS_PATH = pathlib.Path(__file__).resolve().parents[1] / "verify_atlas_bindings.py"
_SPEC = importlib.util.spec_from_file_location("verify_atlas_bindings", BINDINGS_PATH)
assert _SPEC is not None and _SPEC.loader is not None
vab = importlib.util.module_from_spec(_SPEC)
sys.modules["verify_atlas_bindings"] = vab
_SPEC.loader.exec_module(vab)

GENESIS_DIR = pathlib.Path(__file__).resolve().parents[2]


class AtlasBindingsTests(unittest.TestCase):
    def test_live_repository_bindings_exact(self) -> None:
        summary = vab.verify_repository_bindings(GENESIS_DIR)
        self.assertEqual(summary["claims"], 48)
        self.assertEqual(summary["theorems"], 255)
        self.assertEqual(summary["audit_directives"], 255)
        self.assertEqual(summary["chunk_tests"], 16)
        self.assertEqual(summary["register_tokens"], 13)

    def test_mutation_controls_fail_closed(self) -> None:
        paper_text = (GENESIS_DIR / "paper.md").read_text(encoding="utf-8")
        ledger_text = (GENESIS_DIR / "claim_ledger.md").read_text(encoding="utf-8")
        audit_text = (GENESIS_DIR / "lean4/GenesisAtlas/Audit_AllAxioms.lean").read_text(encoding="utf-8")
        register_text = (GENESIS_DIR / "docs/refuted_and_open_register.md").read_text(encoding="utf-8")
        lean_texts = {
            short: (GENESIS_DIR / f"lean4/GenesisAtlas/{mod_name}.lean").read_text(encoding="utf-8")
            for short, mod_name, _ in vab.CHAPTER_MODULES
        }
        test_texts = {
            p.name: p.read_text(encoding="utf-8")
            for p in sorted((GENESIS_DIR / "code/tests").glob("test_chunk*.py"))
        }

        # 1. Missing claim row in claim_ledger.md must fail
        with self.assertRaises(AssertionError):
            vab.verify_claim_bijection(paper_text, ledger_text.replace("`GCA-C8-06`", "`GCA-C8-99`"))

        # 2. Dropping a #print axioms directive in Audit_AllAxioms must fail
        with self.assertRaises(AssertionError):
            vab.verify_lean_and_audit_bindings(
                lean_texts,
                audit_text.replace("#print axioms GenesisAtlas.Ch08.all_frontier_items_remain_open", ""),
                paper_text,
                ledger_text,
            )

        # 3. Unknown theorem citation in claim_ledger.md must fail
        with self.assertRaises(AssertionError):
            vab.verify_lean_and_audit_bindings(
                lean_texts,
                audit_text,
                paper_text,
                ledger_text.replace("`all_frontier_items_remain_open`", "`nonexistent_phantom_theorem`"),
            )

        # 4. Forbidden `sorry` injected into a chapter file must fail
        tampered_lean = dict(lean_texts)
        tampered_lean["Ch01"] = tampered_lean["Ch01"] + "\ntheorem bad_tmp : True := sorry\n"
        with self.assertRaises(AssertionError):
            vab.verify_lean_and_audit_bindings(tampered_lean, audit_text, paper_text, ledger_text)

        # 5. Missing/renamed Python unit test reference or tampered register token must fail
        with self.assertRaises(AssertionError):
            vab.verify_test_and_register_bindings(
                test_texts,
                paper_text,
                ledger_text.replace("test_auth_incompleteness_exact_agent_grid_and_replay_defeat", "test_fake_missing"),
                register_text,
            )
        with self.assertRaises(AssertionError):
            vab.verify_test_and_register_bindings(
                test_texts,
                paper_text,
                ledger_text,
                register_text.replace("PGM-031", "PGM-XXX"),
            )


if __name__ == "__main__":
    unittest.main()

