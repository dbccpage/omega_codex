"""Regression checks for the citations reviewed on Omega PR 431."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import verify


class AtlasCitations(unittest.TestCase):
    def test_lggr_redirect_in_integrated_navigator(self):
        old = "https://github.com/dbccpage/local_green_global_red_lggr"
        navigator = verify.ATLAS / "README.md"
        original = navigator.read_text(encoding="utf-8")
        self.assertEqual(original.count(old), 1)
        with tempfile.TemporaryDirectory() as temp:
            atlas = Path(temp)
            (atlas / "README.md").write_text(original.replace(old, "https://github.com/dbccpage/omega_codex"),
                                            encoding="utf-8")
            with patch.object(verify, "ATLAS", atlas):
                with self.assertRaisesRegex(ValueError, "line or link drift in README.md"):
                    verify.verify_atlas()

    def test_source_map_is_pinned(self):
        path = Path("archive/tfqm/source_map.rust-workspace.json")
        data = json.loads((verify.ATLAS / path).read_bytes())
        data["documents"][0]["source_blob"] = "0" * 40
        with tempfile.TemporaryDirectory() as temp:
            atlas = Path(temp)
            (atlas / path).parent.mkdir(parents=True)
            (atlas / path).write_text(json.dumps(data), encoding="utf-8")
            with patch.object(verify, "ATLAS", atlas):
                with self.assertRaisesRegex(ValueError, "source map differs from its pinned blob"):
                    verify.source_documents()

    def test_born_companion_claim_links(self):
        navigator = (verify.ATLAS / "README.md").read_text(encoding="utf-8")
        verify.verify_born_claim_links(navigator)

        companion = verify.ATLAS / verify.BORN_COMPANION
        old = "#l1-framework-kkt-cert)"
        read_text = Path.read_text

        def typo_in_fragment(path, *args, **kwargs):
            text = read_text(path, *args, **kwargs)
            if path == companion:
                self.assertEqual(text.count(old), 1)
                return text.replace(old, "#l1-framework-kkt-cer)")
            return text

        with patch.object(Path, "read_text", typo_in_fragment):
            with self.assertRaisesRegex(ValueError, "wrong Born-readout fragment for L1-FRAMEWORK-KKT-CERT"):
                verify.verify_atlas()


if __name__ == "__main__":
    unittest.main()
