"""Regression checks for the citations reviewed on Omega PR 431."""
import hashlib
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

import verify


class AtlasCitations(unittest.TestCase):
    def test_lggr_redirect_in_both_navigators(self):
        old = b"https://github.com/dbccpage/local_green_global_red_lggr"
        new = b"https://github.com/dbccpage/omega_codex"
        with tempfile.TemporaryDirectory() as temp:
            atlas = Path(temp)
            (atlas / "tfqm/original").mkdir(parents=True)
            for name in ("README.md", "tfqm/README.md"):
                data = (verify.ATLAS / name).read_bytes()
                self.assertEqual(data.count(old), 1)
                (atlas / name).write_bytes(data.replace(old, new))
            for name in ("tfqm/original/README.md", "tfqm/source_map.rust-workspace.json"):
                shutil.copyfile(verify.ATLAS / name, atlas / name)

            with patch.object(verify, "ATLAS", atlas):
                with self.assertRaisesRegex(ValueError, "reviewed Atlas digest differs: README.md"):
                    verify.verify_atlas()
                map_path = atlas / "tfqm/source_map.rust-workspace.json"
                source_map = json.loads(map_path.read_bytes())
                navigator = next(doc for doc in source_map["documents"]
                                 if doc["destination"] == "atlas/tfqm/README.md")
                redirected = (atlas / "tfqm/README.md").read_bytes()
                navigator["destination_sha256"] = hashlib.sha256(redirected).hexdigest()
                map_path.write_text(json.dumps(source_map), encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "source map differs from its pinned blob"):
                    verify.verify_atlas()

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
