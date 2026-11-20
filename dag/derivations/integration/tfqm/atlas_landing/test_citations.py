"""Regression checks for the citations reviewed on Omega PR 431."""
import hashlib
import json
from pathlib import Path
import re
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
            for name in ("tfqm/original/README.md", "tfqm/source_map.json"):
                shutil.copyfile(verify.ATLAS / name, atlas / name)

            with patch.object(verify, "ATLAS", atlas):
                with self.assertRaisesRegex(ValueError, "reviewed Atlas digest differs: README.md"):
                    verify.verify_atlas()
                map_path = atlas / "tfqm/source_map.json"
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
        section = navigator.split("## Finite carriers to Born readout,", 1)[1].split("\n## ", 1)[0]
        companion_href, = re.findall(r"\[companion page\]\(([^)]+)\)", section)
        self.assertEqual(companion_href, "archive/finite_carriers_to_born/references.md")
        companion = verify.ATLAS / companion_href
        records = verify.ROOT / "dag/derivations/integration/tfqm/readout_and_dynamics_records.md"
        headings = set(re.findall(r"^### (\S+)$", records.read_text(encoding="utf-8"), re.MULTILINE))
        row_link = re.compile(r"^\| [^|\n]+ \| \[`([^`]+)`\]\(([^)#]+)#([^)]*)\)", re.MULTILINE)
        original = companion.with_name("references.tfqm-source.md").read_text(encoding="utf-8")
        expected = [claim for claim, _, _ in row_link.findall(original)]
        rows = row_link.findall(companion.read_text(encoding="utf-8"))
        self.assertEqual(len(set(expected)), 105)
        self.assertCountEqual([claim for claim, _, _ in rows], expected)
        for claim, target, fragment in rows:
            with self.subTest(claim=claim):
                self.assertEqual((companion.parent / target).resolve(), records)
                self.assertIn(claim, headings)
                self.assertEqual(fragment, claim.lower())


if __name__ == "__main__":
    unittest.main()
