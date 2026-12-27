"""Regression tests for the metadata-only research partition audit."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import audit_coverage


class SupportCitationTests(unittest.TestCase):
    def test_directory_with_matching_tree_hash_is_rejected(self):
        project = "research/_scaffold"
        readme = project + "/README.md"
        directory = project + "/new_tree_templates"
        # Pinned Git entries, reduced to the paths needed for this partition.
        genesis = {
            "research": {"type": "tree", "sha": "575be1c49d10525bedebdce56c498d4d46b9c334"},
            project: {"type": "tree", "sha": "409f09304f5c90c93f060493a284bb0b239a2d5a"},
            readme: {"type": "blob", "sha": "fdc9980527cb5dbac0a1189c23ef8555b2b8174e"},
            directory: {"type": "tree", "sha": "1ce7cee79c05513dfe46b6a2c11a0bf7bd3ae85c"},
        }
        revision = "f7bc4af97ed616c9f03c791dc038ae65146bd9ff"
        ledger = {"research_support_review": "support.json", "repositories": {"19L57G1": revision}}
        citation = {
            "directory": project, "git_tree": genesis[project]["sha"], "files": 1,
            "dag": ["DER-05"], "finding": "Research template", "disposition": "workflow",
            "source": readme, "git_blob": genesis[readme]["sha"],
            "line": 1, "anchor": "# research/_scaffold",
        }
        support = {
            "story": "S6.4", "source_revision": revision, "research_tree": genesis["research"]["sha"],
            "projects": [citation], "root_files": [], "tracked_files": 1, "lean_files": 0,
        }
        with TemporaryDirectory() as tmp, patch.object(audit_coverage, "HERE", Path(tmp)):
            register = Path(tmp) / "support.json"
            register.write_text(json.dumps(support), encoding="utf-8")
            audit_coverage.audit_research_partition(ledger, genesis, set(), None, {"DER-05"})

            citation.update(source=directory, git_blob=genesis[directory]["sha"])
            register.write_text(json.dumps(support), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, directory):
                audit_coverage.audit_research_partition(ledger, genesis, set(), None, {"DER-05"})


if __name__ == "__main__":
    unittest.main()
