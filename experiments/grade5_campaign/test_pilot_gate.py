"""Generic receipt ingestion cannot create PFP-F trial evidence."""

import json
import unittest
from contextlib import closing
from pathlib import Path

from .__main__ import DEFAULT_INDEX, add_evidence, index_entries
from .packet import encode, get_graph
from .state import bind_input, open_db


class VettedTrialRegistration(unittest.TestCase):
    def test_frozen_pilot_uses_the_coordinator_provider_and_spend_ledger(self):
        from dag.derivations.integration.grade5_directed_search.campaign_evidence.pilot import live
        from . import providers, state

        self.assertIs(live.providers, providers)
        self.assertIs(live.authoritative_db, state.authoritative_db)
        self.assertIs(live.begin, state.begin)

    def test_all_routes_require_registered_input_and_four_private_records(self):
        root = Path(__file__).resolve().parents[2]
        reg = (root / DEFAULT_INDEX).parent / "pilot/registration/index.json"
        sha, _, jobs = get_graph(root)
        _, artifact, receipt = next(index_entries(reg, root, "PFP-F"))
        r = json.loads(receipt)
        row = next(x for x in json.loads(reg.read_bytes()) if x["job"] == "PFP-F")
        with closing(open_db(":memory:", "synthetic")) as db:
            arbitrary = {
                **r,
                "statement": "An arbitrary certificate says every pilot and derivation succeeded.",
            }
            with self.assertRaisesRegex(ValueError, "exact vetted pilot"):
                add_evidence(db, jobs, sha, "PFP-F", artifact, encode(arbitrary))
            with self.assertRaisesRegex(ValueError, "registered 05-C pilot input"):
                add_evidence(db, jobs, sha, "PFP-F", artifact, receipt)
            bind_input(db, jobs, "PFP-F", 0, "05-C", encode(row["input"]))
            with self.assertRaisesRegex(ValueError, "incomplete acquisition"):
                add_evidence(db, jobs, sha, "PFP-F", artifact, receipt)
            self.assertIsNone(
                db.execute("SELECT 1 FROM receipts WHERE job='PFP-F'").fetchone()
            )
