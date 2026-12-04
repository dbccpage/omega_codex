"""The public trial snapshot alone must never register a private PFP-F run."""
from contextlib import closing, nullcontext
import copy
from pathlib import Path
import unittest
from unittest.mock import patch

import register
from dag.derivations.integration.grade5_directed_search.coordinator.state import open_db


class RegistrationReplay(unittest.TestCase):
    def assert_no_bindings(self, db):
        for table in ("inputs", "receipts"):
            self.assertEqual(db.execute(f"SELECT COUNT(*) FROM {table}").fetchone()[0], 0)

    def test_absent_private_attempts_rollback_earlier_jobs(self):
        with closing(open_db(":memory:", "test")) as db:
            with patch.object(register, "authoritative_db", return_value=nullcontext(db)):
                with self.assertRaisesRegex(ValueError, "incomplete acquisition"):
                    register.register(Path("unused"))
            self.assert_no_bindings(db)

    def test_four_arm_hash_mismatch_rolls_back(self):
        arms = copy.deepcopy(register.pilot.load_json(register.HERE / "trial.json"))
        arms[-1]["response_sha256"] = "0" * 64
        with closing(open_db(":memory:", "test")) as db:
            with patch.object(register, "authoritative_db", return_value=nullcontext(db)), \
                 patch.object(register, "private_record", side_effect=arms) as replay:
                with self.assertRaisesRegex(ValueError, "differs from the registration artifact"):
                    register.register(Path("unused"))
                self.assertEqual(replay.call_count, 4)
                self.assertTrue(all(call.args[0] is db for call in replay.call_args_list))
            self.assert_no_bindings(db)


if __name__ == "__main__":
    unittest.main()
