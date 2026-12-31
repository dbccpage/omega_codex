#!/usr/bin/env python3
"""Disposable-PostgreSQL execution test for claims_map.sql.

Executes the FULL DDL (schema, composite FKs, CHECKs, triggers,
completeness views) plus antijoin_queries.sql against a throwaway
PostgreSQL instance and asserts the round-2 registration-integrity
defects are rejected/incomplete with explicit expected results:
empty unmapped group, conflicting current revisions, alternative
over-cardinality, cross-paper document provenance, blank reviewer,
reasonless unmapped carrier; and the composite-identity collision
pair ('a/b','c') / ('a','b/c') completing as two distinct targets.

Requires the optional `pgserver` + `psycopg` packages (bundled
PostgreSQL binaries, socket in a temp dir). Without them the test
SKIPS and PostgreSQL execution remains BLOCKED/unestablished --
SQLite parity (test_sql_parity.py) does not substitute. Never writes
to any production database: the instance is created under a
TemporaryDirectory and discarded.
"""

import re
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent

try:
    import pgserver
    import psycopg
    HAVE_PG = True
except ImportError:
    HAVE_PG = False


@unittest.skipUnless(HAVE_PG, "pgserver/psycopg unavailable: "
                              "PostgreSQL execution BLOCKED")
class TestPostgresExecution(unittest.TestCase):
    def test_full_ddl_and_round2_defects(self):
        with tempfile.TemporaryDirectory() as tmp:
            server = pgserver.get_server(str(Path(tmp) / "pgdata"))
            with psycopg.connect(server.get_uri(),
                                 autocommit=True) as conn:
                cur = conn.cursor()
                cur.execute("SELECT version()")
                version = cur.fetchone()[0]
                self.assertIn("PostgreSQL", version)
                cur.execute((HERE / "claims_map.sql").read_text(
                    encoding="utf-8"))
                cur.execute("SET search_path=claims_map_candidate,public")
                cur.execute(
                    "INSERT INTO paper_document VALUES "
                    "('docA','ANA-300','ledger','a/ledger.md',true,true,"
                    "'c1','b1'),"
                    "('docB','ANA-999','ledger','b/ledger.md',true,true,"
                    "'c1','b2')")
                # Cross-paper provenance: composite FK rejects both.
                with self.assertRaises(psycopg.errors.ForeignKeyViolation):
                    cur.execute(
                        "INSERT INTO ledger_projection VALUES "
                        "('ANA-300','docB','c1','b2',true)")
                cur.execute(
                    "INSERT INTO ledger_projection VALUES "
                    "('ANA-300','docA','c1','b1',true)")

                def entry(claim, rev, ordinal, doc="docA"):
                    cur.execute(
                        "INSERT INTO ledger_entry (paper_id,claim_id,"
                        "source_document_id,ledger_commit,"
                        "ledger_row_ordinal,claim_rev_id,ledger_blob,"
                        "statement,terms,status_local,paper_pointer,"
                        "row_digest) VALUES ('ANA-300',%s,%s,'c1',%s,%s,"
                        "'b1','s','t','OPEN','p','d')",
                        (claim, doc, ordinal, rev))

                with self.assertRaises(psycopg.errors.ForeignKeyViolation):
                    entry("CX", "r1", 1, doc="docB")
                entry("C1", "r1", 1)
                entry("C2", "r1", 1)
                entry("C2", "r2", 2)  # conflicting current revisions
                for claim in ("C3", "C4", "C5", "C6"):
                    entry(claim, "r1", 1)
                cur.execute(
                    "INSERT INTO dag_node (dag_version,node_id,locator) "
                    "VALUES ('v2','N1','x'),('v2','N2','x'),"
                    "('a/b','c','x'),('a','b/c','x')")

                def group(claim, alt, shape, rev, exp, reviewer="rev-1"):
                    cur.execute(
                        "INSERT INTO mapping_alternative VALUES "
                        "('ANA-300',%s,%s,%s,%s,%s,'accepted',%s,NULL)",
                        (claim, alt, shape, rev, exp, reviewer))

                def target(mid, claim, alt, ver, node, fid="partial",
                           reason=None):
                    cur.execute(
                        "INSERT INTO claim_dag_mapping VALUES "
                        "(%s,'ANA-300',%s,%s,%s,%s,%s,%s,NULL)",
                        (mid, claim, alt, ver, node, fid, reason))

                with self.assertRaises(psycopg.errors.CheckViolation):
                    group("C1", "gblank", "exact", "r1", 1,
                          reviewer="   ")
                group("C1", "g1", "unmapped", "r1", 0)  # empty unmapped
                group("C2", "g2", "exact", "r1", 1)
                target("m2", "C2", "g2", "v2", "N1", "exact")
                group("C3", "g3", "alternative", "r1", 1)
                target("m3a", "C3", "g3", "v2", "N1")
                target("m3b", "C3", "g3", "v2", "N2")  # over cardinality
                group("C4", "g4", "joint", "r1", 2)
                target("m4a", "C4", "g4", "a/b", "c")
                target("m4b", "C4", "g4", "a", "b/c")  # collision pair
                group("C5", "g5", "unmapped", "r1", 0)
                target("m5", "C5", "g5", None, None, None, "external")
                group("C6", "g6", "exact", "r1", 1)
                target("m6", "C6", "g6", "v2", "N1", "exact")
                group("C1", "g1b", "unmapped", "r1", 0)
                with self.assertRaises(psycopg.errors.RaiseException):
                    target("m1b", "C1", "g1b", None, None, None, None)

                rows = cur.execute(
                    "SELECT claim_id, alternative_id, present_targets,"
                    " carrier_rows, revision_current, is_complete"
                    " FROM registration_group_state").fetchall()
                complete = {(r[0], r[1]) for r in rows if r[5] == 1}
                self.assertEqual(
                    complete,
                    {("C4", "g4"), ("C5", "g5"), ("C6", "g6")})
                state = {(r[0], r[1]): r for r in rows}
                self.assertEqual(state[("C1", "g1")][3], 0)   # 0 carriers
                self.assertEqual(state[("C2", "g2")][4], 0)   # rev conflict
                self.assertEqual(state[("C4", "g4")][2], 2)   # pair distinct

                aq = (HERE / "antijoin_queries.sql").read_text(
                    encoding="utf-8")
                aq = aq.replace(":'paper'", "'ANA-300'")
                aq = aq.replace(":'dag_version'", "'v2'")
                aq = re.sub(r":'[^']*'", "'x'", aq)
                cur.execute(aq)  # must execute without error


if __name__ == "__main__":
    unittest.main()
