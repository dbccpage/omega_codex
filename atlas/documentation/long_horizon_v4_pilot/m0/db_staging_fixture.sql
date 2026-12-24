-- Migration-derived staging fixture (synthetic, NOT live data, NOT staging parity).
-- Derived only from schema names in v4 §2/Appendix A; run in isolated test DB only.
-- Purpose: prove inspection SQL shape + relocation/registration antijoin mechanics.
BEGIN;
CREATE SCHEMA IF NOT EXISTS m0_fixture;
CREATE TABLE m0_fixture.path_migration(
  old_path text, new_path text, old_commit text, new_commit text,
  old_blob_sha text, new_blob_sha text,
  status text CHECK (status IN ('RELOCATED','REWRITTEN','UNCHANGED','DELETED','AMBIGUOUS')),
  source_identity text, artifact_role text, handling text,
  PRIMARY KEY (old_path, old_commit, new_path));
CREATE TABLE m0_fixture.asserted_unit(unit_id text PRIMARY KEY, paper_rev_id text, span_anchor text);
CREATE TABLE m0_fixture.accepted_exact_link(unit_id text, claim_id text, claim_rev_id text);
CREATE TABLE m0_fixture.release_claim(release_id text, claim_id text, claim_rev_id text);
INSERT INTO m0_fixture.path_migration VALUES
 ('atlas/papers/ANA-666-ONE-AND-ALEPH/paper.md','atlas/ANA-000-ONE-ALEPH/paper.md',
  'a70bfa184726634e294ed3a2ff7bd50969f30eea','35f96c06c7cbf825f10268437195fbb3448cf0f4',
  NULL,'f37c1e8b6b11','REWRITTEN','ANA-666 historical identity','manuscript',
  'historical citation keeps old path+commit; active refs re-anchor; byte identity NOT claimed');
INSERT INTO m0_fixture.asserted_unit VALUES ('u1','p1','s1'),('u2','p1','s2'),('u3','p1','s3');
INSERT INTO m0_fixture.accepted_exact_link VALUES ('u1','c1','r1');
INSERT INTO m0_fixture.release_claim VALUES ('rel1','c1','r1');
-- Expected: u2,u3 (two unmapped witnesses preserved, §3 antijoin on unit key)
SELECT u.unit_id FROM m0_fixture.asserted_unit u WHERE u.paper_rev_id='p1'
 AND NOT EXISTS (SELECT 1 FROM m0_fixture.accepted_exact_link l
   JOIN m0_fixture.release_claim m ON m.claim_id=l.claim_id AND m.claim_rev_id=l.claim_rev_id
   WHERE l.unit_id=u.unit_id AND m.release_id='rel1') ORDER BY 1;
ROLLBACK; -- fixture is disposable; remove ROLLBACK only in isolated test DB
