# Next 3 available derivations — summary
AuthorityEffect: None. Research packets only. No DAG status changed (no node closed; committed-DAG refresh not invoked).
Access: derivation_dag.json (16.9MB) not downloaded, raw download not retried. Used dag/next_owed.md + dag/v2 sharded node JSON via connector.
Availability: see AVAILABILITY.md. Order rule main line first: OWE-200 (R2), OWE-08 (R6), OWE-350 (R6); all 11 readiness inputs verified DERIVED from v2 shards.
Each packet: derivation.md + standalone Lean core-only formalization + supplied author/coordinator receipts (Lean 4.35.0 exit 0 reported for all three; Python checks reported for OWE-08 and OWE-350). The reviewer independently reproduced finite counts, including the fork counterexample, but did not rerun Lean or Agda. See REVIEW.md.
Fences: atlas packets unobtained (tooling unavailable / 429 during OWE-200 & OWE-08 owner recovery — hard stop respected); Agda supplied not rechecked; all three nodes remain OPEN, residuals named per packet.
