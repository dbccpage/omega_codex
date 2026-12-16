# CAND-01 · Issuance and carried retry

Queued for the second institutional-model promotion. The reviewed experiment source is [submitted institutional Lean source](../../../../../experiments/007_institutional_darkening/receipts/promotion/submitted_sources.zip).

| Claim | Declaration and terms |
|---|---|
| IDA-O02, O07 | `blind_retry_operational_theorem` executes Cut 2 review, handoff and Cut 3 review. On M the first attempt spends one read and gets write denial, then the carried retry appends to give [false,true]. On R both attempts agree on [false]. Both carried traces cost one total read. Erasure gives budget exhaustion on both cases and equal handed-off desk states. |
| IDA-O03 | `pre_retry_handoff_branch_and_leaked_note_separation` distinguishes M and R when the first denial/agreement note is available. The retry fixture isolates that note. |
| IDA-O11 | `blind_append_receipt_sound` fixes qB, a delivered ticket, honest work for the actual case, initial [false], matching archive row and protected root. Cut, credit, grant, port, carried packet, read count and carry-on-denial flag are parameters. Append implies a true qB answer, a writer grant and final [false,true]. |
| IDA-O08 | `longitudinal_auditor_transcript_indistinguishable` gives equal recorded transcripts for carried and erased M **before final review**, then different final books. The erased M/R outcomes agree even after final review. |
| IDA-S01 | `minted_sealed_token_verifies_and_recovers_qB` and `forged_sealed_token_rejected_by_mac_or_root` give finite mint/verify and acceptance-implies-field-consistency results relative to the supplied key and pinned digest. |

The procedure receives an archive row containing the band and raw roots 22 and 33 for M and R. Equal desk states establish the fixed procedure's trace. An all-policy blindness theorem would require a complete participant-observation interface, including which validation queries are available and what each costs. The arithmetic tag checks the token's supplied cut, with no independently expected cut. Cryptographic unforgeability, freshness, sealed-token composition with the Lean retry, and Lean–Rust refinement remain open. [Canonical ledger](../../../../../experiments/007_institutional_darkening/paper_claim_ledger.md)

The table used by the retry has `tabOfBand L = true`, `tabOfBand M = true`, and `tabOfBand R = false`.
