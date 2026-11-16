# Gemini next batch

LGGR pin `067c9bc92b377fc3250ab7fe8bb667d47266181d`. Omega base `cf94669f1d6ac019bd984e549561d08acdf923de`.

This directory is the LGGR-side accounting for the batch. The proofs live in Omega Codex under `lean4/WitnessedDifference/LggrRecovery/Batch01/` and `dag/derivations/integration/lggr_recovery_batch_01/`. [Omega PR #239](https://github.com/dbccpage/omega_codex/pull/239) landed at [`5a07bfc38da3`](https://github.com/dbccpage/omega_codex/commit/5a07bfc38da31056efd5886d172de8897aa6fe40). [The landing receipt](omega_landing.json) records both Git blob IDs and the LF-normalized content digest.

The priority list is the 100 source records named in the batch plan. Equivalent statements share one proof. Absence from an older recovery-claim array is not treated as a missing proof.

Rows marked `open` are not counted as closed. Integer holonomy does not close the rational rows. Fixture theorems do not close the stronger general owners.

`accounting.json` beside this file copies the Omega queue classification, including one entry per source ID. The accounting preserves its pre-merge classifications. The Omega landing provides external evidence at the stated or fixture type. LGGR remote-import closure requires its own evidence. Full statements and theorem notes stay in the Omega family `claims.json` files. This file does not change LGGR proof-status fields and it does not publish an official remaining-obligation count over all 662 records.
