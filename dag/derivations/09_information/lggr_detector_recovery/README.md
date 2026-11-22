# LGGR detector claims recovered through the existing defect calculus

H1, H2a, H2b and H2c are a family of consequences of the existing DER-162 Boolean/count calculus. This package introduces no derivation node. All 15 published Lean source files in the import closure already exist byte-identically in Omega and remain unchanged.

| Source claim | Recovery and boundary |
|---|---|
| H1 | Apply the existing alignment and copied-validator results to the original delta definition, including constant-pass and constant-reject cases. Exercise the already imported P3 warning implementation; sample warnings are not an adequacy certificate. |
| H2a | Preserve the exact DetectorStructuralGuard premise. Its lrgrWitness field supplies the witness needed by DER-162 ngd_lt_failures_iff_lrgr. The other guard fields remain supplied propositions, not derived semantic facts. |
| H2b | Transport the original counts to DER-162 failures_eq_ngd_add_lrgr; reuse the published complementary pass/failure count proof to recover the exact Nat subtraction statement. |
| H2c | Specialize to all local products passing, show PGD and LRGR vanish, then apply the existing count partitions. Include the empty list as a count case; normalized rates still require a nonzero denominator. |

[DetectorRecovery.lean](../../../../lean4/DerivationSources/09_information/lggr_detector_recovery/DetectorRecovery.lean) compiles against the actual source types. The representation adapter is the only new bridge. The original H2a/H2b proofs are not used; the original sample_count_eq_global_pass_add_global_failure proof is reused explicitly. Seventeen theorem axiom reports are checked. The admitted policy is propext and Quot.sound; Classical.choice and sorryAx are rejected.

[Oracle.lean](../../../../lean4/DerivationSources/09_information/lggr_detector_recovery/Oracle.lean) evaluates the original source and canonical counts on every ordered sample of length zero through four (4,681 samples). Independent Rust contingency tables compare every output and exercise the existing P3 warning implementation on the same samples. Six deliberately broken proofs or transports must fail in actual Lean. The wrong-witness control checks the H2a proof wiring; it does not assert that the unchanged H2a proposition became false. Input hashes are literals in the receipt-bound Rust test, including the unchanged source closure and the exercised production Rust files.

These are conditional finite claims. No warning is promoted to a proof of protected distinctions, evaluator correctness, nontrivial interior cuts, deployment reliability, or a completed empirical protocol. No real exponential weighting is introduced. LGGR and its publications remain unchanged; retirement is disabled.

The source-bound replay at 4c424691b33e13a65bf9831438072739858edfa1 passed with one test run and no skips. [The standard receipt](../../integration/verification/evidence/gated_execution_receipts/test_lggr_detector_recovery.json), [proof output](execution/proof.txt), and [control diagnostics](execution/controls.json) preserve the execution evidence. The existing P3 detector regression additionally matched 657 source rows and nine actual cut variants.

[Validation](execution/validation.json): workspace build, required Fisher test compilation, the existing warning regression, 42 DAG/catalog/audit regressions, DAG validation and Atlas validation passed. No full workspace test execution or unrelated product gate is claimed.

[Integration review](integration.json) reconciles main 4516b9ef223865f53a085a0bf7090e4d2e1d2a22, retaining the merged B1/D1 and carrier packages. All detector replay inputs are unchanged. The combined workspace build, audit/catalog generation, 42 regressions, DAG validation and Atlas validation passed; only DER-162 evidence references differ from the integrated main DAG.
