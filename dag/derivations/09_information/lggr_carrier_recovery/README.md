# LGGR carrier-family recovery through existing Omega results

Eight Volume I claim records are recovered together: I1, I2, I3, I4, I5, I6, I7a and I7b. This is a source-to-canonical verification package, not eight new derivations. No canonical kernel or source proof is copied. The three original source files already exist byte-identically in the Omega archive and are compiled directly, without editing them.

| Claims | Actual dependency of the recovered proof |
|---|---|
| I1: a colliding target forces a verdict error | DER-153, FiberMinimaxAcceptor.verdict_ceiling_comp; wrap its disjunction as the source existential. |
| I2: bounded evaluators cannot distinguish collided records | Admitted Lean core equality congruence, congrArg. |
| I3: local product is constant on a joint-carrier fiber | Equality congruence applied to the two projected local verdicts and their product. |
| I4/I5: green mixed fibers force a negative defect and a strict pass gap | DER-162, green_mixed_forces_negative_defect and green_mixed_strict_pass_gap. |
| I6: post-composition cannot separate a collision | Admitted Lean core equality congruence, congrArg. |
| I7a: the diagnostic pair descends when the global verdict is invariant | DER-05, unaryFactor and unaryFactor_mk on the source's actual setoid. |
| I7b: a mixed global verdict cannot descend to the packet quotient | DER-05, unary_no_factor_of_witness on that same setoid. |

[CarrierRecovery.lean](../../../../lean4/DerivationSources/09_information/lggr_carrier_recovery/CarrierRecovery.lean) uses the original PaperAE004 types and definitions. Its two composed-record maps are inverse by reflexivity. It checks the Boolean-to-integer, local-product and defect translations, then applies the canonical results. The eight recovery proofs do not call the original source theorems. Of thirteen audited declarations, twelve are axiom-free; I7b uses Quot.sound. In particular, I1 avoids the Classical.choice dependency of the published proof while preserving its statement.

The [Rust test](../../../../code/rust/checks/checks_g09/tests/test_lggr_carrier_recovery.rs) invokes actual Lean, compiles all three unchanged source files and the existing canonical modules, and audits the resulting proof terms/axioms. [Oracle.lean](../../../../lean4/DerivationSources/09_information/lggr_carrier_recovery/Oracle.lean) evaluates the original and canonical definitions and the constructed quotient factors. Independent Rust bit tables compare 65,536 composed-pair rows, 256 verdict-ceiling rows and 16,384 quotient-factor rows in exact order. Missing-carrier, missing-green and missing-mixing countermodels ensure the hypotheses do real work. Nine false theorem or translation controls must fail in Lean; missing modules or identifiers do not count as successful rejection.

[recovery.json](recovery.json) binds source records, published source bytes and the checked inputs. Literal input hashes in the receipt-bound Rust test ensure that changing the proof, oracle, toolchain or published source cannot be hidden by updating a separate manifest. The compiled source package contains additional theorems; importing it does not certify their recovery. The eight claims retain their supplied carrier maps, verdict maps and conditions. I5 is the finite pass-count inequality, not a real exponential weighted-mass theorem. No empirical adequacy, physical interpretation, general carrier-count theorem or full Volume I recovery follows.

LGGR remains unchanged. Retirement is disabled until remote integration and complete provenance/dependency recovery are verified.

Final replay at ae7d1cf309bd45957ee571206771ca725ace934a passed with the literal input pins. The [standard receipt](../../integration/verification/evidence/gated_execution_receipts/test_lggr_carrier_recovery.json), [actual proof output](execution/pinned-proof.txt), [rejected-control diagnostics](execution/pinned-controls.json), and [validation record](execution/validation.json) preserve the evidence. The workspace build, required Fisher test compilation, 42 DAG/catalog/audit regressions, DAG validation and Atlas validation passed. Full workspace test execution and unrelated product gates were not run. Earlier failed receipts remain historical records.
