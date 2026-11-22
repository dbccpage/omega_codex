# C02 recovered through the existing constructive finite decoder

LGGR C02 says a supplied finite table either decodes consistently on every occupied report or contains an explicit colliding pair, exclusively. Its LGGR record cites a classical pair-level alternative and a Rust census of 216 tables; it does not claim a general constructive finite-table Lean proof there. Omega already supplies the required constructive decoder in DER-11. This package connects that proof to the precise occupied-image statement, adding no DAG node or edge.

## Exact recovery and admissions

[DecoderRecovery.lean](../../../../lean4/DerivationSources/09_information/lggr_finite_decoder_recovery/DecoderRecovery.lean) applies existing fiber_const_implies_decodeFin_exact, rt10_decodeFin_off_image_eq_default and decode_implies_fiber_const. It instantiates the result type with Option B and the fallback with None. Consequently, the decoder returns some (q x) at every observed report and returns None exactly outside the report image. This avoids assuming an inhabited B, including the empty table/output case. The second theorem excludes simultaneous exact decoding and collision.

Both statements are axiom-free. Admissions are Lean core, a supplied finite list, fixed report/query functions and decidable equality on reports and answers. The collision branch is an existential proposition; this is not a proof that a particular Rust witness-extraction algorithm is correct on all inputs. No original classical proof is used and no report-decoding principle is re-derived.

## Executed correspondence

[The Rust test](../../../../code/rust/checks/checks_g05/tests/test_lggr_finite_decoder_recovery.rs) builds RetentionAndRefusal, compiles both recovery statements, audits their actual axiom reports, and executes [the Lean decoder oracle](../../../../lean4/DerivationSources/09_information/lggr_finite_decoder_recovery/Oracle.lean). It compiles the existing collision adapter and preserved original Rust descent code directly, rather than introducing another engine. Literal hashes bind the proof, oracle, canonical files, toolchain, original source and runtime adapter.

For every table of length zero through five over three reports and two answers, it checks the original order, reversal and duplicated list: 27,993 table variants. Of these, 6,573 decode and 21,420 collide. The test compares exact decoder keys and values, verifies every returned collision, and compares 26,292 occupied/absent-report lookups with Lean. There are four query reports; the fourth is always absent, and other absent reports vary with the table. Four false statement controls (wrong on-image value, reversed support, discarded collision branch and reversed exclusivity) must fail in actual Lean without import or syntax errors.

The test is gated by OMEGA_TEST_LEAN_MUTATIONS=1 because it requires native Lean. A normal ungated Cargo pass is not evidence of this recovery. Successful executions are preserved in [the replay](execution/first-replay.txt), [proof output](execution/proof.txt) and [control diagnostics](execution/controls.json).

[Recovery metadata](recovery.json) preserves the full LGGR source record and refers to the source custody package from PR #203. This branch depends on #203 and is independent of #202. Original parser/CLI interfaces and all other claims in the copied source modules remain outside this claim's completion. The registered test covers C02's decoder correspondence, not every unrelated RT-05/RT-10 obligation in DER-11. No published paper or LGGR file is changed or deleted.

The standard source-bound replay at b880fe0ea6caa261429d3edfaa4d5919be3eb1e8 passed one test with zero skips: [execution receipt](../../integration/verification/evidence/gated_execution_receipts/test_lggr_finite_decoder_recovery.json). This receipt records native Lean execution with the gate enabled.

The generated tripartite audit now labels DER-11 PERFECTED because its documented presence/receipt facets pass. That classification explicitly does not certify correspondence across every theorem and test. This C02 receipt must not be used to close the separate RT-05 global-congruence or other uncovered obligations.

[Validation](execution/validation.json) records the required workspace build, Fisher test compilation, DAG/Atlas checks and 42 passing graph/catalog regressions. The first regression run caught an accidental DER-805 baseline identifier edit; that failed log is preserved, the identifier was restored, and the full 42-test selection passed. No proof or runtime input changed during that repair.
