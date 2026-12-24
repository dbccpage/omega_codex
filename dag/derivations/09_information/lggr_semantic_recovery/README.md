# LGGR semantic recovery into existing Omega derivations

Source LGGR `ddaf6a6c0fda30783b1f1fec1a8f4bc32819254c`; Omega base `3cc9f8506745639cdca9cd4ab83eba1522485b3e`.

This work reduces duplicate mathematical development. It does not create a new DER node for every source claim. The canonical home of this first recovery is **DER-162**.

## Verified recovery: B1 and D1

The original arithmetic source leaf already exists, byte-identically, as `fm/lean/ProofChecks/WitnessedDifference/LggrIFiveTraceSource.lean`. No source copy or replacement implementation is needed.

[BooleanRecovery.lean](../../../../fm/lean/Derivations/Studies/N09Information/LggrSemanticRecovery/BooleanRecovery.lean) imports that exact source and DER-162. It proves the sole representation bridge: Boolean integer multiplication in the source equals the canonical conjunction-based local verdict. It then recovers the original B1 and D1 statements using **lggr_triple_delta** and **delta_trichotomy**, not the source proofs. Lean prints the resulting proof terms and verifies all four checked declarations without axioms. The explicit (true,true,false) counterexample establishes realizable premises.

The [Rust integration test](../../../../code/rust/checks/checks_g09/tests/test_lggr_semantic_recovery.rs) invokes Lake and Lean unconditionally; missing Lean is a failure, not a skipped pass. It compares the actual eight source/Omega evaluation rows with an independent signed contingency table and requires three false statements/translations to fail in Lean. [Source-bound evidence](recovery.json) and [execution](execution/final.txt) preserve the observed run.

These are two uses of one existing canonical derivation, with a checked translation, not two new independent results. The harness is a verification artifact; the canonical proofs remain in lean4. This does not claim that all LGGR records or all of Volume I have been recovered.

## Integrated verification

The [integration receipt](integration.json) records a fresh recovery run after merging Omega main `a9de2f454a691e732b8ec0d4d5dc609fd56de8e4`, the required Rust workspace build and Fisher test compilation, 42 repository regression tests, DAG validation and Atlas validation. The earlier failed catalog/audit-count attempts are retained, with their repairs distinguished from the final passes. The full Lake build and product gates are not triggered by this slice; no canonical Lean module, product source or toolchain changes.

## Reduction procedure for the complete LGGR DAG

For every source record, compare the mathematical statement, quantifiers, carriers, hypotheses, conclusion and axiom dependencies against current Omega. Classify it as exact reuse, a consequence of an existing result, a missing translation, missing substantive mathematics, unsupported/incorrect scope, or nonmathematical evidence.

Group applications under their canonical result. Add a derivation only when the missing mathematical content has been demonstrated; use a proved bridge when only representations differ. A theorem assumed as a hypothesis, an unsatisfiable premise, a name/string match, or a finite instance substituted for a universal claim does not establish recovery.

The next family is source I4/I5 and core C30: carrier mixing and strict pass gap already exist in DER-162, but their complete source structures and hypotheses need a checked transport. Core O01/C02, O02/C14/C22 and O04/C28 have separate strong candidates DER-11, DER-115, DER-219 and DER-164/201. Those are candidates until their adapters and checks pass.

Do not remove source records or their dependency edges until the destination recovery is remotely verified. Then replace independent LGGR derivation obligations with canonical Omega references, preserving the source claim and publication provenance outside the active derivation inventory. The published papers remain unchanged.

A complete foundation claim requires explicit recovery of the relevant content under declared admissions. Contextuality or a gluing obstruction alone is not recorded here as a derivation of all physical quantum mechanics.
