---
id: "DER-9104"
code: "LGGR-I-D4-CANCELLATION-RETAINS-POINTWISE-DEFECTS"
title: "LGGR I D4: cancellation retains nonzero pointwise defects"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.LggrICancellation"
lean_file: "fm/lean/ProofChecks/WitnessedDifference/LggrICancellation.lean"
receipt: "dag/derivations/09_information/der_9104/evidence/lean.json"
parents: ["OWE-01", "DER-162", "DER-365"]
children: []
rust_checks:
  - "code/rust/tests/spine/information.rs"
  - "code/rust/checks/checks_g09/tests/test_lggr_cancellation.rs"
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-9104: LGGR Volume I D4

## §1. Mathematical Statement

For the exact published ordered pair of verdict triples (true,true,false) and
(false,false,true), the defects global - left*right are -1 and +1. Their sum is
zero; neither defect is zero; the nonzero-defect count is two. Thus zero signed
residual does not imply pointwise evaluator gluing. Strictly positive unit
weights already give the counterexample, without relying on zero weights.

The four [theorem types](der_9104/evidence/theorem_types.txt) make the correspondence
explicit. source_delta_matches_omega identifies the published arithmetic with
Omega's delta for all Boolean inputs. source_fixture_matches_omega identifies
the exact ordered defects. D4_cancellation_not_pointwise_zero has the exact
published conclusion and projects it from DER-162's existing
EvaluatorGluingDefect.cancellation_countermodel. retained_defect_count projects
its EGD=2 conclusion. No replacement proof of the countermodel is introduced.
All four axiom dependency sets are empty, as recorded in the
[Lean receipt](der_9104/evidence/lean.json).

## §2. Source Custody and Remote Match

Source: LGGR revision 5a132051a6ca5f44eed0d3e72c964d524b04208f,
Volume I ledger D4, manuscript Section 4, 02_delta_partition.lean and the
root lggr_i_evaluated_path_kernels.lean declaration. The two cancellation
definitions are retained exactly. Their arithmetic is imported from the
byte-preserved source leaf already registered as DER-365.

The existing proof was checked against remote Omega main
0fe1da579f0bb67baf650fe6ee79447f995c61bc. Its source LF SHA-256 is
17084784861207dd2d35e67b30c81a6e3ac5f495bcb3bc757f2e71b71f31907e.
The [custody map](der_9104/evidence/source_custody.json) binds five exact source
files to the pinned LGGR revision, plus the active adapter and check inputs.

The published LGGR root Lean edition differs from the older Omega archive.
Its exact bytes are therefore preserved as an additional
[source edition](../../../lean4/DerivationSources/N09Information/Der9104/Evidence/Source/LggrIEvaluatedPathKernels.lean),
SHA-256 dfd2fe96d17f33468f41c93e45b6a882ecce40eee502ebb0e3b903c952aa5ad0.
The older Omega root remains unchanged at SHA-256
841a9395e143ce7d50f38458dc3f265634dab872a21915c3c6cfbf1029c83778.
Only D4 is registered by this slice; preserving the full root file does not
activate, import or certify its other declarations. No published paper or
historical archive file is overwritten.

## §3. Independent Rust and Actual Lean Comparison

Rust computes each Boolean defect independently and retains the ordered vector,
negative and positive counts, total nonzero count, signed count and weighted
residual separately. The weighted sum cannot decide pointwise agreement.
Canonical nonnegative rational weights are admitted; malformed weights,
negative weights and bounded i128 arithmetic overflow are refused.

The [comparison table](der_9104/evidence/comparison.tsv) covers all 8*8 ordered
pairs of Boolean triples and all 5*5 pairs of weights from {0,1/3,1,5/2,7}:
1600 cases. An actual [Lean oracle](../../../lean4/DerivationSources/N09Information/Der9104/Evidence/D4Oracle.lean) computes the
same fields using the existing Omega defect/count definitions and exact Rat
arithmetic. The test executes Lean and compares every row, rather than only
comparing two stored reports. Reversing observations reverses the pointwise
vector and preserves the aggregate fields.

Separate checks cover the unit-weight source fixture, unequal weights with
weighted residual 20/3 but signed count zero, empty and singleton lists,
zero-weight defects, aligned triples, malformed rationals and overflow.
Six false Lean variants reverse the defect sign, erase either source trace,
change the signed total, assert a zero pointwise defect, or erase the retained
count. The original compiles and all variants fail.

These finite tests supplement the exact formal counterexample; they do not
prove a claim for all rational weights, operational samples or frequencies.
The Rust checker is bounded arithmetic, while the Lean integers are unbounded.

## §4. Integration, Admissions and Limits

The dependency graph records the supplied Lean host OWE-01, existing proof
DER-162 and preserved arithmetic DER-365. There is no mathematical dependency
on D3, despite this PR being stacked on D3 PR #137 to retain the earlier
unmerged integration work. No global or local evaluators are inferred from
observations; their Boolean values are supplied. This is a formal failure of
an implication, not a test of semantic adequacy or a physical claim.

The paper, LGGR source and earlier Omega archive stay intact. Remote branch
verification is separate from main integration. No deletion is eligible, and
complete Volume I migration remains unverified.

## §5. Reproduce

~~~powershell
lake build WitnessedDifference.LggrICancellation
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.LggrICancellation --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test spine_information d4_ -- --include-ignored
$env:OMEGA_TEST_LEAN_MUTATIONS = '1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_lggr_cancellation -- --nocapture
~~~

[Validation](der_9104/evidence/validation.json) records the executed gates;
[author review](der_9104/evidence/author_review.md) records the scope review.
