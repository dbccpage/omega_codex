---
id: "DER-9106"
code: "LGGR-I-E2-SIGNED-COUNT-GAP-CORRESPONDENCE"
title: "LGGR I E2: pass-count gap equals the signed defect sum"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.LggrICountGap"
lean_file: "fm/lean/WitnessedDifference/LggrICountGap.lean"
receipt: "dag/derivations/09_information/der_9106/evidence/lean.json"
parents: ["OWE-01", "DER-162", "DER-9105"]
children: []
rust_checks:
  - "code/rust/tests/spine/information.rs"
  - "code/rust/checks/checks_g09/tests/test_lggr_count_gap.rs"
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-9106: LGGR Volume I E2

## §1. Complete source claim

For every finite list of Boolean triples (left,right,global), local pass means
left AND right. Let L and G count local and global passes, and let each integer
defect be indicator(global)-indicator(left)*indicator(right). Then

~~~text
(Int) G - (Int) L = sum of pointwise integer defects.
~~~

The statement includes the empty list, where all three quantities are zero.
It retains negative results: two local-green/global-red occurrences have L=2,
G=0 and defect sum -2. Natural-number subtraction would erase that result.
Repeated occurrences are counted with their multiplicity. No division or N>0
premise is needed for this count identity; normalized rates remain in E1.

## §2. Existing proof and exact source correspondence

The [Lean module](../../../lean4/WitnessedDifference/LggrICountGap.lean) retains
isLocalGreenTriple, isGlobalGreenTriple, localPassCount, globalPassCount and
deltaSum exactly from the published 07_dashboard_insufficiency.lean. The source
triple, Boolean arithmetic, class counter and source-to-Omega map are already
retained by DER-365 and E1/DER-9105. Three pointwise correspondence theorems
identify the local verdict, global verdict and defect. Two count adapters reuse
E1's source_class_count; a map-sum adapter identifies deltaSum with Omega's
recursive sumDelta. These are definition bridges, not a second proof of the
count identity.

E2_count_gap_eq_delta_sum has the entire published conclusion and delegates
to DER-162's existing global_minus_local_eq_sumDelta after these rewrites.
The current remote proof source was matched against Omega main
0fe1da579f0bb67baf650fe6ee79447f995c61bc, with LF SHA-256
17084784861207dd2d35e67b30c81a6e3ac5f495bcb3bc757f2e71b71f31907e.
The E1 adapter is separately pinned to PR #139 commit
76c49ef39d09ffdf19b6781aa282a9609e559b02 and remains unmerged.

The nine complete [theorem types](der_9106/evidence/theorem_types.txt) and
[axiom receipt](der_9106/evidence/lean.json) are included. Eight adapter/boundary
theorems have empty axiom sets; E2 inherits only propext and Quot.sound from
the existing proof. No Classical.choice, sorry or native_decide is introduced.

The [custody manifest](der_9106/evidence/source_custody.json) binds seven exact
source files from LGGR revision 5a132051a6ca5f44eed0d3e72c964d524b04208f,
including the manuscript, ledger, published root edition, source arithmetic,
partition definitions, dashboard counters and signed-defect proof. All seven
are already preserved in Omega. The distinct older Omega root edition remains
separate and unchanged. The test checks the copied definitions and full E2
statement, not only matching theorem names. No published file is overwritten.

## §3. Independent Rust and actual Lean checks

Rust counts local and global passes in separate scans. A separate per-trace
calculation constructs the ordered integer defect vector and folds its sum;
the sum is not computed from the aggregate gap. Signed arithmetic uses i128
with checked conversions/addition/subtraction. Boolean input types admit no
third verdict value. These machine computations are finite checks; the Lean
list theorem has no sample-length bound and uses unbounded integers.

The [table](der_9106/evidence/comparison.tsv) covers all 37449 lists of length
zero through five over the eight Boolean triples. For every row, the actual
[Lean oracle](../../../lean4/DerivationSources/N09Information/Der9106/Evidence/E2Oracle.lean) evaluates both the retained source
and current Omega counters and sums, then compares them with fresh independent
Rust output. It checks local count, global count, integer gap, defect sum,
every ordered pointwise defect, sample identity/order and total row coverage.
The fresh table must also equal the committed table.

Seven corrupted tables independently alter local count, global count, gap,
sum, or pointwise defects, omit a row, or change row identity/order. Each is
rejected at the expected semantic boundary. Eight false Lean variants change
local conjunction to disjunction, complement the global verdict, swap either
count predicate, reverse the signed defect, omit the first occurrence, add
the counts in the conclusion, or erase the negative boundary. The original
compiles and all eight variants fail. Additional Rust checks exercise empty,
negative, positive and cancelling cases, reversal, duplication and concatenation.

## §4. Scope and integration

The graph records the supplied Lean host OWE-01, existing count identity
DER-162 and existing source-count bridge DER-9105. The E1 module's rational
metrics and denominator rules are not mathematical premises of E2. Rust
reuses D4's Triple data type, not its cancellation computation.

The verdicts are inputs. This identity neither infers global success from
local success nor establishes that a chosen evaluator measures its intended
subject. It is not a weighted kernel identity, empirical frequency estimate,
physical claim or complete publication migration. E1 PR #139 is both the
stacked Git dependency and the source-adapter dependency. Separate E2 S3/S4
regression receipts retain all earlier evidence without alteration. No
physical hardware is tested. Remote branch verification is separate from
main integration; no LGGR deletion is eligible.

## §5. Reproduce

~~~powershell
lake build WitnessedDifference.LggrICountGap
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.LggrICountGap --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test spine_information e2_ -- --include-ignored
$env:OMEGA_TEST_LEAN_MUTATIONS = '1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_lggr_count_gap -- --nocapture
~~~

[Validation](der_9106/evidence/validation.json),
[numerical execution](der_9106/evidence/numerical_execution.json) and
[author review](der_9106/evidence/author_review.md) record actual checks and limits.
