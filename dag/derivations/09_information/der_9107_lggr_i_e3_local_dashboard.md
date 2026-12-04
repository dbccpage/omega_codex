---
id: "DER-9107"
code: "LGGR-I-E3-EXACT-LOCAL-DASHBOARD-COUNTERMODEL"
title: "LGGR I E3: local-pass count does not determine global, NGD or signed counts"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.LggrILocalDashboard"
lean_file: "fm/lean/WitnessedDifference/LggrILocalDashboard.lean"
receipt: "dag/derivations/09_information/der_9107/evidence/lean.json"
parents: ["OWE-01", "DER-162", "DER-9105", "DER-9106"]
children: []
rust_checks:
  - "code/rust/tests/spine/information.rs"
  - "code/rust/checks/checks_g09/tests/test_lggr_local_dashboard.rs"
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-9107: LGGR Volume I E3

## §1. Exact witness and complete statement

The published samples are the singleton lists [(true,true,true)] and
[(true,true,false)], in that order. Both have length one and local-pass count
one. Their global-pass counts are one and zero; NGD counts are zero and one;
signed defect sums are zero and minus one. E3 retains all five conjuncts:
equal local count, equal length, unequal global count, unequal NGD count,
and unequal signed sum. Neither the fixtures nor the conclusion are weakened.

The three no_local_count_*_reader theorems express the non-determination
consequence: no function of the local-pass count alone reproduces global count,
NGD count, or signed sum on every list of supplied Boolean triples. The exact
source pair refutes each such reader. This does not say every local-count
collision separates every output. For example, two locally red singleton
triples can differ globally while both NGD counts stay zero.

## §2. Proof reuse and current Omega correspondence

The two fixture definitions and three proof declarations from
07_dashboard_insufficiency.lean are retained verbatim after LF normalization,
under the already matched E1/E2 definitions. The complete published root E3
declaration, including its delegation to
same_local_pass_count_different_global_ngd_and_delta, is also retained unchanged.
The [custody test](../../../code/rust/checks/checks_g09/tests/test_lggr_local_dashboard.rs)
compares both complete blocks, including proof terms and all conjuncts.

Current remote DER-162 uses sampleA=[TTT,TTF] and sampleB=[TTT,TTT], and its
local-dashboard theorem states equal length/local count and unequal global
count. The common_passing_prefix_correspondence theorem identifies these
lists with the source singleton lists after adding the common TTT prefix.
global_count_separation_from_omega then reuses that existing remote proof,
with the source pair's order made explicit. The source NGD and signed-sum
conclusions are retained from the complete published proof; they are not
inferred from a theorem that omitted them. E1's NGD adapter and E2's counter/
sum adapters transport all five conjuncts to Omega's definitions.

The [eleven full types](der_9107/evidence/theorem_types.txt) and
[axiom receipt](der_9107/evidence/lean.json) are included. Ten theorem axiom
sets are empty, including the copied source proofs and root declaration.
omega_complete_source_fixture uses only propext; the module's allowed axiom
budget is restricted to propext. No Classical.choice, sorry or native_decide
is introduced. These are current elaborations of retained proof terms, not
claims that old compiled proof artifacts had the same dependency census.

Omega main was checked at 0fe1da579f0bb67baf650fe6ee79447f995c61bc;
EvaluatorGluingDefect.lean matches LF SHA-256
17084784861207dd2d35e67b30c81a6e3ac5f495bcb3bc757f2e71b71f31907e.
The E1/E2 bridges and reused Rust implementation are pinned to parent PR #140
commit 36dbcb149c8b8f44c459ae62cfd66bd9d30df390. These PRs remain unmerged.
Seven exact source files from LGGR revision
5a132051a6ca5f44eed0d3e72c964d524b04208f, plus the distinct older Omega root
edition, remain preserved and bound by the [manifest](der_9107/evidence/source_custody.json).
No source publication file is overwritten.

## §3. Rust and actual Lean execution

Rust reuses E2's independently scanned local/global counts and separately
folded pointwise signed sum. NGD is counted in a separate scan. The dashboard
report retains size and all four output values; its comparison retains all
five Boolean conditions, with a full witness requiring every condition.
Empty inputs are valid count samples. The bounded i128 count/sum implementation
uses checked operations; no rational or weighted metric is introduced here.

The [comparison table](der_9107/evidence/comparison.tsv) covers all 73*73=5329
ordered pairs of lists of length zero through two over eight Boolean triples.
The actual [Lean oracle](../../../lean4/DerivationSources/N09Information/Der9107/Evidence/E3Oracle.lean) checks the source and
Omega counts and signed sums against fresh Rust output, every individual
condition, each pair identity/order, and complete row coverage. It also checks
the actual registered singleton and current Omega fixture identities. The
committed table must equal the fresh table.

Seven corrupted tables alter local count, global count, NGD, signed sum, or
the five-condition vector, omit a row, or change pair identity/order. Each
fails with the expected diagnostic. Eight false Lean variants erase either
source verdict, deny the local-count collision, erase global/NGD/signed
separation, substitute the wrong Omega prefix fixture, or falsely deny the
local count's own identity reader. The original compiles; all variants fail.
Separate Rust cases cover partial collisions, unequal sizes/local counts,
empty/identical inputs, reversal and duplicated occurrences. Four numerical
and four custody/mutation tests pass. These finite checks supplement the
formal source witness and quantified no-reader consequences.

## §4. Dependencies and boundaries

The DAG records OWE-01 for the Lean host, DER-162 for current Omega proof reuse,
DER-9105 for source/class/NGD correspondence and DER-9106 for counter/sum
correspondence and the independent Rust implementation. E2 PR #140 is the
stacked base. The proof concerns supplied Boolean verdicts, not the adequacy
of a real evaluator or the frequency of an organisational failure. It does
not establish a weighted kernel result or complete publication migration.

Separate E3 S3/S4 regression receipts retain all earlier evidence unchanged.
There is no physical hardware test. Remote branch verification is separate
from main integration. The published paper remains unchanged, and no LGGR
deletion is eligible.

## §5. Reproduce

~~~powershell
lake build WitnessedDifference.LggrILocalDashboard
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.LggrILocalDashboard --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test spine_information e3_ -- --include-ignored
$env:OMEGA_TEST_LEAN_MUTATIONS = '1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_lggr_local_dashboard -- --nocapture
~~~

[Validation](der_9107/evidence/validation.json),
[numerical execution](der_9107/evidence/numerical_execution.json) and
[author review](der_9107/evidence/author_review.md) record actual checks and limits.
