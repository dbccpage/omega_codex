---
id: "DER-9105"
code: "LGGR-I-E1-EXACT-METRIC-DEFINITIONS-AND-DENOMINATORS"
title: "LGGR I E1: exact sample rates and kernel-error normalization"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.LggrIMetricDefinitions"
lean_file: "fm/lean/WitnessedDifference/LggrIMetricDefinitions.lean"
receipt: "dag/derivations/09_information/der_9105/evidence/lean.json"
parents: ["OWE-01", "DER-162", "DER-365", "TFQ-0617"]
children: []
rust_checks:
  - "code/rust/tests/spine/information.rs"
  - "code/rust/checks/checks_g09/tests/test_lggr_metric_definitions.rs"
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-9105: LGGR Volume I E1

## §1. Metric definitions and denominator rules

For a supplied nonempty list of Boolean triples (left,right,global), let N be
its length, L the count with left AND right true, G the global-pass count,
and NGD/PGD/ZDR the counts with defect global-left*right equal to -1/+1/0.
The exact rational definitions are LPR=L/N, GPR=G/N, mean defect=(G-L)/N,
unconditional NGD=NGD/N, PGD=PGD/N, ZDR=ZDR/N and EGD=(NGD+PGD)/N.
Conditional NGD is NGD/L when L is nonzero and is absent otherwise. Empty
samples are explicitly refused; an undefined rate is never replaced by zero.

The existing DER-162 partition, absolute-defect decomposition and signed-count
identity are reused to identify these definitions. In particular,
GPR-LPR=mean defect and EGD equals the mean absolute defect. The 27 complete
[theorem types](der_9105/evidence/theorem_types.txt) and their actual
[axiom receipt](der_9105/evidence/lean.json) are retained. Dependencies stay
within propext and Quot.sound; no Classical.choice, sorry or native_decide
is introduced.

For supplied rational direct and composed kernel masses a and b, RKE=|a-b|.
For supplied rational epsilon e, nRKE=|a-b|/(a+e) if a+e is nonzero; a zero
denominator produces an explicit absent/refused result. The exact decimal
default is 1/1000000000000. Thus nRKE(0,0,default)=0, while
nRKE(0,2,default)=2000000000000. With e=0 and a=0 normalization is undefined.
The raw scalar formula admits signed inputs, so negative denominators can
produce negative normalized values. The separate checked paper interface
requires nonnegative masses and epsilon, matching supplied mode tags, and
a nonzero denominator. Supported tags are action, proposal_cost_risk and hybrid.

The source MetricReport.rke alias is deprecated and means only the absolute
pass-rate gap |GPR-LPR|. It is not the weighted kernel discrepancy: two
unit-weight NGD traces have rate gap one and kernel RKE two. That distinction
has a direct Lean theorem and Rust checks.

## §2. Source custody and existing Omega derivations

The pinned LGGR revision is 5a132051a6ca5f44eed0d3e72c964d524b04208f.
The exact predicates, EvalTriple and classCount definitions from
02_delta_partition.lean are retained. A correspondence map identifies them
with Omega's evaluator triples, and E1_ngd_pgd_zdr_partition has the complete
published conclusion. It delegates to the current remote DER-162 proof,
rather than importing the source partition proof's Classical.choice dependency.
DER-365 supplies the byte-preserved source arithmetic.

Exact rational arithmetic reuses the constructive quotient Q/RawRat in
TFQ-0617, FiniteHermitianization. Its source and DER-162 were matched to remote
Omega main 0fe1da579f0bb67baf650fe6ee79447f995c61bc. The initial core Rat
implementation exposed a Classical.choice dependency in its arithmetic during
the census. Reusing the existing constructive quotient repaired that dependency;
no unsafe reducibility override or axiom allowance was used.

The [custody manifest](der_9105/evidence/source_custody.json) binds the five
published source files already preserved by earlier slices, the distinct older
Omega root edition, all checked inputs, and three exact LF-normalized text
excerpts from epk_core.py. Those excerpts retain the metric definitions,
scalar-error formula, and mode/weight definitions with source hash, anchors
and line bounds. They are source records only; no Python is executed or added
as a runtime. The full source remains accessible at its pinned LGGR revision.
Neither edition of the root Lean source nor the manuscript is overwritten.

## §3. Independent Rust and actual Lean execution

Rust classifies each Boolean contingency directly and calculates exact rational
rates independently of the Lean counters. Its bounded i128 arithmetic rejects
malformed/noncanonical rationals and overflow; Lean integers are unbounded.
Reordering observations preserves rates and counts. Duplicating a sample doubles
counts and preserves rates, including the distinction between absent conditional
NGD and a defined zero. Rust uses the existing D4 Triple data structure without
calling the D4 cancellation theorem or metric implementation.

The [fresh comparison](der_9105/evidence/comparison.tsv) contains all 4681 lists
of length zero through four over the eight Boolean triples (4680 nonempty plus
the empty refusal), and 245 scalar cases: both masses range over
{-2,-1/3,0,1/3,1,2,7} and epsilon over {-1,0,1/1000000000000,1/3,2}.
Each scalar case additionally checks all nine pairs of mode tags, giving 2205
mode/domain decisions. The actual [Lean oracle](../../../lean4/DerivationSources/N09Information/Der9105/Evidence/E1Oracle.lean)
computes the registered definitions and compares Q values directly with fresh
Rust rows. It checks every field, case identity/order, and the total 4926 rows.
The stored table must also agree with the fresh output.

Seven deliberately corrupted tables challenge the comparator: replacing absent
conditional NGD by zero, altering the rate gap, nRKE or denominator, accepting
all mode pairs, dropping a row, and changing row identity/order. Each is rejected
with the expected semantic diagnostic. Nine false Lean variants separately
change source PGD orientation, LPR numerator, EGD sum, conditional denominator,
RKE subtraction, nRKE denominator, zero guard, mode guard, or default epsilon.
The unmodified module compiles and all nine variants fail.

The six numerical tests and four custody/mutation tests are separate executed
checks. These finite comparisons supplement the general Lean definitions and
identities; they do not extend bounded Rust arithmetic to all rational inputs.

## §4. Admissions, integration and limits

The graph records OWE-01 (S0 Lean core host), DER-162 (existing evaluator
identities), DER-365 (retained arithmetic) and TFQ-0617 (constructive rational
quotient). Samples, Boolean verdicts and kernel masses are supplied. Matching
mode tags do not establish that masses were generated by the claimed weighting
rule. The checked wrapper's nonnegative-domain and mode requirements are an
explicit added admission interface; the source scalar helper did not enforce them.
Zero-denominator refusal makes a partial formula explicit; it is not a claim
that the Python helper returned an Option. Exact decimal epsilon arithmetic
is not a binary64 emulation, nor a reconstruction of exponential weights.

Exponential realization, operational corpus/evaluator adequacy, empirical
frequencies and complete publication migration remain separate. This PR is
stacked on D4 PR #138 to retain earlier unmerged work; D4 is not a mathematical
premise. The separate E1 S3/S4 integration receipts preserve every earlier
receipt. This is theoretical maintenance, with no physical hardware testing.
Remote branch verification is separate from main integration; no LGGR deletion
is eligible and the published paper is unchanged.

## §5. Reproduce

~~~powershell
lake build WitnessedDifference.LggrIMetricDefinitions
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.LggrIMetricDefinitions --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test spine_information e1_ -- --include-ignored
$env:OMEGA_TEST_LEAN_MUTATIONS = '1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_lggr_metric_definitions -- --nocapture
~~~

[Validation](der_9105/evidence/validation.json) records the actual gates;
[numerical execution](der_9105/evidence/numerical_execution.json) and
[author review](der_9105/evidence/author_review.md) record their scope.
