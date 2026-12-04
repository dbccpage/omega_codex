---
id: "DER-9102"
code: "LGGR-I-D2-WEIGHTED-EVALUATOR-RESIDUAL"
title: "LGGR I D2: defect-corrected kernel identity on independent finite corpora"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.LggrIEvaluatorResidual"
lean_file: "fm/lean/WitnessedDifference/LggrIEvaluatorResidual.lean"
receipt: "dag/derivations/09_information/der_9102/evidence/lean.json"
parents: ["OWE-01", "OWE-118", "DER-9101", "DER-344", "DER-162"]
children: []
rust_checks:
  - "code/rust/tests/spine/information.rs"
  - "code/rust/checks/checks_g09/tests/test_lggr_evaluator_residual.rs"
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-9102: LGGR Volume I D2

## §1. Mathematical Statement

Under the G1 boundary-slice equivalence and G2 multiplicative weights, the
evaluated global sum equals the sum of local kernel products plus the weighted
evaluator residual. The full-path, boundary and boundary-dependent segment
corpora are independent, complete and duplicate-free. G3 is not assumed.

For integer weights, each residual is (the global Boolean indicator minus the
conjunction of the two local indicators) times the product weight. This is the
published evaluator defect, identified by defect_eq_existing with Omega's
EvaluatorGluingDefect.delta (DER-162).

D2_weighted_residual_over_carrier generalizes the identity to an admitted
AmpCarrier, with an explicit negation operation and cancellation law
C.add w (neg w) = C.zero. The weighted residual is zero when verdicts agree,
the weight for global-true/local-false, and its additive inverse for the reverse
case. No multiplication commutativity is required. D2_defect_corrected_independent_kernel
states the integer instance directly using the signed defect times weight.
The theorem computes with supplied global verdicts; it does not predict them
from local reports.

## §2. Derivation and Proof Reuse

1. Retain the published flatten, flatKernel, weightedKernel and evaluatorResidual
   definitions and four supporting proof terms under the Source namespace.
   The original grouped-list theorem defines its global evaluator as local plus
   delta; that source theorem alone does not establish independent-corpus G1.
2. Reuse C1's independent_corpus_reindexing to transport the supplied full-path
   list through G1 and establish its permutation with the boundary pair corpus.
3. Reuse sum_perm and sum_map. Apply G2 pointwise and the Boolean residual
   identity, without requiring G3. The integer pointwise step directly uses
   the retained Source.pointwise_eval_defect_identity proof.
4. Reuse PathSum.sum_add and C1.pair_sum_product to separate the residual and
   factor the local contribution. The generic theorem uses its explicit
   additive inverse in the pointwise cancellation step.

The concrete typed six-path example applies both new theorems. Its local total
is 63, global total 53 and residual -10; g3_fails proves the evaluator-gluing
hypothesis is false. Another witness retains defects -1 and +1 with equal
weight 5 even though their weighted sum cancels. A zero residual therefore
cannot certify G3.

All nineteen theorems have axiom dependencies contained in propext and
Quot.sound; there is no Classical.choice or sorryAx. See the [receipt](der_9102/evidence/lean.json)
and [full theorem types](der_9102/evidence/theorem_types.txt).

## §3. Exact Source Correspondence

Source: [LGGR 5a132051a6ca](https://github.com/dbccpage/local_green_global_red_lggr/tree/5a132051a6ca5f44eed0d3e72c964d524b04208f/atlas/archive/papers/lggr_i_evaluated_path_kernels),
ledger D2 and manuscript defect-corrected composition theorem. The original
03_kernel_composition.lean and 04_defect_corrected_kernel.lean, manuscript and
ledger already exist byte-identically in Omega's archive. The [custody map](der_9102/evidence/source_custody.json)
binds all four raw file hashes and the exact three source sections reused.
The custody test compares the active Source block with those sections after
line-ending normalization; their definitions and proof terms are unchanged.

The general independent-corpus theorems are new reconstruction, not an assertion
that the old grouped-list theorem has an identical type. The real-exponential
weight instance and empirical corpus adequacy remain separate obligations.
This imports D2's finite conditional identity, not the whole publication.

## §4. Rust Correspondence

Rust receives the independently supplied global records and local segment
tables used in C1. Its validator checks unique boundary, segment and global IDs,
exact compatible-pair coverage and pointwise G2. It retains arbitrary global
verdicts rather than invoking C1's G3-dependent composition routine.

After validation, it computes the direct global sum, separate products of
local sums and signed per-path residual. It also counts negative, positive and
zero-weight defects. It verifies the residual identity and the independently
reindexed local sum. The declared execution domain is canonical nonnegative
i128 rational weights with checked arithmetic; malformed weights and overflow
are refused. The formal integer theorem also allows negative weights, beyond
this executable domain.

All 128 local evaluator masks and 64 independent global masks are checked for
both integer and rational weights: 16,384 cases. An actual Lean oracle lists
the six global paths in a different order and independently computes the sums
and defect counts. Its output agrees exactly with Rust and the committed
[comparison table](der_9102/evidence/comparison.tsv). Reordering the Rust global,
boundary and segment lists preserves each result.

Controls reject missing, duplicate and unknown paths/pairs, repeated boundaries
and segments, pointwise G2 failures hidden by aggregate cancellation, malformed
weights and overflow. Valid G3 failures are accepted and measured. Separate
cases retain cancelling defects and zero-weight defects. Seven Lean mutations
reverse or erase signed defects, corrupt G2, omit the additive inverse law,
change the residual total or erase the cancellation witness.

## §5. Admissions and Preservation

OWE-01 supplies the Lean host and OWE-118 the carrier laws. The carrier-general
extension additionally supplies its stated additive inverse. Finite types,
complete corpora, decidable full-path equality, G1, weights, evaluators and G2
are explicit inputs. No operational completeness, empirical measurement,
real-exponential realization or prediction of global truth is established.

This slice depends on C1 / DER-9101 in unmerged PR #128. It is published as a
separate stacked PR, with that dependency visible. No new PR is merged by this
work. The published paper and all LGGR sources remain intact; deletion is not
eligible. Branch verification is distinct from integration into remote main.

## §6. Reproduce

~~~powershell
lake build WitnessedDifference.LggrIEvaluatorResidual
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.LggrIEvaluatorResidual --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test spine_information d2_ -- --include-ignored
$env:OMEGA_TEST_LEAN_MUTATIONS = '1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_lggr_evaluator_residual -- --nocapture
~~~

[Validation](der_9102/evidence/validation.json) records the executed checks;
[author review](der_9102/evidence/author_review.md) records the scope review.
