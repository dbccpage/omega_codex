---
id: "DER-9103"
code: "LGGR-I-D3-FULL-WEIGHT-AND-EVALUATOR-RESIDUAL"
title: "LGGR I D3: four-term correction for evaluator and weight gluing failures"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.LggrIFullResidual"
lean_file: "fm/lean/WitnessedDifference/LggrIFullResidual.lean"
receipt: "dag/derivations/09_information/der_9103/evidence/lean.json"
parents: ["OWE-01", "OWE-118", "DER-9101", "DER-9102", "DER-344"]
children: []
rust_checks:
  - "code/rust/tests/spine/information.rs"
  - "code/rust/checks/checks_g09/tests/test_lggr_full_residual.rs"
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-9103: LGGR Volume I D3

## §1. Mathematical Statement

For each compatible pair, define L as the conjunction of the two local Boolean
verdicts, w as the product of local weights, deltaE as global indicator minus
L's indicator, and deltaW as actual global weight minus w. Then:

    global contribution = L*w + deltaE*w + L*deltaW + deltaE*deltaW

The integer theorem D3_fully_corrected_independent_kernel sums this equality
over independent complete duplicate-free finite corpora, using G1's split and
concatenation equivalence to reindex the supplied global list. The first sum
factors into the boundary sum of right-kernel times left-kernel. Neither G2 nor
G3 is a premise; their failures are retained in deltaW and deltaE.

D3_fully_corrected_over_carrier states the same correction using an admitted
AmpCarrier and an explicitly supplied additive inverse with its cancellation
law. carrierWeightDefect is computed from actual global weight and the product;
carrier_weight_reconstruct derives their reconstruction identity. Boolean
masking and weightedResidual represent the four terms without introducing a
numeric embedding into an arbitrary carrier. Multiplication need not commute.
carrier_weight_int connects this definition with the integer difference.

Both main theorems are applied to a concrete typed six-path example. G2 and G3
fail, and the totals are 63 = 63 - 10 + 12 - 2. The interaction term is nonzero;
omitting it yields 65, not the actual global total. The fact that global and
local totals happen to agree does not erase either pointwise discrepancy.

## §2. Source and Existing Proof Reuse

Source: [LGGR 5a132051a6ca](https://github.com/dbccpage/local_green_global_red_lggr/tree/5a132051a6ca5f44eed0d3e72c964d524b04208f/atlas/archive/papers/lggr_i_evaluated_path_kernels),
claim ledger D3, manuscript Section 4 and 04_defect_corrected_kernel.lean.

The exact correctedCompositeContribution and fullyCorrectedExpansion definitions,
and pointwise_full_defect_expansion and fully_corrected_kernel_identity proof
terms, are retained unchanged under Source. Their flatten, flatKernel and
list-congruence helper are reused from D2.Source. The [custody map](der_9103/evidence/source_custody.json)
and test bind the exact source section and all four preserved source-file hashes.
No published file is edited.

The published theorem expands a supplied grouped-list contribution. The new
integer pointwise theorem uses that proof with actual Boolean and weight
discrepancies, then D2.local_add_defect and weight_reconstruct identify the global
contribution. The new corpus theorem uses C1.independent_corpus_reindexing,
sum_perm and sum_map, applies the pointwise expansion, and uses sum_add three
times and pair_sum_product once. The carrier-general version uses D2's weighted
Boolean residual identity and the explicit additive inverse.

All sixteen theorem dependencies are contained in propext and Quot.sound;
there is no Classical.choice or sorryAx. The [receipt](der_9103/evidence/lean.json)
and [full theorem types](der_9103/evidence/theorem_types.txt) identify the exact
scope. The new corpus theorem is broader than the source's grouped-list
mechanization; the real-exponential realization remains separate.

## §3. Rust and Executable Lean Correspondence

Rust validates G1 independently: unique boundary/segment/global IDs, unique
compatible-pair occurrences and exact global-to-pair coverage. It validates
canonical rational inputs and uses checked i128 arithmetic. The paper-model
wrapper additionally requires nonnegative weights; the explicit signed checker
accepts negative weights. It
then computes the direct global sum, local kernel products and three separate
residual sums. It records both orientations of evaluator and weight defects.
G2/G3 failures are accepted and measured; malformed G1 is refused.

Both Rust entry points use bounded i128 rational arithmetic; the formal theorem
is unbounded. The nonnegative wrapper enforces the paper model, while the signed
entry point exercises the wider algebraic domain. Malformed rationals and
overflow are refused, including overflow arising before cancellation could
restore a small total.

The six-path corpus uses 128 independent local masks and 64 independent global
masks, integer and rational local weights, and four global-weight patterns:
unchanged products, products plus two, all zero, and alternating doubled-plus-one
versus zero. All 65,536 cases are compared exactly with an actual Lean oracle.
The oracle lists global paths in a different order, computes its local sums
separately and reports all four terms and defect counts. The [table](der_9103/evidence/comparison.tsv)
preserves every output row. Reversing all Rust corpus orderings preserves each
result. The zero-weight case retains paths and their defects.

A second independent Lean oracle checks all 1,000 combinations of three weights
from {-3/2, -1, 0, 1, 3/2} and eight evaluator triples. The
[signed comparison table](der_9103/evidence/signed_comparison.tsv) retains every
row. The same inputs verify that the nonnegative wrapper rejects exactly the
negative-weight cases. A two-path signed fixture also checks aggregation and
reordering, and negative malformed rationals and arithmetic overflow are refused.

A further check compares every G2-satisfying mask with D2, requiring weight and
interaction residuals to vanish and the remaining quantities to agree. Controls
reject each missing/duplicate/unknown path or pair, duplicate boundaries and
segments, malformed rational inputs and overflow. Seven Lean mutations reverse
the weight defect, replace the product, erase or reverse the source interaction
term, remove the carrier inverse, corrupt the interaction total or assert that
the interaction can be omitted. The original compiles and every variant fails.

## §4. Admissions, Integration and Limits

OWE-01 supplies the Lean host and OWE-118 supplies AmpCarrier's laws. The generic
theorem additionally takes its stated additive inverse. Finite path types,
complete corpora, decidable full-path equality, G1, weights and verdicts remain
explicit inputs. D3 consumes supplied global weights and global verdicts; it
does not reconstruct them from local observations.

This slice depends on unmerged D2 PR #134 and C1 PR #128. It is published in a
separate stacked PR. Remote branch verification is distinct from remote-main
integration. The published paper and all LGGR sources remain unchanged;
no deletion is eligible. Real-exponential weights, operational corpus adequacy
and complete publication migration remain outside this conditional identity.

## §5. Reproduce

~~~powershell
lake build WitnessedDifference.LggrIFullResidual
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.LggrIFullResidual --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test spine_information d3_ -- --include-ignored
$env:OMEGA_TEST_LEAN_MUTATIONS = '1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_lggr_full_residual -- --nocapture
~~~

[Validation](der_9103/evidence/validation.json) records execution;
[author review](der_9103/evidence/author_review.md) records the scope review.
