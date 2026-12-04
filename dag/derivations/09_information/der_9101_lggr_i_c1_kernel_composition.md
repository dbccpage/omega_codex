---
id: "DER-9101"
code: "LGGR-I-C1-INDEPENDENT-CORPUS-COMPOSITION"
title: "LGGR I C1: evaluated kernel composition on independent complete finite corpora"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.LggrIKernelComposition"
lean_file: "fm/lean/Math/WitnessedDifference/LggrIKernelComposition.lean"
receipt: "dag/derivations/09_information/der_9101/evidence/lean.json"
parents: ["OWE-01", "OWE-118", "DER-344"]
children: []
rust_checks:
  - "code/rust/tests/spine/information.rs"
  - "code/rust/checks/checks_g09/tests/test_lggr_kernel_composition.rs"
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-9101: LGGR Volume I C1 / Theorem 1

## §1. Mathematical Statement

Fix a finite state/path presentation and an intermediate boundary type. G1
supplies concatenation and splitting with both inverse laws. Supply independent
complete duplicate-free corpora for full paths, boundaries, and the two segment
types at each boundary. The segment types may depend on that boundary.

On an admitted Omega AmpCarrier, let G2 state that full-path weight after
concatenation is right weight times left weight. Let G3 separately state that
the Boolean full-path evaluator is the conjunction of the segment evaluators.
Then the evaluated global sum is the sum over boundaries of the product of
the right and left evaluated segment sums. The order is right times left;
commutativity of multiplication is not needed.

The active theorem is C1_evaluated_kernel_composition. It quantifies over the
carrier and all these path families and corpora. It is not restricted to the
six-path executable example. Completeness means every inhabitant of the
supplied path type occurs once; it says nothing about whether that type models
all operationally possible traces.

## §2. Derivation and Existing Proof Reuse

1. Retain the published Equiv, G1_BoundarySliceDecomposition and
   g1_set_isomorphism definitions and proof terms. Relocate the namespace and
   spell Equiv explicitly to avoid a notation collision. The custody test
   checks exactly these two presentation transformations.
2. Construct the dependent pair corpus from the independently supplied boundary,
   right and left corpora. Establish no duplicates and completeness.
3. Use both G1 inverse laws to transport that corpus to full paths. Establish
   that the independent global corpus is a permutation of this transported list.
4. Show that Omega's finite sum is unchanged under that permutation. Apply
   G2 and G3 to each concatenated path, preserving their separate hypotheses.
5. Reuse PathSum.sum_map, sum_flatMap, sum_mul and mul_sum to obtain the
   product of segment sums. The imported amp_compose theorem is not used: its
   fixed transition kernel is a different model.

The new constructive nodup extensionality proof avoids the standard core
perm_iff_count lemma's Classical.choice dependency. The thirteen checked
theorems use only propext and Quot.sound, or subsets thereof. The reused
source equivalence definition has no axiom dependencies. See the
[receipt](der_9101/evidence/lean.json) and
[full types](der_9101/evidence/theorem_types.txt).

## §3. Exact Source Correspondence

Source [LGGR 5a132051a6ca](https://github.com/dbccpage/local_green_global_red_lggr/tree/5a132051a6ca5f44eed0d3e72c964d524b04208f/atlas/archive/papers/lggr_i_evaluated_path_kernels),
ledger C1/C2, manuscript Section 3 and Theorem 1.

| Published binding | Existing scope | Destination correspondence |
|---|---|---|
| C1 | Integer Cartesian row product of sums under a combined pointwise contribution equality | Omega generic sum lemmas supply this algebra; C1_evaluated_kernel_composition separates weight and evaluator hypotheses. |
| C1b | Reindexing an already grouped list of pairs | sum_flatMap supplies grouped-list reindexing. The new independent_corpus_reindexing adds the missing independent global list. |
| C1c | G1 assumptions packaged as an equivalence | Original definitions and proof terms reused, with only the documented presentation changes. |
| C1d | Integer weights summed over rawFullPaths generated from supplied segments; no independent global corpus or g1 argument | The new theorem receives the independent global corpus and G1, derives the list permutation, then factors its evaluated sum. |
| C2 | Definitions of G1, G2 and G3 | G1 retained; G2 and G3 are separate arguments of the main theorem and separate Rust checks. |

The published source is unchanged. This is a checked reconstruction of the
paper's conditional finite composition statement, not an assertion that all
legacy generated-list theorem types are definitionally identical to the new
corpus theorem. The manuscript, original ledger and original G1 file already
exist byte-identically in Omega's archive; their hashes are recorded in the
[custody map](der_9101/evidence/source_custody.json).

## §4. Rust Correspondence and Checks

Rust receives independently supplied global records plus boundary-local segment
tables. G1 checks unique boundary, segment and global IDs; unique pair
occurrences; and exact coverage of all compatible pairs. It refuses unknown,
omitted or duplicated paths/pairs, including an empty global corpus with
nonempty pair support. It then checks G2 pointwise and G3 pointwise separately.
Only after those checks does it compute the direct global sum and the separate
product-of-segment-sums calculation.

The declared example has two boundaries: one has two right and two left paths;
the other has two right paths and one left path of a different type. Six global
records are supplied in an independent order. Lean also instantiates the general
theorem on this model, rather than asserting just a reduced numerical equality.

All 128 Boolean evaluator masks are checked with nonuniform integer weights
and with nonuniform rational weights. The executable Lean oracle independently
lists the six global rows in a different order and computes both sides; all
256 output rows are compared exactly with Rust. Rational execution is bounded
numerical evidence, not a new analytic real-exponential theorem.

Negative controls cover every removed/duplicated global path, duplicate pair
with a fresh ID, unknown pairs, repeated boundaries/segments, empty support,
G2 and G3 errors, aggregate cancellation concealing a G2 failure, a wrong
G3 verdict on a zero-weight path, malformed rationals and checked overflow.
Rust uses bounded i128 exact rationals; out-of-range arithmetic is refused,
not silently interpreted as the unbounded algebraic theorem.

The Lean mutation suite removes uniqueness/completeness, substitutes false
G2/G3 alternatives, reverses evaluator masking, duplicates a global row and
changes the non-vacuity total. Execution evidence is recorded separately from
numerical correspondence.

## §5. Admissions, Remaining Work and Preservation

OWE-01 supplies the Lean host. OWE-118 supplies AmpCarrier's algebraic laws.
Full-path equality is decidable; finite corpora, G1 and G2/G3 are explicit
premises. Reusing this algebra does not import a physical amplitude claim.

C1's conditional finite composition is the scope of this node. The source's
real-exponential realization of G2 from an additive action, cost or risk is
still the separately identified OPEN-1/B4/S01 work. Empirical corpus adequacy
and the complete Volume I package migration remain outside this theorem.
Seven publication-package differences are still unresolved. No LGGR file is
eligible for deletion. An unmerged PR is not integration into remote main.

## §6. Reproduce

From the repository root:

~~~powershell
lake build WitnessedDifference.LggrIKernelComposition
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.LggrIKernelComposition --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test spine_information c1_ -- --include-ignored
$env:OMEGA_TEST_LEAN_MUTATIONS = '1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_lggr_kernel_composition -- --nocapture
~~~

[Validation](der_9101/evidence/validation.json) records actual execution results.
