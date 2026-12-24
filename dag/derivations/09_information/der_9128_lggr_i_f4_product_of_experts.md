# LGGR I F4 — finite product-of-experts normalization

DER-9128 derives the finite common-support, normalization and hard-veto claims. The Gibbs calculation is conditional on a supplied positive multiplicative energy weight; OWE-205 keeps the real exponential realization open. The published paper stays unchanged.

## Source and reuse

Source LGGR commit `5a132051a6ca5f44eed0d3e72c964d524b04208f`, Volume I section 7.2, claim F4. The archived claim ledger marks this a computed fixture and contains no F4 Lean proof. Remote main `fd8ce2aa37ef211c7d6059a1844ea56b4ba53521` had no matching PoE theorem. The existing constructive ordered-field lemmas (DER-9123) and rational host (DER-9124) are reused. Integer source-coding bounds do not supply this normalized distribution theorem.

[Source custody](der_9128/evidence/source_custody.json) binds the paper, claim ledger, original implementation/tests, new proof and Rust implementation. The source routine is `ReliabilityModels.normalized_product_of_experts` in `epk_core.py:896-955`. No source Python execution is asserted for this slice.

## Actual result and premises

For a finite list of nonnegative expert-score rows over a supplied decidably ordered field, let each candidate mass be its row product and D their sum. Then D > 0 exactly when some row has every factor strictly positive. D = 0 exactly when common support is absent. Under D > 0, mass/D lies in [0,1], all normalized masses sum to one, and a zero factor makes that candidate mass and probability zero. Empty joint support returns none. Lists retain repeated occurrences; the stated finite-set theorem is their nonrepeating specialization.

For a supplied `GibbsWeight` with w(0)=1, w(a+b)=w(a)w(b) and w(a)>0, per-expert candidate-independent positive coefficients factor out and cancel from normalization. The candidate weight is w(sum of its energies). The code constructs a nonconstant example w(n)=(1/2)^n over the existing rational host. It does not identify this dyadic example with the real exponential. For the paper interpretation w(J)=exp(-J), the real carrier and exponential laws must still be constructed. Arbitrary candidate-dependent coefficients cannot be discarded.

[Lean source](../../../fm/lean/Math/WitnessedDifference/ProductOfExperts.lean) has 32 theorems. [Full types](der_9128/evidence/theorem_types.txt) and [axiom receipt](der_9128/evidence/lean.json) identify every premise: 2 declarations have no axioms, 10 use propext alone, 20 use propext and Quot.sound. No sorry or Classical.choice appears.

The mathematical empty product is one, so two empty expert rows normalize to [1/2,1/2]. The original executable deliberately rejects empty expert rows, as does the Rust API. Both conventions are tested and are not silently equated. Nonnegativity is necessary: negative factors invalidate the support equivalence. Scores need not be bounded by one.

## Execution and review

[The Rust port](../../../code/rust/checks/checks_g09/product_of_experts.rs) preserves input validation order, including checking invalid values after a hard zero, and uses accumulated log scores followed by maximum subtraction. It reproduces the two published distributions, disjoint-support refusal and two identical 1100-factor rows whose direct products underflow. Finite log/exp rounding is platform dependent; a tiny positive normalized tail can underflow to zero. This is not an all-input numerical equivalence or exact support theorem. The separate hard-conjunction helper is outside this normalization slice.

[Tests](../../../code/rust/checks/checks_g09/tests/test_product_of_experts.rs) enumerate all 21,297 matrices with 1–3 candidates, 1–3 experts and entries in {0,1/2,1}; 13,900 have common support. Rust integer products and exact reduced fractions are independently reconstructed in [the actual Lean rational oracle](../../../lean4/DerivationSources/N09Information/Der9128/Evidence/PoeOracle.lean). The comparison checks values, row identity, coverage, order, denominator and normalization. [Committed table](der_9128/evidence/comparison.tsv). Sixteen malformed or corrupted tables are refused. Twelve altered Lean claims/definitions are rejected after the unmodified source compiles. These tests execute Lean directly without an opt-in skip.

[Validation](der_9128/evidence/validation.json) records actual gates and logs. Review is by the implementing author; no independent reviewer is asserted.

## Migration boundary

The Atlas ledger, DAG, spine, Lean inventory and evidence point to DER-9128 and OWE-205. Full F4 import remains false until the source-compatible real exponential realization is derived and reviewed. LGGR deletion eligibility remains false. No paper, historical receipt or LGGR file is deleted.
