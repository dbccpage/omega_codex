# LGGR I F5 — a formal companion to expert aggregation positioning

DER-9129 proves the exact relation between the published hard-conjunction and weighted-threshold decision helpers. F5 itself remains **Positioning**. The published paper is unchanged.

## Source and reuse

LGGR commit `5a132051a6ca5f44eed0d3e72c964d524b04208f`, Volume I section 7.2, claim F5, describes different false-accept/false-reject pressures and explicitly disclaims a general dominance theorem. Current remote main `fd8ce2aa37ef211c7d6059a1844ea56b4ba53521` supplies no matching aggregation tradeoff proof. F4 PR #177 supplies reusable finite sum and scaling proofs. No archived F5 Lean proof exists.

The new module reuses `ProductOfExperts.total_nonnegative`, `total_scaled`, `scaled_ratio`, constructive ordered-field and rational-host lemmas, and Lean core `List.countP_mono_left`. Only the finite F4 algebra is used; its Gibbs/real-exponential admission OWE-205 is not a premise of this result. The DAG names the actual host dependencies DER-9123 and DER-9124.

[Source custody](der_9129/evidence/source_custody.json) binds the archived paper, ledger, implementation/tests, active proofs, Rust port and exact fixture. Source helpers are `ReliabilityModels.product_of_experts_pass` (epk_core.py:878–893), `mixture_of_experts_pass` (958–996), and `_validate_binary_verdict` (259 onward). No source Python runtime replay is claimed.

## Actual theorem

Over a supplied decidably ordered field, a finite list of binary verdicts and nonnegative weights with strictly positive total has weighted score in [0,1]. If every verdict accepts, the score is one, so an inclusive weighted threshold at most one accepts. Thus, on any finite labeled list whose reports satisfy these premises, hard conjunction has no more false accepts and no fewer false rejects than the weighted vote. Repeated sample occurrences are retained. Positive common weight scaling preserves the exact score.

The original asymmetric source reports [1,0,0] with weights [4/5,1/10,1/10] and threshold 1/2 disagree: hard refuses and vote accepts. Assigning negative truth makes hard strictly better in total errors; assigning positive truth makes vote strictly better. This rules out uniform total-error dominance across truth labelings. It does not prove empirical superiority, compare costs of different error types, or compare rankings of normalized product and mixture distributions.

[Lean source](../../../lean4/WitnessedDifference/ExpertAggregation.lean), [full types](der_9129/evidence/theorem_types.txt), and [axiom receipt](der_9129/evidence/lean.json) expose all 24 theorem statements and premises. One theorem is axiom-free, four use propext alone, and nineteen use propext with Quot.sound; no sorry or Classical.choice is used. The source's broad engineering interpretation is not relabeled as a proved theorem.

## Executable boundary and checks

[The Rust port](../../../code/rust/checks/checks_g09/src/expert_aggregation.rs) validates the entire verdict list before conjunction. Bool and integer 0/1 verdicts are admitted; every floating verdict is rejected, including 0.0 and 1.0. The typed enum represents integer values by i128; all integers outside its range would also be invalid verdicts. Arbitrary Python object coercions are outside the typed Rust API.

Mixture validation preserves this order: lengths, nonempty list, finite threshold in [0,1], all verdicts, all finite nonnegative weights. Maximum-weight scaling prevents overflow for the source's two 1e308 weights. The comparison is inclusive. Empty hard conjunction accepts; empty mixture is an error. A nonempty zero-total-weight ensemble refuses even at threshold zero. The mathematical vote on an empty list is false and is not equated with that API error. A zero-weight refusing expert can be ignored by the vote while hard conjunction still refuses.

[Tests](../../../code/rust/checks/checks_g09/tests/test_expert_aggregation.rs) cover the original examples, threshold equality, subnormal weights, errors after an earlier refusal, and type/error precedence. Rust enumerates all 7,770 combinations of 1–4 experts, binary verdicts, weights in {0,1,2}, and thresholds in {0,1/4,1/2,3/4,1}. Independent integer cross-multiplication is checked against the floating helper, and [the actual Lean rational oracle](../../../lean4/DerivationSources/09_information/der_9129/evidence/ExpertOracle.lean) reconstructs every input, mass, total, score and decision from indices. There are 7,620 positive-total cases. [Exact table](der_9129/evidence/comparison.tsv). Twenty malformed tables are rejected; ten false Lean variants are rejected after the unmodified control compiles. Actual Lean execution has no opt-in skip.

Finite floating checks do not prove all-input bitwise equivalence to Python summation across versions, a rounding-error bound, or exact support preservation for every f64 input. These limits are distinct from the exact ordered-field theorem.

## Integration and preservation

[Validation](der_9129/evidence/validation.json) records actual commands, results and raw logs. [Author review](der_9129/evidence/author_review.md) identifies the same-author review; no independent reviewer is asserted. The Atlas, DAG, spine, theorem receipt and execution registry are linked. This companion closes the stated binary-decision derivation, while F5 retains its published positioning status and broader empirical/ranking interpretations are not promoted.

LGGR deletion eligibility remains false. No paper, historical receipt or LGGR file is deleted. The complete Volume I migration remains unfinished.
