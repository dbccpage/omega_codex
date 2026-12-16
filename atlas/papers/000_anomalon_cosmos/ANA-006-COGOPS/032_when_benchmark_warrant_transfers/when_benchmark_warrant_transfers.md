# When benchmark warrant transfers to an external target

Warrant means that equal reports inside a scope have equal target answers. For every report from a carrier into an option of that carrier, benchmark warrant implies external warrant exactly when every external pair with different target answers is already a benchmark pair with different benchmark answers. If an anchor covers those external pairs and every report in a supplied list warrants the anchor, every listed report warrants the external target. One refinement step preserves that warrant when the predecessor warrants the anchor and equal successor replies on the anchor scope imply equal predecessor replies.

## What each declaration assumes

`benchmark_adequate_for_all_reports_iff` quantifies over every `r : α → Option α`. It assumes decidable equality on `α` and on both target types, and decidable benchmark membership. It places no finiteness condition on `α` and no decidability requirement on external membership. Necessity uses one report that returns `none` on a single uncovered pair and `some z` elsewhere. A restricted report family may omit that witness.

`rsi_anchored_chain_preserves_adequacy` assumes the anchor pair-subsumes the external target, and that every listed report already warrants the anchor. Its decidable equality is on the external target type. The report codomain is an arbitrary type, not necessarily an option of the carrier.

`rsi_kernel_refining_step_preserves_adequacy` assumes the same pair-subsumption, warrant of the predecessor on the anchor, and the refining implication on the anchor scope. Its decidable equality is again on the external target type.

The placement package asked for decidable equality on the carrier and both targets in all three statements. That package is stronger than the hypotheses of the second and third declarations. The transfers are proved under the hypotheses written on those declarations. No updater is constructed that meets the conditions. Sampling and a formal bridge to DER-14900 remain open. The finite self-score rows and the synthetic decision counts are not this result.

[Institutional Darkening, §7.2](../../../../../experiments/007_institutional_darkening/paper.md) · [IDA-C10 through IDA-C12](../../../../../experiments/007_institutional_darkening/paper_claim_ledger.md) · [Benchmark warrant](../../../../fm/lean/Math/CognitiveWarfare/BenchmarkWarrant.lean)

## Companion reading

The code-golf table supplies a concrete transfer question. A shorter program on a named cell warrants a result on that task. Applying it to a compiler assignment also requires the assignment’s judge and cost rule. [What a programming benchmark measures](../../../../../experiments/006_cogops_research_sorting/ANA-006-COGOPS/190_benchmarks_and_claims_about_intelligence/paper.md)

## Supporting material

[Benchmark and external adequacy derivation](cand-05_adequacy_rsi_multiturn_ci_and_preregistration.md).

## Joint program review

The joint review applies the benchmark criterion to all Option-valued reports. To use it for an external decision, identify the admissible report class and show how the benchmark covers every required unequal-target pair. An improving internal score cannot establish that coverage. [Review and completion criteria](../../../../../experiments/006_cogops_research_sorting/ANA-006-COGOPS/TEMP/REVIEW.md#2-darkening-mathematical-and-program-support-by-claim-family)
