# CAND-05 · Benchmark adequacy and conditional preservation

DER-10609 registers three general theorems in [BenchmarkWarrant.lean](../../../lean4/CognitiveWarfare/BenchmarkWarrant.lean). The module has no project imports. The [axiom receipt](../../../dag/derivations/cw_migration/evidence/lean_receipts/benchmark_warrant_verification.json) reports an empty dependency set for each theorem.

- **IDA-C10.** `benchmark_adequate_for_all_reports_iff` quantifies over every `r : α → Option α`. Benchmark warrant implies external warrant for every such report iff every external target-distinct pair lies in benchmark scope and has different benchmark answers. The declaration requires decidable equality for α and both target types, and decidable benchmark membership. It permits infinite carriers. The necessity proof can merge an arbitrary pair and can fail for a restricted report family.
- **IDA-C11.** `rsi_anchored_chain_preserves_adequacy` transfers warrant to every member of a supplied list when every member warrants the anchor and `PairSubsumed` holds.
- **IDA-C12.** `rsi_kernel_refining_step_preserves_adequacy` transfers external warrant when the predecessor warrants the pair-subsuming anchor and equality of successor reports there implies equality of predecessor reports. The two preservation declarations require decidable equality of the external target type.

DER-14900 concerns update adoption under other terms. A bridge theorem and an implemented recursive improvement process remain open. The other three CAND-05 records carry separate statuses: [finite scoring witnesses](cand-05_scoring_examples.md), [synthetic experiments](../receipts/promotion/README.md), and [prepared AST-07 protocol](../docs/ast07_media_protocol_preregistration.md).
