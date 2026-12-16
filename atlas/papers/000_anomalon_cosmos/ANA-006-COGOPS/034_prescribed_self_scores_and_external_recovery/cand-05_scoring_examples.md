# CAND-05 · Finite self-scoring and pass traces

**Status** — checked finite examples under `Experiment.ObserverCompletionModel`. [Source](../../../../../experiments/007_institutional_darkening/lean4/ObserverCompletionModel.lean) · [Execution](../../../../../experiments/007_institutional_darkening/receipts/promotion/README.md)

| Claim | Declaration | Witness |
|---|---|---|
| IDA-E01 | `rsi_unanchored_self_score_improves_while_adequacy_degrades` | On three specified stages the assigned scores are 1,2,3 and conflicts 1,0,0. The prescribed reports retain two, one and zero of the two external targets. |
| IDA-E02 | `rsi_self_trace_indistinguishable_from_adequate_update` | A faithful pair and a constant pair each grade their own answers and emit [true,true,true]. Only the faithful report warrants the external target. |

The precommitment examples `precommitment_blocks_cherry_picking` and `precommitted_benchmark_inadequate_for_external_capability` exhibit a fortunate subset and a fully specified insufficient benchmark (IDA-C05). These examples supply neither a candidate generator nor a stage-selection algorithm.
