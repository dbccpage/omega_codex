# ALEPH-IR-006

AuthorityEffect: None.

Research checkpoint for mathematical intermediate representations, structural compression, and normal-form discovery. The package is pinned to repository revision `e4afcfd7cca6c6d459a4a60961d7b9e7e8027dfb` on `feat/aleph-ir-ball-production`.

`common_research_packet.md` is the shared packet. Source IR, Kernel IR, Structural IR, Equivalence IR, Generative IR, and Obstruction IR are research distinctions in that packet. They are not an authorized redesign.

`responses/R1` through `responses/R6` are the original model bodies. `adversarial/responses/` holds the second-wave bodies. Neither set was rewritten. `receipts/` holds one invocation receipt per call, the exact prompt, and the dispatcher stdout. Failures that were replaced stay under `receipts/failures/`.

`baseline/existing_measurements.md` repeats the preserved PR 1390 figures. Those figures were not recomputed. No estate extraction and no Math corpus ingestion was run.

`comparison_matrix.md` classifies the stored responses. It does not authorize work by model vote. `proposed_experiments.md` describes experiments that were not launched. `ASTRA_HANDOFF.md` names one next implementation slice. That slice was not implemented.

Calls went through `experiments/anomalon/omega_engine_moscow/analyze_routine/llm_call.py`. No metered model was called. Fugu Ultra was attempted once for R6, timed out, and was not retried.
