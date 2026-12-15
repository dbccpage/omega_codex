# Expenditure report

AuthorityEffect: None.

Figures below are copied from invocation receipts. Reasoning tokens are unknown on every call: the dispatcher stdout slices usage to 300 characters and that slice does not include a reasoning count. Missing counts stay unknown. A provider-reported cost of 0 is the integer in the usage slice, not a fill-in for a missing field.

No metered model was called. Fugu Ultra was one subscription attempt and timed out. The other calls used OpenRouter free routes.

| Assignment | Requested model | Family | Completion | Input | Output | Reasoning | Cost | Seconds |
|---|---|---|---|---:|---:|---|---|---:|
| R1_mathematical_ir | meta/muse-ember-1.1:free | muse | True | 3879 | 7980 | unknown | 0 | 55.368 |
| R1_mathematical_ir | nvidia/nemotron-3-ultra-550b-a55b:free | nemotron-ultra | True | 4135 | 4848 | unknown | 0 | 210.74 |
| R1_mathematical_ir | recursive/flint-v1.1:free | flint | True | 3793 | 15075 | unknown | 0 | 557.632 |
| R2_generative_compression | meta/muse-ember-1.1:free | muse | True | 3887 | 5871 | unknown | 0 | 39.141 |
| R2_generative_compression | nvidia/nemotron-3-ultra-550b-a55b:free | nemotron-ultra | True | 4158 | 4529 | unknown | 0 | 120.288 |
| R2_generative_compression | nvidia/nemotron-3.5-super-vl:free | nemotron-super | True | 4158 | 13783 | unknown | 0 | 111.516 |
| R3_equivalence_normalization | meta/muse-ember-1.1:free | muse | True | 3847 | 5051 | unknown | 0 | 33.362 |
| R3_equivalence_normalization | nvidia/nemotron-3-ultra-550b-a55b:free | nemotron-ultra | True | 4105 | 4471 | unknown | 0 | 145.036 |
| R3_equivalence_normalization | nvidia/nemotron-3.5-super-vl:free | nemotron-super | True | 4105 | 9862 | unknown | 0 | 90.548 |
| R4_obstruction_discovery | meta/muse-ember-1.1:free | muse | True | 3895 | 6530 | unknown | 0 | 42.941 |
| R4_obstruction_discovery | nvidia/nemotron-3-ultra-550b-a55b:free | nemotron-ultra | True | 4156 | 4853 | unknown | 0 | 159.092 |
| R4_obstruction_discovery | nvidia/nemotron-3.5-super-vl:free | nemotron-super | True | 4156 | 9843 | unknown | 0 | 92.277 |
| R5_corpus_architecture | meta/muse-ember-1.1:free | muse | True | 3932 | 6092 | unknown | 0 | 43.364 |
| R5_corpus_architecture | nvidia/nemotron-3-ultra-550b-a55b:free | nemotron-ultra | True | 4219 | 4304 | unknown | 0 | 180.192 |
| R5_corpus_architecture | nvidia/nemotron-3.5-super-vl:free | nemotron-super | True | 4219 | 8514 | unknown | 0 | 72.683 |
| R5_corpus_architecture | recursive/flint-v1.1:free | flint | True | 3849 | 21756 | unknown | 0 | 740.675 |
| R6_adversarial_review | fugu-ultra-v2.0 | fugu | False | unknown | unknown | unknown | unknown-cost | 180.585 |
| R6_adversarial_review | meta/muse-ember-1.1:free | muse | True | 3858 | 5597 | unknown | 0 | 37.773 |
| R6_adversarial_review | nvidia/nemotron-3-ultra-550b-a55b:free | nemotron-ultra | True | 4118 | 5624 | unknown | 0 | 155.345 |
| R6_adversarial_review | nvidia/nemotron-3.5-super-vl:free | nemotron-super | True | 4118 | 10273 | unknown | 0 | 85.207 |
| W2_r1_alternative_ir | nvidia/nemotron-3.5-super-vl:free | nemotron-super | True | 4168 | 8588 | unknown | 0 | 82.136 |
| W2_r1_measured_label | nvidia/nemotron-3.5-super-vl:free | nemotron-super | True | 4095 | 9290 | unknown | 0 | 86.937 |
| W2_r2_anti_unify | meta/muse-ember-1.1:free | muse | True | 3901 | 3880 | unknown | 0 | 27.282 |
| W2_r3_equivalence_locus | meta/muse-ember-1.1:free | muse | True | 3946 | 4068 | unknown | 0 | 27.978 |
| W2_r4_lean_proved | nvidia/nemotron-3-ultra-550b-a55b:free | nemotron-ultra | True | 4143 | 3224 | unknown | 0 | 90.907 |
| W2_r5_retrieval | nvidia/nemotron-3-ultra-550b-a55b:free | nemotron-ultra | True | 4108 | 3855 | unknown | 0 | 130.836 |

Input tokens summed over receipts that store an integer: 100948.
Output tokens summed over receipts that store an integer: 187761.
At least one input count is unknown, so the input sum is not a campaign total.
Reasoning tokens: unknown. No sum is reported.
Cost values present: 0, unknown-cost.
Calls: 26. Second-wave calls: 6.

Preserved failures under receipts/failures/ are not in the table. Each receipt names that invocation's own stdout, and the truncated R2 Super receipt names `receipts/failures/R2_super_truncated_12000.md` (digest 7855cc2aa54a062f28f34111a79041e6a23203074f5b493cd23f9c661e28c001), not the later retry. Counts copied from those logs: R1 Muse 3879/6169, R1 Flint 3793/6000, R2 Super 4158/12000, R5 Flint 3849/16000, provider cost 0. Fugu stays unknown-cost. Reasoning tokens stay unknown. The live Fugu receipt is in the table.
