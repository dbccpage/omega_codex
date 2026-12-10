# Woland product plan through v010

A developer should be able to run one command on a small input, inspect the complete result, and independently replay the result from a named source commit. A reviewer should be able to change an input, a returned row, or a source revision and see the check fail. The six deliverables below exercise that workflow offline.

## Where the plans live

The [v001 design](../../../../../experiments/anomalon/omega_engine_moscow/woland_retinue_v01_outline.md) specifies the protocol. The [v002–v010 roadmap](../../../../../experiments/anomalon/omega_engine_moscow/woland_v0001/roadmap_v002_v010.md) assigns a capability, demo, and falsifier to each version. The [later schedule](../../../woland_versions/roadmap_v004_v100.md) reserves catalog neighbors. The old Moscow build-review prompt describes an earlier handoff. A reader can start with the design and roadmap.

## What the source review changes

Baseline `9e03f5c3cdef0d5191edcbe3ee17a4a6f7f5e20e`. The tracked inventory has 403 paths in Woland v0000, 38 in v0001, 15 in the Omega Engine v0 design, and 25,505 in PFP research. The readings below are selected sources in those inventories.

| Source at the baseline | Observation | Engineering consequence |
| --- | --- | --- |
| [Swarm3 pilot evidence](../../../../../experiments/anomalon/omega_engine_moscow/woland_v0000/architecture_review/swarm3_pilot_evidence.md) | The finite Bell pilot reports compatible families at 22 anchors and zero global assignments among 256. Moving a section to a different context changes the witness. | Compare the whole returned payload. Preserve input identity, the requested transition, and the measured outcome. |
| [LOSS-030](../../../../../experiments/anomalon/omega_engine_moscow/woland_v0000/woland_swarm/losing_ideas.md#loss-030) | The curvature path exits with two unmeasured fields. | Zero is justified for the retrieved precedent's causal weight only. A retrieval cannot change the edge count. |
| [v0001 opponent record](../../../../../experiments/anomalon/omega_engine_moscow/woland_v0001/documentation/06_opponent_open.md) | The five protocol seats, literary cast, and gate personas have distinct roles. The reviewed scheduler counts disagree. | Retain the 22 primary Teamwork names for v008 under the December 10 product decision. Keep the five v001 protocol roles and the scheduler question separate. |
| [Unified Global Trace](../../../../../experiments/anomalon/omega_engine_moscow/_design_docs/omega_engine_v0/unified_trace_system.md) | The flat trace includes a deduplication fingerprint and summary metrics. The narrative retains expanded material. | A matching id alone is insufficient for replay. Change the associated bytes under a retained id in the comparator self-test. |
| [WF52 pilot](../../../../../experiments/anomalon/omega_engine_pfp_research/workflows/wf52_finite_qm_benchmark/pilot_20261110/README.md) and [WF53 benchmark](../../../../../experiments/anomalon/omega_engine_pfp_research/workflows/wf53_industry_replacement_benchmark/README.md) | WF52 separates checker outcomes from answer quality. WF53 types malformed worker replies and records host failures. Its offline policy checks leave live delivery unmeasured. | Bind the exit to an actual process. A missing result has a different record from a successful process with empty output. |
| [PFP examiner mutation protocol](../../../../../experiments/anomalon/omega_engine_pfp_research/operads/patterns/helpful/python/hp_py_018_examiner_mutation_sensitivity_protocol.md) | The examiner is challenged with property-breaking substitutions. | Invoke the production comparison function on damaged replies and require it to report problems. |
| [Archived action checker](../../../../../code/rust/anomalon/omega_engine/crates_rs/omega_woland/src/action_observation_checker.rs) and [Symbol Game checker](../../../../../code/rust/anomalon/omega_engine/crates_rs/omega_symbol_game/src/woland_checker.rs) | The host owns the request. Candidate bytes, verifier identity, and checker receipt have separate bindings. | Derive expectations from fixtures and source commits outside the executable. The new Python runners live under `anomalon/omega_engine`. Each native command belongs to its standalone crate under `src/rust/omega_engine`. |

## Delivery epics and exit criteria

| Epic and user workflow | Release | Acceptance and rejection evidence |
| --- | --- | --- |
| Retrieve a prior prompt and inspect its lineage | v005 | Store two different Unicode byte strings, retrieve one by id, then reopen the store. Compare counts before and after a self-edge, an unknown endpoint, a real edge, and a precedent with an altered weight. |
| Check a proposed snippet and inspect what Lean did | v006 | Record the exit and both stream flags for a real good and bad snippet where the pinned compiler exists. Test unavailable execution and rejected imports independently. |
| Replay a sealed candidate locally | v007 | Accept a nested candidate and independently obtain the ordered-key UTF-8 digest. Exercise the typed refusal and substitute both-null and both-set responses. |
| Audit the intended participants before dispatch | v008 | Bind the 22 primary Teamwork seats. Reject a 23rd name, each omission, and all 231 pairwise transpositions. Preserve the full roster pending a paired test of benefit and cost. See the [v008 decision](../../../../../src/rust/omega_engine/woland_v008/NOTE.md). |
| Follow a demand change from its inputs | v009 | Compare moves with independent exact integer and fraction arithmetic. Cross every move with `xrx`, include negatives, and challenge a changed enlarge result. |
| Reduce labels without changing recorded history | v010 | Exercise runs of equal labels, distinct neighbors, and separated repeats. Replay the v001 miner on the historical input and compare the three original ids in order. |

Each release has a previous-binary rejection, Rust tests, a runner self-test, a live replay, an immutable source revision, and separate CI routes for unit and executable tests. A green unit lane alone leaves the executable contract unmeasured.

## Product gaps outside these releases

The v001 design identifies the unchecked Integrate revision and failing-witness screen as unfinished. The live [receipt implementation](../../../../../src/rust/omega_engine/woland_v001/src/receipt.rs) accepts a string input digest. Its exact key list has no unchecked revision field. The [screen](../../../../../src/rust/omega_engine/woland_v001/src/screen.rs) receives a clean panel and antibody candidates. A future product repair needs a changed candidate after the final Check and an antibody that misses its cited failing response. The proposed acceptance criteria are a receipt naming the unchecked digest and a typed rejection for the witness mismatch. Neither repair is assigned to the six releases here.

Live solver quality needs a separate evaluation against frozen tasks, an independent judge, and an equal-budget baseline. The scoped replay supplies no live accuracy or delivery measurement. NEXT-W-1 remains OPEN. The next scheduled capability after v010 is the unbuilt v011 template gate.
