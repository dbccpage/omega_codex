# Source consolidation

Baseline `f7b4691700ae9317290529ad1b19cadab7c1867d` contains 19 Python sources under sg0. All 19 have a home in the Nano tree. Historical source paths and evidence stay available in the pinned experiment.

| Sources | Nano home | Use |
|---|---|---|
| run.py, nse.py, verify.py, woland.py, abc_local.py | code/imported | Typed moves, historical checks, adjudication, accounting and the local A/B/C experiment |
| regge_walk and regge_walk_qm_gr scripts | code/imported under their original experiment names | Independent historical research and benchmark entry points |
| test_offline.py and test_sg.py | code/tests/imported | Original sg0 regressions with package imports and fixture paths |
| test_gate.py, test_replay.py, test_walk2.py | code/tests/imported/regge_walk_qm_gr | Regge checks and replay against the original receipts |

Nano's finite checker in `code/finite.py` is lifted from sg0's verifier and shared with the consolidated historical runner. The historical runner still owns DDC and its isolated Lean mode. Nano's live response format accepts bounded data for local host checks. The Regge scorer changes its import path in the consolidated package, so its package gates pin that version and its replay checks the historical outputs. The historical screen executables remain outside the Nano campaign.

## Reference decisions

| Source revision | What Nano uses |
|---|---|
| Woland `b658d8b9002400ec08f548a0f559ee2040741fa3` | The core and blind review schedules in `retinue_schedules.yaml`. Hella and Koroviev handle form and observations, Azazello looks for scoped failures, and Woland cross-examines. The host owns the check result. |
| v0 `2137343bb11fb34c401575de9430c2137ffb944f` | `symbol_wire.rs` separates wire, protected demand, and refusal. Nano records each checker scope and rotates the kind of work it asks the model to do. |
| v0 runtime at the same revision | `store.rs` distinguishes trace, narrative and candidates. Nano keeps a durable call ledger, with separate reservation and settlement events and an offline replay. |
| ANA-004 Lean `aa0368b2626a9f76c666625e0af29f52c431448c` | The sources below bound the executable slice and its claims. |

## ANA-004 source map

| Lean file | Relevance |
|---|---|
| SymbolGame.lean | G38 and legacy raw codecs, demand preserving rewrite, and the fiber collision that excludes a decoder. Nano implements finite instances. |
| Rewriting.lean | Lossless codec, explicit licensed rewrites, gate signals and refusal. Nano checks the protected finite readout for a given rewrite. |
| FutureFaithfulness.lean | Present agreement can miss a later distinguishing probe. The plan compares immediate compression with delayed observations. |
| Replay.lean | A word replay retains the stated future gate on its terms. Nano records and recomputes checks on the supplied data. |
| HostFixtures.lean | Typed refusal, exact spelling, run append and inert refusal. Nano gives malformed input and a failed check separate outcomes. |
| DiscreteCochainRetractionAndInvolutions.lean | Positive weight graph repair, exact residuals and certificate scope. The historical DDC path stays separate. |
| AxiomLedger.lean | Theorem by theorem dependency accounting. Nano distinguishes a host result, a reported formal result, and prose. |
| OmegaEngine.lean | Candidate generation, independent replay and bounded progress. Nano accounts for calls even when they produce no result. |
| Protocol.lean | Protocol and carrier fixtures plus incomplete extensions. The campaign challenges rules that were hidden in the protocol. |
| Supplement.lean | Lesson packet identity, replay substitution and bounded sessions. The campaign binds calls to a plan and visible role. |
| pfp/mergedlean.lean (deleted 2027-01-01; blob `3073db0a` in git history at `9a75d93d`) | Research amalgam spanning distinction, observation, transport, fidelity, custody and operads. Its passages and embedded obligations supply attack prompts. |

The source review does not compile these files. A finite host check establishes an outcome for the submitted payload. Whether that payload captures the model's prose remains a research judgment.
