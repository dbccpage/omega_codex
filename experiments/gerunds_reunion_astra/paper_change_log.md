# Change log — reunion synthesis

**AuthorityEffect:** None.

## 2026-11-19 — first synthesis

Created `paper.md`, `paper_claim_ledger.md`, and this file in `experiments/gerunds_reunion_astra`.

The paper reads the files already in that folder. It separates the reunion question, the case V and case H benchmarks, report descent, the Bell completion gap, the three isolated Lean checks (`T01`, `T03`, `T06`), and the experiential hypothesis. Adverbial priority is recorded as Jeremy's hypothesis. `OWE-11003` and `OWE-11004` stay open. The minimum go/stop episode in `paper.md` §9 is marked as a proposal.

No file already in the folder was edited. No Lean build, Rust test, or PowerShell checker was run for this writing. The lean-gate receipt and the team report are cited, not repeated. Historical prompts are not treated as a job queue. The conversation packet's gaps are left as `COVERAGE.md` states them.

Ledger rows `GR-Q1` through `GR-PASS` open with this version.

## 2026-11-20 — full consolidation, `G0*` packet audit, revised four-role encounter, and fresh `origin/main` verification

Consolidated all thirteen named review, synthesis, working-note, evidence-bundle, team-report, prompt-pack, and conversation-archive artifacts (`REVIEW_G01_G03.md`, `REVIEW_G04_G07.md`, `REVIEW_G05_G07_FOLLOWUP_REREVIEW.md`, `REVIEW_PACKET.md`, `REVIEW_PACKET_v2.md`, `REVIEW_SYNTHESIS_AND_RECEIPTS.md`, `reunion_problem_working_note_v01.md`, `N2_N4_EVIDENCE_BUNDLE.md`, `FINAL_TEAM_REPORT.md`, `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS.md`, `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md`, `calculus_of_gerunds_gemini_prompt_pack.md`, and `reunion_conversation_review_2026-11-19_v01/`), audited all eleven `G0*` packet groups (`33` request/response/output files + `run_manifest.json`), integrated `CODEX_HANDOFF_revised_encounter.md` (`2026-11-20T00:39:28Z`), created the archival companion `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v3.md`, and updated `paper.md` and `paper_claim_ledger.md`.

### Substantive additions and repairs in `paper.md` and `paper_claim_ledger.md`

1. **Complete `G0*` packet review and numbering lineage (§2, `GR-COV`, `GR-G03`, `GR-G04`, `GR-G06`, `GR-N1`, `GR-G09`):** Added packet-by-packet coverage across `G01`–`G07`, `G03_addendum`, `G06_followup`, `G07_pinned_neon`, and `G09_bell_marginal_integration`, documented why `G08` is absent (`P00`–`P09` in `v0.2` compressed to `G00`–`G07` in `v0.3`, followed by `REVIEW_SYNTHESIS_AND_RECEIPTS.md` §9 named `G09`), and verified `11/11` `run_manifest.json` SHA-256 digests and exact public-output text matches.
2. **Physical, orbital, ballistic, and channel bounds (§§3–4, `GR-HOVER`, `GR-CHAN`):** Added `G01` frame-aliasing figures (`216,000` frames at `30` fps = `97.4 min` ship spacing in V, `5,259,600` fps for `30` samples/ship-s), spectral scaling `\nu_P/\nu_M = R`, conditional static-hover gap bound `D_1 >= c^2 \ln R / a_{\max}` (`~11.70 ly` V, `~2.90 ly` H at `1g`, with `N_M \ll 1` noted for the `10 m` asymptotic row), Schwarzschild stable circular-geodesic `\sqrt{2}` limit (`r >= 6GM/c^2`), static elastic photon round-trip frequency cancellation (`\nu_A' = \nu_A`), explicit particle protocols, the `10 ft` (`3.048 m`) ballistic jump control (`0.175 fs`), the transcript channel bound `\int \mathcal{B}\,d\tau_P >= \log_2 M`, and `v0.2`'s operation-order control `q(u+v) = q(u)+q(v)+2w(u\cdot v)` — with explicit task, comparison class, and cost measure on every lower bound.
3. **Pointed-pair algebra, `F-01` `REVISE` status, and `G04` controls (§4, `GR-G03`, `GR-G04`):** Added `G03_addendum`'s XOR law `\chi(gf; u, w) = \chi(f; u, v) \oplus \chi(g; v, w)` (`32/32` composition and reindexing), non-bijective and changed-middle counterexamples, comparing context `\Gamma_c` (`field only` vs `linked`), gluing controls (`Unit -> Bool`, disconnected `Unit x Unit`, even-parity `010`), unmarked-pair swap obstruction, `F-01`'s retention of `REVISE` status (`H_i` and `foil_given` classified as off-sheet `stipulated_case` inputs), and `G04`'s 3-row collision and `1`-bit / `2`-bit tag width controls.
4. **Pinned `N1`–`N4` comparison and `origin/main@3133ab2ab` Wave 1/2 reconciliation (§§4, 10, `GR-N1`, `GR-N2-GATE0`, `GR-N3-CONT`, `GR-N4-GATE`, `GR-N2`):** Added `G07_pinned_neon`'s `N1` phase-recovery equivalence (`Descends q a <-> iph C z m 38 != C.one` on `Fin 2` with `A : Type 0`, `[DecidableEq A]`, period-vs-exact-order counterexample, and in-domain 7-step walk `116 = 2 + 38*3` versus out-of-domain integer `44`), `N2` (`DER-15009` `FiniteCorrespondenceGate`), `N3` (`DER-15020..15022` `ResidueRefinement`, all six continuation distinctions plus `der_15021_sample_vs_drift.md`), and `N4` (`DER-15050` `EngineObstructionGate`, `MinResidue (0,1)` on `G04`, `OWE-11000` still open pending `anomalon#1715` merge). Documented that while pre-PR local SHAs `57939fb5`, `c3704b8b`, and `41ef3500` remain non-ancestors of `origin/main`, Wave 1 (`#343`, `51e0727aa`) and Wave 2 (`#345`, `3133ab2ab`) merged those modules onto `origin/main@3133ab2abc94473f341c7bdaed04e60379fb6135` with committed Lean receipts.
5. **Bell reuse repair, postselection, and `T06` exact bounds (§5, `GR-G09`, `GR-POST`, `GR-T06`):** Upgraded `GR-G09` from `paper-only` to `checked-here` (reflecting `ChshRepairFloor.IsLocal` on `origin/main` plus `$env:TEMP` `G09Review.lean` verification), added `G05`'s double-click postselection (`S_post = 4` vs `S_all = 3/2`), `\mathrm{Binomial}(N, 3/4)` memory-robust tail bound, and 1970 CHSH erratum check, and stated explicit task/class/cost terms on `T06`'s `\ell_1 >= 4/5` (`TV >= 1/10`) and signed `negMass >= 1/5` repair bounds.
6. **Adverbial binding stress test and revised four-role `17/20` encounter (§§1, 7–9, `GR-BIND`, `GR-EPISODE`, `GR-ENC4`, `GR-PAYOFF`):** Added `CONVERSATION.md` `A002`'s many-property, directional, and modal binding stress tests plus six stability criteria, `A001`'s enacted ontological/epistemological/eschatological commitments, and `CODEX_HANDOFF_revised_encounter.md`'s four-role encounter (nearby A/B on one ship, camera C on Ship 2 across a null path, distant Bob on S3, gravitational source G) with `p_win = 1/2 + S/8` (`17/20` on `T06` vs local classical maximum `3/4`) and unexecuted Tickets A–C superseding the earlier three-label color-model verdict.
7. **Claim Hygiene and `Terms` audit + fresh isolated verification (§10, `GR-GATE`, `GR-DEF1`–`GR-DEF6`):** Removed legacy 14-word Claim Hygiene and `AGENTS.md` `Terms`-lexicon drift across `paper.md` and `paper_claim_ledger.md` (zero hits outside Lean `#print axioms` dependency reporting). Executed isolated `$env:TEMP` checks without touching preserved files:
   - `lake build` (`31` jobs including `EngineObstructionGate`) and `lake env lean` on `T01_verbatim`, `T01_verified` (`9` thms), `T03_verbatim` (`exit 1` at line `59:6`), `T03_verified` (`6` thms), `T06_verbatim` (`10` thms), `T06_verified` (`14` thms), and `G09Review` (`3` thms) against `origin/main@3133ab2abc94473f341c7bdaed04e60379fb6135` (`all verified exit 0`, `#print axioms` in `{propext, Quot.sound}`);
   - `verify_finite_checks.ps1`, `verify_g04_g07_and_neon.ps1`, and `verify_independent_claims.ps1` in `$env:TEMP` (`exit 0, 0, 0`), plus the Group 7 `'WRONG'`-sign negative mutation reproducing `True`;
   - `cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_report_closure` on `HEAD@aee4fd588` (`4/4` passed).

All preserved historical files, prompts, outputs, scripts, and JSON receipts in `experiments/gerunds_reunion_astra/` remain byte-identical.

## Folder consolidation and encounter plan

- Reorganized the entire experiment into the requested layout. All 129 incoming files have a byte-identical copy at the lowercase path recorded in the [source inventory](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/docs/source_inventory.json). The incoming paper, claim ledger, change log, and handoff are preserved in [docs](docs/README.md). The active versions and directory indexes link to the consolidated paths.
- Updated the [paper](paper.md) and [claim ledger](paper_claim_ledger.md) to distinguish the incoming reports from the relocation checks. Added the exact T06 matched local control and its scope to the comparison with the quantum payoff. The four new ledger rows record custody, the matched control, the A–C gate, and the replay.
- Clarified the T04 mixed-clock control. Zero visibility with indistinguishable clock-only statistics is the half-turn example. Repaired the Markdown row for that claim.
- Updated the [next steps plan](docs/encounter_specification.md) with the event table and bilateral causal margins required by Ticket A, the T06 `upperL` comparison required by Ticket B, and the independent checks for Ticket C. Tickets A–C remain proposed. The experiential and physical calibration obligations remain open.
- Matched 21 response texts and all recorded packet digests. The historical conversation manifest and Lean receipt matched eight and six files, respectively. Ran the three PowerShell checkers in scratch and passed all four scoped Rust report-closure tests.
- Replayed the relocated Lean gate at `3133ab2abc94473f341c7bdaed04e60379fb6135` under Lean `4.33.0`. The verified variants passed, with 29 theorem dependency prints limited to `propext` and `Quot.sound`. The verbatim T03 failure reproduced. The [new receipt](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t01_t03_t06_relocation_receipt.json) is separate from the preserved historical receipt.

## PR review corrections

- The Lean replay now resolves the requested revision to a commit SHA and records the toolchain version from inside the exported project. The original gate, historical receipt, and relocation receipt retain the bytes from their respective runs.
- Stated the equal-superposition clock preparation for the T04 cosine visibility and clarified which T06 table is held fixed in the local-repair bound.

## 2026-11-20 — shared encounter and the ten-target handoff

- Made the [consolidated account](docs/encounter_register.md) the entry to the ten targets. Reconciled all 30 original file hashes, ten response IDs and ten exact public texts. The supplied account and index retain their original bytes in `docs`. The ten triplets and their manifest are in `derivations`.
- Added a stationary case in which A/B and Bob have human-scale decision intervals, C’s calibrated 96-second recording meets a 97-second gate, and the two commands can reach the rescue controller by coordinate second 430. Case V and case H retain their original durations. [Schedule](docs/derivations.md#case-m-schedule)
- Applied the general uniform-input payoff identity to the actual T06 table and its attaining repair. The independent controls challenge early information, calibration, input settings, signalling and discarded trials. [Policy and payoff](docs/derivations.md#case-m-payoff) · [Independent report](docs/derivations.md#independent-encounter-checks)
- Replayed the six historical variants and two encounter modules against Omega commit `daa9cec2eb58801d859bf38ee8b737960dd1c066`. All 44 verified declaration checks passed within the existing axiom limit, and the verbatim T03 failure reproduced at 59:6. Five dedicated Rust tests passed. [Lean receipt](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/encounter_lean_receipt.json) · [Evidence index](docs/evidence/next_ten_evidence_index.json)

## The Living Decision

Added the source-created cue, Bob’s conditional protocol, the curved and flat schedules, and the crew’s optimization over binary qubit measurements. The new derivation also gives the interpretation-error threshold, the ceiling after erasing the cue, and the proper-gap bound for the original forty-year recording. The first-person question now has a specific target in A’s change of understanding. [Derivation](docs/derivations.md#the-living-decision) · [Scoped verification](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/living_decision_receipt.json)

## 2026-11-20 — Living Decision review

The interlock replay now retains every issued trial and checks the original records and sealed commands at Bob’s receiving gate. The verifier identifies each required declaration and Rust test, checks the two compiled T06 tables, and defaults to the same mainline core revision as case M. The setting-error derivation now samples the crew’s setting from the source cue before drawing outcomes from the corresponding Born row. The handoff asks which Bob branches the crew’s local records can distinguish. The review receipt records the new verification inputs. [Review replay](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/living_decision_review_receipt.json) · [Interlock controls](code/rust/tests/living_decision.rs)

## Prompt 2 — inferring Bob’s branch before commitment

Derived the crew-clock separation for the two ideal schedules and the timing margins for predicting Bob’s branch. Gave two compatible clock offsets that yield the same crew record and opposite branches, then applied the cue-specific decision thresholds to the resulting range of credences. The argument uses the stationary schedule and explicit calibration terms. [Paper calculation](paper.md#what-can-the-crew-infer-before-committing) · [Claim GR-LIVE-INFER](paper_claim_ledger.md)

## Living Decision integration and audit

Combined the crew-clock error and authentication bounds with the cue-conditional policy and acceleration results. The [full derivation](https://github.com/dbccpage/omega_codex/blob/89d49482917f2dd71230c7fa04dc7e04040895ed/experiments/gerunds_reunion_astra/living_decisions/living_decision_derivation.md), [six-prompt audit](https://github.com/dbccpage/omega_codex/blob/89d49482917f2dd71230c7fa04dc7e04040895ed/experiments/gerunds_reunion_astra/living_decisions/living_decision_reasoning_and_timing_audit.md), and [historical review bundle](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/docs/living_decision_integration_review.zip) are available with the [claim ledger](paper_claim_ledger.md) and [scoped replay](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/living_decision_audit_receipt.json).

## Consolidated Living Decision and reserve experiment

Moved the standalone derivation and its audited source into a [standalone reading folder](https://github.com/dbccpage/omega_codex/blob/89d49482917f2dd71230c7fa04dc7e04040895ed/experiments/gerunds_reunion_astra/living_decisions/README.md). At the time, the earlier reading path pointed there. Added the color, wiring, reserve and correction-timing case to the paper and ledger. The [extended replay](docs/evidence/lamp_replay.json) retains the original 18 Rust checks and adds seven finite controls.

## 2026-11-20 — Local branch inference, fixed-latch lamp and source consolidation

Closed the handoff’s two-offset branch question with the authenticated calibration bit, cue-specific guarantees of 11/16 and 13/18, and the separate pre-cue 23/32 result. The lamp comparison now keeps the latch at 9 while transit changes from 3 to 8. Its terms specify prior joint authorization, the pre-latch energy record, conversion guarantee, and reserve-constrained operation. OWE-11004 remains open. [Handoff](docs/encounter_specification.md) · [Lamp derivation](paper.md#the-lamp-and-the-ships-reserve)

Renamed the six maintained and verified Lean module files, preserved their namespaces and the three verbatim controls, and documented the raw-tick scope of T03 and positive-normalization condition for T06 total variation. The scoped replays checked 56 distinct Lean declarations across both gates, the expected historical T03 failure, both T06 tables, and 25 Rust tests. The lamp claim rests on a two-row paper proof and seven named Rust controls. [Encounter receipt](docs/evidence/encounter_module_replay.json) · [Living Decision receipt](docs/evidence/lamp_module_replay.json)

Condensed the former 51-file documentation folder into a [source guide](docs/README.md) and [review findings](docs/review_findings.md). The six-prompt audit now sits beside the identical original text it cites. The guide identifies the Git revision containing every former file, including the inventories and review ZIP. Earlier receipts retain their original source hashes.

## 2026-11-20 — Consolidated derivations and paired Astra runs

The [working derivations](docs/derivations.md) now share one document. The [run archive](docs/evidence/astra_runs.zip) pairs all 21 submitted prompts with their complete public replies and reviewed summaries. Its evidence members preserve the earlier manifests, receipts, N2–N4 bundle and original six-prompt audit. The two links in the audit’s reading copy now cite the archived source sections. The [current encounter receipt](docs/evidence/encounter_module_replay.json) moved beside the evidence index with its original bytes. The consolidation used stored results and checked their hashes and text.

## 2026-11-20 — Retired PowerShell scripts

Removed the five completed Astra launchers, the N2–N4 exporter and the superseded Lean gate from the working folder. Historical citations now link to their original Git blobs. The replay guide documents the two current gates and the order of the three finite checks. [PowerShell verification](scripts/README.md)

## 2026-11-20 — Living Decision in the paper

Section 9 now gives the [lamp’s two timing histories](paper.md#the-lamp-and-the-ships-reserve) and their reserve balances. Removed the separate reading folder after verifying its six files against the pinned revision. The [source guide](docs/README.md) links the original checker, six-prompt audit and exact audited source. The [current lamp receipt](docs/evidence/lamp_module_replay.json) and [earlier replay](docs/evidence/lamp_replay.json) moved beside the encounter receipt with their original bytes.


## 2026-11-20 — Reunion manuscript and reviewer examples

Reorganized the paper around the film, report recovery, two coordination schedules, and the experience of revising a commitment. The [technical supplement](docs/derivations.md) retains the wider derivations. The [source guide](docs/README.md), [checker findings](docs/review_findings.md), and [archived encounter specification](docs/encounter_specification.md) keep the research history accessible. The [Python replay](code/python/replay.py) and [reader notebook](jupyter_notebooks/reunion.ipynb) reproduce the central finite examples. The [paper checker](tools/check_paper.py) exports the claim rows and checks the stored evidence against the relocated inputs. The [receipts](docs/evidence/README.md), run archive, Lean sources, Rust controls, and PowerShell program contents retain their original bytes.

## 2026-11-20 — Input availability, calibration, and endorsement

Separated each participant’s local input deadline from the final interlock’s record deadline. Added the rate-changing clock pair and two-pulse repair, the collision between complete integrated films, all four cue-to-branch maps, and the separate refusal-permitting lamp agreement. The [paper](paper.md) identifies the comparison class and terms for each benchmark. The [claim ledger](paper_claim_ledger.md#gr-live-causal-input) and [focused replay](docs/evidence/decision_review_replay.json) record the new scope.

Moved the reader replay to [code/python](code/python/replay.py) and recorded the three verbatim filename changes in the [Lean guide](lean4/README.md#verbatim-controls). The control bytes and public theorem names are preserved. The two baseline receipts remain the records of their own runs. The [review command](scripts/README.md#decision-review-controls) passed five Python controls, 15 Living Decision tests and eight lamp tests. This run compiled the two Rust suites directly, once each. The historical Lean inputs were checked by digest.

## 2026-11-20 — Laboratory and space research programme

Added the [standalone appendix](docs/laboratory_and_space_tests.md) and linked it to the camera thought experiments and the paper’s discussion of lived decisions. L1–L8 give procedures, measurements, controls and outcomes that would challenge each proposed human model. P1 calls for apparatus calibration before the human task. S1 records the open flight-design requirements. B1 retains the separate hovering benchmark.

The [claim ledger](paper_claim_ledger.md#gr-lab-l1) tracks the proposals, the conditional decision law, the finite record minima, and the static optical calculation. All six [Python controls](code/python/test_laboratory_benchmarks.py) passed. They check the decision and dephasing models, 48 missing-bit policies, the setting-wise average, the 2/4/8 retention counts, and B1. The appendix reports model calculations. Human and apparatus measurements remain prospective.

## 2026-11-20 — SAME/DIFFERENT colour-pad experiment

Added one proposed study from the supplied *SCENARIOS* packet, the Astra colour-pad comparison. The [L9 protocol](docs/laboratory_and_space_tests.md#l9) gives identical movies with opposite responses to a new push, a locked private report on each side and a scored joint ballot. Its two [ledger entries](paper_claim_ledger.md#gr-lab-l9) distinguish the proposed study from its computed predictions. Source packet SHA-256 `96fef0cdf356c0ef972b1d166da7be8d72dc6e42c937d8c41ee312bf43b23a3b`.

The [Python replay](code/python/switched_pad.py) enumerated the finite record law and scored 40,000 synthetic ballots. The full-model contrast was 2.351246 in expectation and 2.363045 in the seeded sample. These runs use illustrative channel coefficients. The [regressions](code/python/test_switched_pad.py) cover the matched stimuli, clock comparisons, setting-by-setting predictions and scoring of issued verdicts.
