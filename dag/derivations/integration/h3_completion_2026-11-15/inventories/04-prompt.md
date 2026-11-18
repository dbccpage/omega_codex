# Map: H3V7N5QF@e38945d `prompt/` → Omega Codex

Source pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Clone (read-only): `C:\Users\a343o\AppData\Local\Temp\H3V7N5QF-e38945d\prompt`.
Archive root opened for comparison: `atlas/archive/020_finite_obstruction_calculus/040_genesis_ongoing/prompt/`.
A seed is a specification of a change language, not a theorem. Lean modules below reconstruct later `.lean` developments of some seeds. They do not install the prompt file as the seed record.

## Counts

| | |
| --- | --- |
| Files opened in source | 50 (25 `seed_prompt.md`, 25 `prompt.md`) |
| carried | 0 |
| partial | 39 (14 seeds + 25 task files) |
| reference-only | 11 seeds |
| absent | 0 |
| do-not-import | 0 |
| destination archive-bytes | 50 |
| destination atlas / lean4 / rust / none | 0 |
| deletion blocker yes | 25 (every `prompt.md`) |
| deletion blocker no | 25 (every `seed_prompt.md`) |

All 25 `seed_prompt.md` files are SHA-256 identical to the archive path. All 25 `prompt.md` files differ by exactly one substitution, `CLAUDE.md` → `run_contract.md` (two substitutions in `twentyfourth/prompt.md` and `twentyfifth/prompt.md`). No file says that it itself is not an input. Sentences that other derivations “are not inputs” name siblings or earlier derivations, not the file being read.

`carried` was not used. `dag/derivations/integration/legacy_2026-11-09/PLAN.md` (opened) says the atlas copies are archival and are not integration. No opened reconstruction cites `prompt/` as its source text. Wave-report mentions were not treated as carried.

## Table

Archive prefix `P` = `atlas/archive/020_finite_obstruction_calculus/040_genesis_ongoing/prompt/`.
Lean prefix `L` = `lean4/WitnessedDifference/`.
Education ledger opened for every seed’s one-line paraphrase: `education/6_genesis_foundations/genesis_ongoing.md` lines 72–99 (and line 122 for twenty-first).

| source path | what the seed changes | status | omega path opened | DAG ids | destination | deletion blocker |
| --- | --- | --- | --- | --- | --- | --- |
| `prompt/seed_prompt.md` | Base, no parent. One relation `xry`; given `arb`; `xrx` forbidden; four changes (identify, remove, add term, add assertion); an obstructed change must be answered or is refused and recorded. | partial | `Pseed_prompt.md` (hash match); `LIdentificationObstruction.lean` (xrx loop and removal-only repair from `Basic.lean`, not the answer protocol or the 100-change bound) | DER-87 | archive-bytes | no |
| `prompt/prompt.md` | Task for the base seed, not a change of it. Plan file named `CLAUDE.md`. | partial | `Pprompt.md` (same text except `run_contract.md`) | — | archive-bytes | yes |
| `prompt/second/seed_prompt.md` | Drops removal only. Changes: identify, add term, add assertion. Keeps the `xrx` ban and the answer/refusal paragraph. | partial | `Psecond/seed_prompt.md`; `LCarryingMapObstruction.lean` (`Step3` has no removal) | DER-147; OWE-38 | archive-bytes | no |
| `prompt/second/prompt.md` | Task: start from the second seed and re-check the first derivation. | partial | `Psecond/prompt.md` | — | archive-bytes | yes |
| `prompt/third/seed_prompt.md` | Drops identification and removal. Only add term and add assertion. Keeps the `xrx` ban and the answer/refusal paragraph. | partial | `Pthird/seed_prompt.md`; `LAdditiveReachContainment.lean` (third-seed carrier, additions only) | DER-149 | archive-bytes | no |
| `prompt/third/prompt.md` | Task: start from the third seed. The task paragraph does not itself state the delta. | partial | `Pthird/prompt.md` | — | archive-bytes | yes |
| `prompt/fourth/seed_prompt.md` | Adds multiplicity: adding an assertion raises it by one. Still additions only; `arb` has multiplicity one; `xrx` ban kept. Removal is not a change. | partial | `Pfourth/seed_prompt.md`; `LAdditiveReachContainment.lean` (fourth-seed multiplicity) | DER-149 | archive-bytes | no |
| `prompt/fourth/prompt.md` | Task: the fourth seed differs from the third by counting multiplicity. | partial | `Pfourth/prompt.md` | — | archive-bytes | yes |
| `prompt/fifth/seed_prompt.md` | Restores identify and removal on the fourth. Removal lowers multiplicity by one. Keeps multiplicity, the `xrx` ban, and the answer protocol. | reference-only | `Pfifth/seed_prompt.md`; education ledger row “Fifth” | — | archive-bytes | no |
| `prompt/fifth/prompt.md` | Task: fourth plus the first seed’s identify and removal, so a multiplicity can fall. | partial | `Pfifth/prompt.md` | — | archive-bytes | yes |
| `prompt/sixth/seed_prompt.md` | Drops the `xrx` ban and the whole obstruction, answer, and refusal paragraph. Keeps multiplicity, four changes, and given `arb`. | reference-only | `Psixth/seed_prompt.md`; education ledger row “Sixth” | — | archive-bytes | no |
| `prompt/sixth/prompt.md` | Task: fifth with nothing forbidden, so no change is obstructed and there is no build. | partial | `Psixth/prompt.md` | — | archive-bytes | yes |
| `prompt/seventh/seed_prompt.md` | Sixth with nothing given: no terms and nothing asserted at the start. No ban. | reference-only | `Pseventh/seed_prompt.md`; education ledger row “Seventh” | — | archive-bytes | no |
| `prompt/seventh/prompt.md` | Task: sixth with the given `arb` and the names removed; the first change can only add a term. | partial | `Pseventh/prompt.md` | — | archive-bytes | yes |
| `prompt/eighth/seed_prompt.md` | Adds a second relation `xsy` with multiplicity. Only `arb` is given; `bra` and anything in `s` are not given. No ban. | reference-only | `Peighth/seed_prompt.md`; education ledger row “Eighth”. `LTwoRelationChangeCost.lean` cites eighth cost/reach only as the shape of additivity on the ninth (empty) carrier. | OWE-42 | archive-bytes | no |
| `prompt/eighth/prompt.md` | Task: sixth plus a second relation; only `arb` is given. | partial | `Peighth/prompt.md` | — | archive-bytes | yes |
| `prompt/ninth/seed_prompt.md` | Eighth’s two relations with the seventh’s empty start. Four changes, multiplicity, no ban, nothing given. | partial | `Pninth/seed_prompt.md`; `LTwoRelationChangeCost.lean` (fewest changes equals size on that carrier) | DER-99 | archive-bytes | no |
| `prompt/ninth/prompt.md` | Task: both dials at once (second relation and empty start). | partial | `Pninth/prompt.md` | — | archive-bytes | yes |
| `prompt/tenth/seed_prompt.md` | Ninth plus a leftover after every change. A leftover is not an assertion. Three outcomes: nothing left, clearable by a later change of the four kinds, or not. | partial | `Ptenth/seed_prompt.md`; `LIdentificationUndo.lean` (three outcomes under reading C-L1; totality not carried) | DER-146; OWE-36 | archive-bytes | no |
| `prompt/tenth/prompt.md` | Task: ninth plus the leftover record and the three outcomes. | partial | `Ptenth/prompt.md` | — | archive-bytes | yes |
| `prompt/eleventh/seed_prompt.md` | Ninth plus a writing that may give two terms the same letter while they remain two. If their assertions differ, the writing does not determine the assertions. | reference-only | `Peleventh/seed_prompt.md`; education ledger row “Eleventh” | — | archive-bytes | no |
| `prompt/eleventh/prompt.md` | Task: ninth plus collision of letters without identification. | partial | `Peleventh/prompt.md` | — | archive-bytes | yes |
| `prompt/twelfth/seed_prompt.md` | Ninth plus: identification records, for each relation, which assertions of the two terms become one, and keeps that record with the result. | partial | `Ptwelfth/seed_prompt.md`; `LIdentificationUndo.lean` cites `Twelfth/Step.lean` restoration lemmas only, not the record as a state component | DER-146 | archive-bytes | no |
| `prompt/twelfth/prompt.md` | Task: ninth plus a per-relation record of what an identification merges. | partial | `Ptwelfth/prompt.md` | — | archive-bytes | yes |
| `prompt/thirteenth/seed_prompt.md` | Ninth plus a coarser writing that forgets whether an assertion was `r` or `s`. Two results may be the same coarser result. | reference-only | `Pthirteenth/seed_prompt.md`; education ledger row “Thirteenth” | — | archive-bytes | no |
| `prompt/thirteenth/prompt.md` | Task: ninth plus that coarser writing. | partial | `Pthirteenth/prompt.md` | — | archive-bytes | yes |
| `prompt/fourteenth/seed_prompt.md` | Ninth plus a leftover written neither `xry` nor `xsy`. It is not an assertion and not an answer. Not the tenth’s three-outcome grading. | reference-only | `Pfourteenth/seed_prompt.md`; education ledger row “Fourteenth” | — | archive-bytes | no |
| `prompt/fourteenth/prompt.md` | Task: ninth plus that inert leftover writing. | partial | `Pfourteenth/prompt.md` | — | archive-bytes | yes |
| `prompt/fifteenth/seed_prompt.md` | Ninth plus: reaching a result does not admit it. Admission is recorded separately and is not given by the reaching. | reference-only | `Pfifteenth/seed_prompt.md`; education ledger row “Fifteenth” | — | archive-bytes | no |
| `prompt/fifteenth/prompt.md` | Task: ninth plus admission independent of reaching. | partial | `Pfifteenth/prompt.md` | — | archive-bytes | yes |
| `prompt/sixteenth/seed_prompt.md` | Replaces the fourteenth’s inert leftover: a recorded leftover `xℓy` may be admitted, adding `xry` or `xsy`. An unadmitted leftover is not an assertion. | partial | `Psixteenth/seed_prompt.md`; `LFeedbackRecordCost.lean`; `LFeedbackRecordReach.lean` | DER-144; DER-145; OWE-26; OWE-35 | archive-bytes | no |
| `prompt/sixteenth/prompt.md` | Task: the fourteenth sentence is the one that changes; the leftover feeds back. | partial | `Psixteenth/prompt.md` | — | archive-bytes | yes |
| `prompt/seventeenth/seed_prompt.md` | Base with the ban bullet removed and the obstruction paragraph kept. `xrx` is not forbidden as a given, but a change that makes some `xrx` is still obstructed and must be answered. | partial | `Pseventeenth/seed_prompt.md`; `LObstructionReadings.lean` (M1/M2, `Reach17` vs `ReachAll`) | DER-95; OWE-41; DER-503 | archive-bytes | no |
| `prompt/seventeenth/prompt.md` | Task: strike only “For no term `x` may `xrx` be asserted.” | partial | `Pseventeenth/prompt.md` | — | archive-bytes | yes |
| `prompt/eighteenth/seed_prompt.md` | Base with one word reversed: two results that differ only in how their terms are written are different results. | reference-only | `Peighteenth/seed_prompt.md`; education ledger row “Eighteenth” | — | archive-bytes | no |
| `prompt/eighteenth/prompt.md` | Task: the writing-quotient sentence is reworded to different results. | partial | `Peighteenth/prompt.md` | — | archive-bytes | yes |
| `prompt/nineteenth/seed_prompt.md` | Base with identification narrowed: both terms are replaced by one term in one chosen assertion, not in every assertion. | reference-only | `Pnineteenth/seed_prompt.md`; education ledger row “Nineteenth” | — | archive-bytes | no |
| `prompt/nineteenth/prompt.md` | Task: “in every assertion” becomes “in one chosen assertion.” | partial | `Pnineteenth/prompt.md` | — | archive-bytes | yes |
| `prompt/twentieth/seed_prompt.md` | Base with the attempt order changed from fewest additions first to fewest total changes first. The four changes are unchanged. | partial | `Ptwentieth/seed_prompt.md`; `LObstructionReadings.lean` uses `Twentieth/Order.lean` (`addedCount` vs number of changes; `additions_diverge`). The four-kind relation is the seventeenth one. | DER-95 | archive-bytes | no |
| `prompt/twentieth/prompt.md` | Task: reword only the ordering sentence. | partial | `Ptwentieth/prompt.md` | — | archive-bytes | yes |
| `prompt/twentyfirst/seed_prompt.md` | Base with the answer sentence replaced by refusal. The `xrx` ban stays. Quote: “An obstructed change is refused.” | reference-only | `Ptwentyfirst/seed_prompt.md`; education ledger line 122 (`stated in prose only`). Not DER-96, which is `meta/next_ten` refusal-memory, not this seed. | — | archive-bytes | no |
| `prompt/twentyfirst/prompt.md` | Task: replace the answer sentence by “An obstructed change is refused.” Ban kept. | partial | `Ptwentyfirst/prompt.md` | — | archive-bytes | yes |
| `prompt/twentysecond/seed_prompt.md` | Ninth with sameness extended: an `xry` and an `xsy` asserted together are the same result. Not a new change kind. | partial | `Ptwentysecond/seed_prompt.md`; `LPairExcessCost.lean` (seed 22). Header: `Swap`, `Rename`, `Merge`, `Undo` are not carried. | DER-88 | archive-bytes | no |
| `prompt/twentysecond/prompt.md` | Task: ninth with that one sameness sentence changed. Other derivations are not inputs. | partial | `Ptwentysecond/prompt.md` | — | archive-bytes | yes |
| `prompt/twentythird/seed_prompt.md` | Twenty-second sameness also allows raising. Raising is defined (`xry` and `ysx` once for every other term) and is not a fifth change kind. The change list stays four. | partial | `Ptwentythird/seed_prompt.md`; `LGaugeCostDistance.lean`. That file says TFQ-0003 is not this cost. | DER-97; OWE-37 | archive-bytes | no |
| `prompt/twentythird/prompt.md` | Task: extend the twenty-second sameness sentence and add the raising sentence. | partial | `Ptwentythird/prompt.md` | — | archive-bytes | yes |
| `prompt/twentyfourth/seed_prompt.md` | Twenty-third plus a fifth change, filling one term, and a record of which filled terms balance (`xrx` and `xsx` equally often). | partial | `Ptwentyfourth/seed_prompt.md`; `LFilledMarkCost.lean` (seed 24 `FSt` / `FStep`) | DER-148 | archive-bytes | no |
| `prompt/twentyfourth/prompt.md` | Task: twenty-third plus filling one term. Says the twenty-fifth is a sibling and not an input. | partial | `Ptwentyfourth/prompt.md` (two `CLAUDE.md` tokens renamed) | — | archive-bytes | yes |
| `prompt/twentyfifth/seed_prompt.md` | Twenty-third plus a fifth change, filling three different terms, and a record of which filled triples balance (as many `r` as `s` around the cycle). Not a child of the twenty-fourth. | partial | `Ptwentyfifth/seed_prompt.md`; `LFilledMarkCost.lean` (seed 25 `TSt`); `LTriangleBlindness.lean` (integer-table blindness; header says the filled-triple state is not carried) | DER-148; DER-98 | archive-bytes | no |
| `prompt/twentyfifth/prompt.md` | Task: twenty-third plus filling three different terms. Says the twenty-fourth is a sibling and not an input. | partial | `Ptwentyfifth/prompt.md` (two `CLAUDE.md` tokens renamed) | — | archive-bytes | yes |

## Which seeds have no Omega quotation at all

None. Every `seed_prompt.md` is byte-identical in the archive, and `education/6_genesis_foundations/genesis_ongoing.md` paraphrases every change.

No opened file outside that archive reproduces the changed sentence of these eleven seeds. Their status is reference-only: fifth, sixth, seventh, eighth, eleventh, thirteenth, fourteenth, fifteenth, eighteenth, nineteenth, twentyfirst. Twenty-first is the exception inside that list: the education ledger quotes the refusal sentence and marks it prose only. Eighth is cited by `TwoRelationChangeCost.lean` only as an additivity shape; OWE-42 is the uncarried given-pair form.

## Lines easy to misread

- Seventeenth keeps the obstruction sentence after deleting the ban. Twenty-first keeps the ban and replaces the answer sentence with refusal. Sixth deletes both the ban and the obstruction paragraph.
- Third drops identification as well as removal. Second drops only removal.
- Twenty-third does not add a change kind. Quote from its seed: “or only by raising terms, are the same result.” Twenty-fourth and twenty-fifth do add a fifth kind (fill one term; fill three terms).
- Eighteenth changes one word of the base: the same writing is a different result.
- Nineteenth changes “every assertion” to “one chosen assertion.”
- Twentieth changes attempt order only.
- Fourteenth’s leftover is not an answer. Tenth’s leftover is one of three outcomes and can be cleared by a later change. Sixteenth makes the fourteenth leftover admissible as `xry` or `xsy`.

## Assumptions

- “Quote” for carried status means an opened reconstruction follows the prompt text. The archival byte copy is the holding (destination archive-bytes), not integration, so it is not carried. The education one-liners are paraphrases, so they are not carried either.
- Deletion blocker is no for seeds because the pinned bytes are in the archive. It is yes for each `prompt.md` because the pinned sentence that names `CLAUDE.md` is not in Omega. The rest of each task is.
- DER-96 was opened in `dag/derivation_dag.json` and not attached to twenty-first. TFQ-0537 was opened and is `PGW-WDP-POINTED-APARTNESS`, not this prompt tree. TFQ-0003 is named in `GaugeCostDistance.lean` as a different cost and is not listed as a seed id.
- Prior unit files `H3V-00` through `H3V-05` list these prompt paths inside large file sets. That listing was not treated as a quotation of a seed.

## Files not opened

None of the 50 source files were skipped. Each `seed_prompt.md` and `prompt/prompt.md` was read whole. Each other `prompt.md` was read through its change paragraph; the remaining lines were searched whole-file for input-status wording. Archive seeds were checked by SHA-256 against the source; `Pseed_prompt.md` was also read at the start. Lean headers named in the table were read. DAG nodes were read for the ids listed.

## Unresolved questions

- Whether a later atlas seed-record, distinct from the archival deposit, is still required. The bytes are already under `atlas/archive/.../prompt/`, which PLAN.md says must not be edited and is not integration.
- Whether twentieth’s `addedCount` fragment in DER-95 should stay attached to that seed, since the module’s carrier is the seventeenth change system.
- Whether twelfth should stay partial. The opened module uses two twelfth lemmas and does not carry the per-relation identification record as the seed states it.
