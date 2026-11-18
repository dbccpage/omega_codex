# Map: H3V7N5QF@e38945d `meta/next_ten` and `meta/review`

Source pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Clone (read-only): `C:\Users\a343o\AppData\Local\Temp\H3V7N5QF-e38945d`.
Omega archive compared, not treated as the pin: `atlas/archive/020_finite_obstruction_calculus/040_genesis_ongoing/meta/`.
No files were copied. Lake and cargo were not run. Wave reports under `dag/derivations/integration/legacy_2026-11-09/` were not used as carried homes.

Fence, read once from the pin `meta/README.md`: `meta/` analyzes completed derivations and proposes seeds. Its vocabulary is not an input to any derivation, and a claim in `meta/` is not an inherited theorem. The file's own example is `Third/Cost.lean` (exact step size for its `Step2`) against `next_ten/01-remove-bare-term/` (bounded prototype only). Omega restates that fence at `education/6_genesis_foundations/genesis_ongoing.md` (fenced prototypes are not axiom-report entries). This map does not promote any next_ten statement to an inherited theorem.

Deletion blocker means why the pin path is not superseded by the Omega path that was opened.

## Counts

Immediate subdirectories of `meta/next_ten`: **10** packages. No other subdirectories. Root toolkit: 13 files. `meta/review`: 152 files in three log directories plus a tool root. Pin total in scope: **348** files (196 + 152).

| Area | Files | md | py | lean | json | log | other |
|---|---:|---:|---:|---:|---:|---:|---|
| next_ten | 196 | 93 | 38 | 10 | 31 | 0 | patch 10, sha256 7, csv 5, txt 2 |
| review | 152 | 11 | 8 | 0 | 5 | 126 | csv 2 |
| 01-remove-bare-term | 20 | 9 | 3 | 1 | 4 | 0 | patch 1, sha256 1, txt 1 |
| 02-relation-cross-guard | 21 | 9 | 3 | 1 | 5 | 0 | patch 1, sha256 1, txt 1 |
| 03-given-first-change | 19 | 9 | 3 | 1 | 2 | 0 | patch 1, sha256 1, csv 2 |
| 04-written-refusal | 16 | 9 | 3 | 1 | 1 | 0 | patch 1, sha256 1 |
| 05-refusal-memory | 20 | 9 | 4 | 1 | 4 | 0 | patch 1, sha256 1 |
| 06-written-budget | 19 | 9 | 3 | 1 | 3 | 0 | patch 1, sha256 1, csv 1 |
| 07-two-term-readings | 15 | 9 | 3 | 1 | 1 | 0 | patch 1 |
| 08-record-order | 18 | 9 | 4 | 1 | 3 | 0 | patch 1 |
| 09-two-step-leftover | 15 | 9 | 3 | 1 | 1 | 0 | patch 1 |
| 10-swap-as-change | 20 | 9 | 3 | 1 | 3 | 0 | patch 1, sha256 1, csv 2 |

Package roles are the hypotheses in pin `meta/next_ten/selection.md` (score is a selection device, not a theorem). Parents: 01 seventh, 02 ninth, 03 ninth, 04 twentyfirst, 05 seventeenth, 06 ninth, 07 eighteenth, 08 sixteenth, 09 tenth, 10 ninth.

File status (one status per pin file):

| Status | Files | What was counted |
|---|---:|---|
| carried | 0 | No pin file is the living Omega derivation. |
| partial | 2 | `02` and `05` `Derivation.lean` only. Reconstructed on other carriers in DER-96. |
| absent | 23 | The other 8 `Derivation.lean` files, plus 15 pin texts whose archive copy is not this commit (listed under the table). |
| reference-only | 277 | Hash-matched fenced prose, evidence, patches, sha256, csv, txt, and all 126 logs. Includes 12 files whose only archive difference is the token `CLAUDE.md` rewritten to `run_contract.md`. |
| do-not-import | 46 | Every `.py` (38 next_ten + 8 review). Omega has no live Python. |

Subproject status: **0 carried, 2 partial (02, 05), 8 absent as Lean reconstructions (01, 03, 04, 06, 07, 08, 09, 10).**

Archive versus pin, newline-normalized: next_ten 165 identical, 30 different, 1 pin-only (`test_prompt_template.py`), 3 atlas-only and therefore not pin files (`02` `cost.py`, `evidence/cost_checks.json`, `evidence/formal_status.json`). Review 147 identical, 3 different, 2 pin-only (`README.md`, `test_run_full_suite.py`). Raw SHA-256 mismatches are mostly CRLF (pin) versus LF (archive) and were not counted as content differences.

## Table

| Subproject or path | Role | Status | Omega path opened | DAG ids | Destination | Deletion blocker |
|---|---|---|---|---|---|---|
| `meta/next_ten/` root, 3 md + 4 json (`rubric.md`, `selection.md`, `candidates.json`, `ranking.json`, `prototype_results.json`, `package_checks.json`) | Weighted rubric, 28 scored candidates, top ten, sensitivity. Not a derivation. | reference-only | Archive copies of `selection.md` and `README.md` region; these six hash-match the pin after newline normalization. | none | archive-bytes | Fence. Bytes are kept as a frozen proposal record, not as theorems. |
| `meta/next_ten/README.md` | Dated notes: dead `docs/index/topics.md` citation; 2026-10-23 template correction that must not be regenerated over the ten packages. | absent | `atlas/archive/.../meta/next_ten/README.md` (25 lines). Pin is 46 lines and adds the 2026-10-23 section. | none | atlas | Archive copy is an older note. Pin text is not in Omega. |
| `meta/next_ten/*.py` (6: `make_packages.py`, `prototype.py`, `rank.py`, `render_selection.py`, `verify_packages.py`, `test_prompt_template.py`) | Package renderer, ranker, prototype, byte pin of package lists. | do-not-import | Archive `make_packages.py` opened at the template. It still cites `docs/index/topics.md` and `run_contract.md`. Pin template names repository folders and `CLAUDE.md`. `test_prompt_template.py` is pin-only. | none | none | No live Python. Archive generator is not this pin. |
| `01-remove-bare-term/` (20) | C19, parent seventh. Hypothesis: removing a bare term lets a nonempty result return to the empty beginning. Lean (`Seed` file, no extra namespace read): `removeBare`, `removeBare_wf`, `Step`, `Reach`, `two_step_cycle`, `empty_returns_in_two_steps`, `empty_state_in_degree_positive`, `falsifier_refuted`. | absent (lean); other files reference-only except 3 py do-not-import | `lean4/WitnessedDifference/IdentificationUndo.lean` header (tenth one-step bare criterion, source `lean4/Tenth/`, not this package). No `removeBare` or `two_step_cycle` in `lean4/`. Archive `Derivation.lean` newline-matches the pin. | none | lean4 for the derivation; archive-bytes for the matched record; none for py | Not reconstructed. Tenth `undone_identify_iff_bare` is a different claim. Fence blocks treating the archive Lean as an Omega theorem. |
| `02-relation-cross-guard/` (21) | C21, parent ninth. Hypothesis: a cross-relation guard breaks independent addition and can be bypassed by identification. Pin Lean theorems include `StepG.toStep9`, `ReachG.toReach9`, `blocked_pair_cannot_add`, `s_witness_blocks_s`, `reach_add_preserves_disjoint`, `overlapping_unreachable_by_additions`, `identification_bypasses_guard`. | partial | `lean4/WitnessedDifference/ObstructionProtocolWitnesses.lean` (module header and guard section). `dag/derivations/08_succession/der_96_obstruction_protocol_witnesses_refusal_memory_guard.md`. DAG node `DER-96`. Receipt header `dag/derivations/08_succession/lean_receipts/wdp_obstruction_protocol_witnesses_verification.json` (`verified`, 28 theorems, axioms `propext` and `Quot.sound`). Rust mutation gate `code/rust/checks/checks_g09/tests/test_obstruction_protocol_witnesses_mutations.rs` (compile-fail mutations of that Lean file, not a second model). | DER-96. Node parents opened in the derivation note: OWE-01, OWE-03, OWE-04, DER-88, DER-09, DER-95. No TFQ id. | lean4 | DER-96 does not replace the pin file. Guard is a side-condition on `PairExcessCost.Step`, not the pin's multiplicity `NDSt` / `Step9`. `blocked_pair_cannot_add` is not restated. Census and the round-3 count are not carried. `5` in `overlap_reached_from_empty` is one witness length, not a minimum. Archive prose, `model.py`, `evidence.py`, tests, and `MANIFEST.sha256` are a different snapshot (2026-10-19 correction and extra `cost.py` not in the pin). `Derivation.lean` itself newline-matches. |
| `03-given-first-change/` (19) | C09, parent ninth. Hypothesis: a given first change (one term, nothing asserted) shifts reachability and cost with no given assertion. Pin Lean: `root03`, `empty_not_reachable_from_root03`, `empty_not_result03`, `falsifier_refuted`, `hypothesis_supported_empty_excluded`. | absent | `lean4/WitnessedDifference/PairExcessCost.lean` `reach_criterion` (about line 990) and `empty_never_returned` (about line 1024), plus `oneTerm` / `two_changes_return`. Those are the ninth carrier (DER-88's module), not `root03`, and they do not state cost from the one-term state equals size minus 1. Archive `Derivation.lean` newline-matches. Archive `paper.md` and `adversarial_audit.md` do not (table shape and a bound count). | none for this package. DER-88 was opened only as a non-home. | lean4 for the derivation; archive-bytes for matched files; none for py | Parent unreachability of empty is not this package. Cost half and the falsifier-alignment claim are not in the opened Omega theorems. |
| `04-written-refusal/` (16) | C07, parent twentyfirst. Hypothesis: written sameness changes recorded refusal outcomes. Pin Lean ends at `#print axioms` after `writtenEq_refl`, `written_step_preserves_legal`, `refusal_invariant`, `adding_self_loop_refused`, `identify_given_refused`, `free_witness_distinct`, `anchored_witness_distinct`, `anchored_witness_same_card`, `anchored_witness_same_edges`, `anchored_witness_same_names`. | absent | Archive `Derivation.lean` opened. It is longer than the pin and adds, after the pin's end, `AtMost.weaken`, `atMost_stutter_iff`, `firstAt_stutter_iff`, `bounded_written_stutter_closure`, `bounded_written_stutter_first_discovery`, `nonidentity_extension_reaches_new`, `empty_relation_does_not_reach_new`. No `writtenEq_refl` or `refusal_invariant` in Omega `lean4/`. | none | lean4 | Archive Lean is not the pin. No Omega reconstruction of either text. |
| `05-refusal-memory/` (20) | C01, parent seventeenth. Hypothesis: a refusal record changes later reachability. Pin Lean: `HasLoop`, `LoopFree`, `Change`, `ObstructedM1`, `perform`, `RefusalSt`, `StepRM` (a `Type`), `ReachRM`, `refusal_preserves_state`, `refusal_accumulates_record`, `givenA`, `rootA`, `perform_unobstructed_loopfree`, `rootA_one_step_no_loop`, `two_step_reaches_loop`, `two_step_reaches_add_loop`, `two_attempt_difference`. | partial | Same DER-96 module, derivation note, DAG node, receipt, and rust mutation gate as package 02. | DER-96 (same parents). No TFQ id. | lean4 | Source `StepRM` is a `Type`; Omega's is a `Prop`. `refusal_preserves_state` and `refusal_accumulates_record` are not restated. General bounds replace the `givenA` instances. Census totals are not carried. `performed_within_double` is an upper bound with no converse (`attempts_exceed_changes`). Python and evidence stay do-not-import / reference-only. Pin `Derivation.lean` newline-matches the archive; that archive file is not the reconstruction. |
| `06-written-budget/` (19) | C04, parent ninth. Hypothesis: a state-carried budget of 4 changes reachable results. Pin Lean: `BStep.budget_eq`, `BReach.four_step_max`, `BReach.budget_zero_iff_four`, `BStep.not_step_at_zero`, `BReach.characterization`, `BReach.terms_le`. | absent | Grep of `lean4/**/*.lean` for `BReach` found nothing. `IncidenceBudgets.lean` and `FinitePrefixBudget.lean` are other budgets and were not taken as this package. Archive `Derivation.lean` newline-matches. | none | lean4 | No reconstruction. Name collision with unrelated budget modules is not a home. |
| `07-two-term-readings/` (15) | C05, parent eighteenth. Hypothesis: sameness by readings of at most two terms differs from written equality and from FREE rewriting. Pin Lean: `LocalEquiv`, `arb_equiv_bra`, `s_A_equiv_s_B`, `s_A_next_not_equiv_s_B_rem1` through `rem4`. | absent | No `LocalEquiv` in Omega `lean4/`. Archive `Derivation.lean` newline-matches. | none | lean4 | No reconstruction. |
| `08-record-order/` (18) | C25, parent sixteenth. Hypothesis: order of a leftover record changes which pair is admissible. Pin Lean: `mostRecentLeftover`, `isAdmissible`, `admitTop`, `witness_count_eq`, `witness_different_admissions`, `falsifier_refuted`. | absent | No `mostRecentLeftover` in Omega `lean4/`. Archive `Derivation.lean` newline-matches. Archive `paper.md` does not (a census cell differs). | none | lean4 | No reconstruction. The differing paper cell means the archive prose is not a pin copy. |
| `09-two-step-leftover/` (15) | C11, parent tenth. Hypothesis: allowing a two-step answer adds leftover outcomes beyond the one-step bare criterion. Pin Lean (`Problem09`): `RestoresInOne`, `RestoresInTwo`, `identify_two_step_iff_one_step`, `leftover_two_step_eq_one_step`, `falsifier_holds`. | absent | `IdentificationUndo.lean` has no `RestoresInTwo` or two-step leftover. It is the one-step tenth criterion. Archive `Derivation.lean` newline-matches. | none | lean4 | One-step tenth criterion is not this two-step package. The pin's `falsifier_holds` is not an Omega theorem. |
| `10-swap-as-change/` (20) | C17, parent ninth. Hypothesis: making the relation swap a change changes shortest paths. Pin Lean (`Seed.Problem10`), on aggregate `(n, total_r, total_s)`: `Step10`, `fewest_changes10_empty`, `Reach9.size_parity`, `reach9_swap_ge_two`, `swap_cost_reduction`, `what_does_not_follow_empty_cost_reduction`. | absent | No `swap_cost_reduction` or `fewest_changes10_empty` in Omega `lean4/`. `fewest_changes10` under the archive tenth `Compare.lean` is the ninth size minimum, not this fifth change. Archive `Derivation.lean` newline-matches. | none | lean4 | Swap-as-a-change is not carried. The tenth name `fewest_changes10` is a different theorem. |
| Ten `diff.patch`, seven `MANIFEST.sha256` except 02, evidence json/csv/txt that newline-match | Seed diffs and finite-check bytes. Not the only copy of a claim: each package also has `Derivation.lean` and a ledger. | reference-only | Hash-compared to the archive. Not opened line by line. | none | archive-bytes | A patch or digest is not a theorem. 02 `MANIFEST.sha256` is the exception and is absent (archive lists `cost_checks.json`, which the pin does not have). |
| Ten `prompt.md` | Retained proposal prompts. Still cite `docs/index/topics.md` in both trees. | reference-only | Pin and archive `01` prompt opened. Sole content difference: pin says `CLAUDE.md`, archive says `run_contract.md`. Same one-line shape on the other nine. | none | archive-bytes | Token rewrite only. Dead `docs/` citation remains in the pin prompts; the root README says not to regenerate them. |
| `meta/review/README.md` | Current replay recipe: `run_full_suite.py` over 25 evidence checks and 25 report writers; historical baseline is not that recipe; a plan test is not a receipt. | absent | Not in the archive tree. | none | atlas | Pin-only operator note. |
| `meta/review/SUMMARY.md`, `findings.md`, `gate_scope.md`, `reading_index.md`, `watchlist_decision.md`, `detector_design_notes.md`, `PR_A_BODY.md`, `PR_B_BODY.md` | Audit of 21 seeds. SUMMARY: baseline 51/51 at `53b319a`, repair suite 52/52 at `e5d02dd`, findings F001–F013. Gates do not transfer authority to a paper claim. | reference-only | Pin openings of SUMMARY, findings, gate_scope, reading_index, watchlist_decision, detector_design_notes. Newline-matched to the archive. | none | archive-bytes | Receipts and audit prose of other heads. Not next_ten theorems. Fence. |
| `meta/review/derivation_review.md`, `plan_2026-09-23.md` | Per-derivation audit table; 2026-09-23 plan moved out of the contract file. | reference-only | Both opened. Only difference from the archive is `CLAUDE.md` versus `run_contract.md`. | none | archive-bytes | Token rewrite. Not a derivation. |
| `meta/review/*.py` (8) | Suite runners, ledger and pin checkers, inventory. | do-not-import | Pin `run_full_suite.py` is 104 lines and extends the baseline; archive copy is 79 lines and is an older plan. `test_run_full_suite.py` is pin-only. Other scripts newline-match. | none | none | No live Python. The pin runner is not the archive runner. |
| `meta/review/*.{csv,json}` (2 csv, 3 json) plus `baseline/summary.json` and `repair_suite/summary.json` | 782-row claim index and suite summaries. | reference-only | Hash-matched. `baseline/summary.json` not read as a body. | none | archive-bytes | Indexes and exit summaries, not theorems. |
| `meta/review/baseline/` (51 logs + summary) | Historical 21-family suite at the head named in `gate_scope.md`. | reference-only | Grouped. Newline-normalized hash match for every log. Bodies not read. | none | archive-bytes | Logs of another head. Not claims. |
| `meta/review/repair_logs/` (23 logs) | Per-derivation build and report logs from the repair pass. | reference-only | Grouped. Hash-matched. Bodies not read. | none | archive-bytes | Same. |
| `meta/review/repair_suite/` (52 logs + summary) | Post-repair 52-command suite at `e5d02dd`. | reference-only | Grouped. Hash-matched. Bodies not read. | none | archive-bytes | Same. The pin `review/README.md` says this is not the later 25-family recipe. |

Pin texts counted absent because the archive copy is not this commit: `next_ten/README.md`; `02` `adversarial_audit.md`, `change_log.md`, `claim_ledger.md`, `paper.md`, `resolution.md`, `MANIFEST.sha256`; `03` `adversarial_audit.md`, `paper.md`; `04` `change_log.md`, `claim_ledger.md`, `paper.md`, `resolution.md`, `Derivation.lean`; `08` `paper.md`; `review/README.md`. Their `.py` siblings are do-not-import rather than absent.

## Next_ten Lean derivations with no Omega reconstruction

These eight pin files have no module under `lean4/` that cites them or restates their theorem names. Archive copies, where present, are fenced bytes, not reconstructions.

1. `01-remove-bare-term/derivation/Derivation.lean`. Bare-term removal as a change, and the two-step return `empty` to `oneTermBare` to `empty` (`two_step_cycle`, `empty_returns_in_two_steps`, `empty_state_in_degree_positive`). Not `IdentificationUndo`.
2. `03-given-first-change/derivation/Derivation.lean`. Unreachability of `empty` from `root03` only (`empty_not_reachable_from_root03`, `hypothesis_supported_empty_excluded`). Not `PairExcessCost.reach_criterion` or `empty_never_returned`. The cost shift is not a Lean theorem even in the pin file.
3. `04-written-refusal/derivation/Derivation.lean`. Written equality is literal identity, and refusal is the legal-step invariant (`refusal_invariant`, `identify_given_refused`, anchored and free witnesses). The archive file's extra stutter-closure theorems are not in the pin and are also not in Omega `lean4/`.
4. `06-written-budget/derivation/Derivation.lean`. `BReach.characterization`, `BReach.four_step_max`, `BStep.not_step_at_zero`.
5. `07-two-term-readings/derivation/Derivation.lean`. `LocalEquiv`, `arb_equiv_bra`, `s_A_equiv_s_B`, and the four removal non-equivalences.
6. `08-record-order/derivation/Derivation.lean`. Same pair counts, different admissible head (`witness_count_eq`, `witness_different_admissions`).
7. `09-two-step-leftover/derivation/Derivation.lean`. Two-step restoration does not add an outcome for the pin's aggregate metrics (`identify_two_step_iff_one_step`, `leftover_two_step_eq_one_step`, `falsifier_holds`).
8. `10-swap-as-change/derivation/Derivation.lean`. Swap is a fifth change on aggregate counts (`fewest_changes10_empty`, `reach9_swap_ge_two`, `swap_cost_reduction`).

Packages 02 and 05 are partial, not absent. What DER-96 does not reconstruct from them: the pin carriers; `StepRM` as a `Type`; `refusal_preserves_state`; `refusal_accumulates_record`; `blocked_pair_cannot_add`; the bounded censuses; any minimum for the guard.

## Assumptions

- Status `carried` is reserved for a living Omega reconstruction that was opened and matches the pin claim. A newline-matched file under `atlas/archive/.../genesis_ongoing/meta/` is a frozen byte copy (destination archive-bytes, status reference-only), not a carried derivation. Wave-report rows were not treated as homes.
- `partial` is only the two `Derivation.lean` files whose protocol statements were checked in `ObstructionProtocolWitnesses.lean` against the pin theorem names and the DER-96 statement.
- Python is do-not-import even when an archive copy exists.
- Logs are reference-only. Hash match after stripping CR was taken as the same text. Log lines were not read.
- The atlas rewrite of `CLAUDE.md` to `run_contract.md` was treated as a token change, not a different claim, for the ten prompts, `derivation_review.md`, and `plan_2026-09-23.md`.
- DER-88, DER-95, DER-09, DER-146 (as the IdentificationUndo node already known from the DAG text) are neighbouring carriers or a different theorem. They are not ids of these packages except where DER-96 lists DER-88, DER-95, and DER-09 as parents.
- No TFQ id was found for this `meta/next_ten`. A `next_ten_audit` string under contextuality research is a different corpus and was not mapped.
- The rust file `check_primitive_difference.rs` is named on the DER-96 node and was not opened. The mutation test that was opened does not implement the protocols; destination for DER-96 stays lean4, not rust.
- `meta/climbing/`, `meta/immune_system/`, `meta/README.md` beyond the fence, and `meta/review_log.md` were out of scope. `meta/README.md` was read once for the fence.

## Not opened

- Bodies of the 126 review logs, both suite `summary.json` files, `claim_audit.csv`, and `claim_audit_repair.csv`.
- Evidence json, csv, and txt inside the ten packages, except by hash. 02 `differential.json` was not read; the round counts in this report are not re-derived from it.
- Full proofs inside the eight absent `Derivation.lean` files. Theorem and definition names were taken from the declarations.
- `code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs`.
- Per-file paper sections beyond the names needed to identify the claim. Archive `04` `Derivation.lean` was read only far enough to see the extra declarations after the pin's last line.
- Whether the archive's extra 02 and 04 material matches some other H3V commit. It does not match this pin.

## Unresolved

- The archive is not one uniform ancestor or descendant of `e38945d`. Pin-only later text includes the 2026-10-23 README section, the folder-naming `make_packages.py` template, `review/README.md`, `test_run_full_suite.py`, and the longer `run_full_suite.py`. Archive-only or archive-longer text includes 02's 2026-10-19 correction and `cost.py`, and 04's stutter-closure theorems. Which commit those archive files came from was not determined.
- DER-96 leaves open whether refusal memory and the perform reading reach the same states up to repeats in the listings. That open item is the module's, not a mapping gap.
- Package 03's prose cost shift (cost from the one-term beginning equals size minus 1) was not searched past `reach_criterion` and `empty_never_returned`. No theorem with that statement was seen.
- `08` `paper.md` differs by a census cell. The Lean file matches. The numerical disagreement was not re-computed.
