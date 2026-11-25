# prose bundle for atlas/archive/040_genesis_ongoing/paper/sixteenth

Part 1. Unique sources: 3.

## `atlas/archive/040_genesis_ongoing/paper/sixteenth/change_log.md`

- original: `atlas/archive/040_genesis_ongoing/paper/sixteenth/change_log.md`
- sha256: `352175b1ff7fd939a37dff20dc3fee6d88aa4279cea94edf3df7bf37b800e439`
- words: 1041

```markdown
# Change log, sixteenth derivation

Each material change, and its reason. Newest last. Commits are on the branch
`worktree-sixteenth-derivation`.

1. **`run_contract.md` gained the sixteenth derivation's plan and stopping conditions,
   committed before any other work.** Reason: required by
   `prompt/sixteenth/prompt.md`. The earlier plans above it are unchanged.

2. **Layout: a new package `code/sixteenth/` importing from the earlier
   packages only what the feedback leaves intact; no earlier module is
   modified.** The state with its record is new (`state.py`); the record is
   modelled as a one-relation counted state on the same terms, so the fourth's
   `perform`, `rewrite` and the fifth's `remove`, `identify` act on it
   unchanged (reuse, not reproof). Defined afresh: the five changes and the
   admission, the exploration with its frontier and shortest-sequence counts,
   the potential and the cost rule, the mass, the carrying criterion and the
   search, the count with a third factor and the one-term closed form, the
   checks (`RecordCheck`, twelve disagreement fields), the statements, the
   two unchosen readings, the evidence writer. The reading notes are in
   `research/sixteenth/reading_the_seed.md`.

3. **`ci/check_mutation_bite.py` gained a sixteenth panel; `ci/check_definitional_citations.py`
   gained the sixteenth's record noun (`leftover`).** Reason: required by
   `prompt/sixteenth/prompt.md` (a panel of the same shape, one mutation per
   field); the noun makes the notion-mismatch signal apply to the sixteenth's
   ledger as it does to the tenth's to fifteenth's. Both are `ci/` files, not
   an earlier derivation's; recorded here because they are shared.

4. **Lean: a sixteenth library `Sixteenth` in the same Lake package, importing
   `Fifteenth`; the lakefile gained the target (recorded in
   `paper/change_log.md`).** Targets 1–5 of the plan closed: `RSt`, the five
   operations, `Step16`, `Reach16`, the maps to and from the ninth
   (`State.lean`, `Step.lean`); the same-relation identity and the
   other-relation witnesses (`State.lean`); the potential as the cost, the
   rise/fall count and "no fall on a shortest sequence" (`Cost.lean`); the
   mass invariant, the failure of the has-a-term criterion, the results, the
   cycles, admitting every leftover (`Reach.lean`); what survives
   (`Compare.lean`). Target 6 (`rename16`) was not attempted (ledger O6). A
   general lemma new to the repository, that a term added and identified away
   leaves a one-relation state as it was (`NSt.identify_addTerm`), was needed
   for the cycle at states without an assertion.

5. **Bounds.** 3 terms with 8 rounds, 4 with 7, 2 with 10 (the ninth ran 5
   with 8 and 3 with 9); reachability at 3 terms and 5 rounds along 7; the
   unchosen readings at 2 terms and 6 rounds. Reason: the results of round `k`
   are the states of potential `k`, about a third more than the ninth's at
   each round, and the reachability search on 431 649 pairs (3 terms, 6
   rounds) took two minutes, above the "minutes" budget when regenerated
   with `--check`; 27 889 pairs take seconds. Declared in `Plan` and in the
   paper (C8′).

6. **Watchlist pin for the sixteenth paper's final section.** The census
   gained `paper/sixteenth/paper.md` (hits of outside-theory terms in §14).
   Reason: the gate tracks every watched hit; the body of the paper has none.

7. **Lean: the operation, the change and the fall named `admit` are renamed
   `admitLeftover` (`RSt.admitLeftover`, `Step16.admitLeftover`,
   `Fall16.admitLeftover`); three proofs of `State.lean`, at which the build
   stopped with five errors, and two of `Cost.lean`, found on reading ahead
   of the build, are repaired; the build is re-run with its exit code read
   directly.** Reason: the receipt behind item 4 had been read through a
   shell pipe, which returns the exit code of its last filter and not of
   `lake build`, and the library did not compile. The word `admit` fails the
   scan of `code/xry/leanreport.py` on its own, whatever it names: the scan
   matches the bare word outside comments, while a theorem name such as
   `potential_admit` is one word to it and is unchanged. The repairs, none of
   which changes a statement: `mass_remove` names the relation of the other
   projection (the rewrite had matched the projection of the removed relation
   first, and `decide` was handed `false ≠ false`); `mass_identify` reads
   the fifth's `total_identify` through the naming map with `have` rather
   than `rw`, the fifth's statement being on the named state;
   `NSt.identify_addTerm` turns `0 ≠ m.M p` round to what `WF` takes and
   states its two `merge_of_ne` facts before using them;
   `eq_ofRSt_of_total_zero` reads the record of the embedding as `0` before
   `omega`, which does not unfold it; `leftOne_admit` unfolds `ara16`. Three
   linter warnings cleared (two unused simp arguments, an unused binder).
   Every theorem of `Sixteenth/Axioms.lean` reports within `propext`,
   `Classical.choice`, `Quot.sound`; the report,
   `evidence/sixteenth/lean_axioms.txt`, did not exist before this item.

8. **Ledger: the axiom column of D1, D2, D10, D11, R8, R10 and R11 corrected
   from "none" to "std".** Reason: those cells were written ahead of a report
   that did not exist. The regenerated report shows every theorem they cite
   depending on `propext` and `Quot.sound` — the definitions in their
   statements use `Function.update` on pairs of numbers, whose equality test
   carries both — and some on `Classical.choice`. No statement, proof or
   status changes.

9. **Watchlist pin actually regenerated for `paper/sixteenth/paper.md`.**
   Reason: item 6 records a pin the tree did not carry —
   `ci/prose_watchlist.json` had no entry for the sixteenth paper, and the
   gate (and `tests/test_prose_watchlist.py`) failed on the paper's two
   hits, both in §14. `--regen` added exactly that entry (two terms, once
   each; diff inspected); the body of the paper has none. Item 6 is left as
   written, being the record of what was claimed.

10. **The count of pairs the two mass invariants admit and the carrying
    criterion refuses no longer also requires the ninth's criterion; the
    docstring of `reach.py` no longer cites theorems that were not proved.**
    Reason: `write_reach` counted `mass_ok` and not `carries` only when the
    ninth's criterion also admitted the pair, so the three states with a
    term and mass 0 into the empty state (mass and diagonal mass both 0,
    no map into no terms) were left out. The published count was 4 224; it
    is 4 227. `alternatives_ok` now requires the drop reading's carrying
    criterion to disagree with search, as D14 states. `reach.py` cited
    `Reach16.diag_le` and a Lean sufficiency for an arbitrary carrying map;
    neither exists (O3, O4). Item 4's "targets 1–5 closed" is left as
    written; those two targets of item 4 in the plan were not closed.

## Whole-repo review repairs (2026-09-23)

- F010: printed two cited theorems, Reach16.swap and remove_add9, then regenerated the Lean report and manifest. No theorem statement changed.

```

## `atlas/archive/040_genesis_ongoing/paper/sixteenth/claim_ledger.md`

- original: `atlas/archive/040_genesis_ongoing/paper/sixteenth/claim_ledger.md`
- sha256: `75c35a0bee5fc45de9d76c6abbdec7ae248e0b4ea55a289e918c0eba02247551`
- words: 3145

```markdown
# Claim ledger, sixteenth derivation

Status: **given**, **chosen**, **derived**, **computed**, **refuted**, **open**
(see `paper/sixteenth/paper.md`). Lean names in namespace `Seed.Sixteenth` are in
`lean4/Sixteenth/`; names in `Seed.Ninth`, `Seed.Fourteenth` and `Seed.Seventh`
are the earlier derivations'. Axiom report: `evidence/sixteenth/lean_axioms.txt`;
"std" means the theorem depends on `propext`, `Classical.choice`, `Quot.sound`
only (some on a subset); "none" means no axioms. No `sorry`, `admit`, or
declared axiom occurs anywhere in `lean4/` (scanned by
`code/sixteenth/leanreport.py`).

The column **Re-check** says how a cited earlier result was re-checked from
the sixteenth seed and whether it *survives the record feeding back*: *no
change* (the statement mentions no record), *through the maps* (`RSt.toNDSt`,
`NDSt.ofRSt`, `Step16.proj`, `Add9.embed`, `Step9.embed`), *re-proved*,
*computed again* (the sixteenth exploration against the ninth's on the
empty-record results), *by construction* (definitional, disclosed), or "—" for
a claim new to this derivation.

## Given

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| G1, G2⁗, G3″, G6, G7, G11–G14 | The ninth seed, word for word | given | `diff` of `prompt/sixteenth/seed_prompt.md` against `prompt/ninth/seed_prompt.md` | — | 9:G* no change | a sentence of the sixteenth seed that differs elsewhere |
| G15′ | After every change, record what that change leaves; a leftover is written neither `xry` nor `xsy`; a recorded leftover `xℓy` may be admitted, adding the assertion `xry` or the assertion `xsy`; an unadmitted leftover is not an assertion | given | `prompt/sixteenth/seed_prompt.md`; `diff` against `prompt/fourteenth/seed_prompt.md` (one sentence replaced) | — | 14:G15 replaced | a sentence keeping the leftover inert, or admitting a merge writing |

## Chosen

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| C-R1 | A state is a ninth state with its record (a count of unadmitted leftovers per ordered pair); a removal records one leftover of its pair, additions record nothing, the merge writing is on the change and not admissible; an admission is a change of the fourth kind that consumes one leftover and adds `xry` or `xsy`; an identification carries the record with the terms (the merged counts add up); sameness rewrites all three functions | chosen | `code/sixteenth/state.py`, `code/sixteenth/changes.py`, `code/sixteenth/leftover.py`; Lean `RSt`, `RSt.remove`, `RSt.admitLeftover`, `RSt.identify`, `Step16` | — | 14:C-F1 kept for the writings; 9:C5⁗ applied to the record | a seed sentence keeping the record off the state, making admission free, or bounding a pair's leftovers |
| C-R2 | Unchosen, kept: the record is a set | chosen (unchosen) | `Reading.SET`; `alternatives.json` | — | — | — |
| C-R3 | Unchosen, kept: an identification drops the leftovers naming a merged term | chosen (unchosen) | `Reading.DROP`; `alternatives.json` | — | — | — |
| C8′ | Bounds: 3 terms / 8 rounds; 4 / 7; 2 / 10; log 2 / 3; reachability 3 / 5 along 7; alternatives 2 / 6, their reachability 2 / 5 along 8; counts to 4 terms and weight 8 | chosen | `code/sixteenth/evidence.py` `Plan`; `summary.json` `plan` | — | 9:C8′ lowered in terms, raised in the alternatives | — |

## Derived

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| D1 | Removing `xqy` and admitting its leftover back into `q` is the identity on the state, record included | derived + computed | Lean `remove_admit_same` (`remove_add9` on the ninth state, the record lowered back); `records.same_relation_not_identity` empty in every run (7 494 removals checked at 3 terms / 8 rounds); `given.json` `same_relation` | std | — (14:D6 fails by it, §9) | a removal whose leftover admitted back gives another state |
| D2 | Admitting the leftover into the other relation gives a result different from the start and from the direct addition; the two outcomes have the same ninth state | derived + computed; the last clause by construction | Lean `remove_admit_other_ne`, `remove_admit_other_ne_direct`; `remove_admit_other_st` is `rfl` (definitional, disclosed); `records.other_relation_same_as_start`, `other_relation_same_as_direct` empty (up to rewriting); `given.json` `other_relation` | std | — | a rewriting carrying the outcome onto the start or onto the direct addition |
| D3 | The fewest changes to a result is its potential, the size plus twice the record; every change moves the potential by exactly one, up for a term, a direct assertion and a removal, down for an admission and an identification; parity | derived + computed | Lean `potential_addTerm`, `potential_addAssertion`, `potential_remove`, `potential_admit`, `potential_identify`, `Step16.potential_step`, `Reach16.potential_le`, `fewest_changes16_lower`, `reach16_record`, `reach16_by_additions`, `fewest_changes16`, `Reach16.potential_parity`; `round_not_potential`, `potential_not_moved_by_one`, `direction_mismatch` empty in every run; `rounds_agreeing_with_unbounded_series` all true | std | 9:D4 re-proved: survives on the empty-record results (`fewest_changes16_of_empty_record`), fails off them (`ninth_cost_fails_off_empty_record`) | a result whose round is not its potential; a change moving it by other than one |
| D4 | No shortest sequence from the empty beginning admits or identifies; an assertion arriving by admission costs three changes where a direct addition costs one | derived + computed | Lean `Rise16`, `Fall16`, `Step16.rise_or_fall`, `ReachD.potential`, `Reach16.toReachD`, `no_fall_on_shortest16`, `admission_costs_three`; `count_shortest_sequences16` refuses a round-raising change that lowers the potential; `given.json` `admission_costs_three` (potentials `0, 1, 2, 3, 2` along the route) | std | 9:D4(vi) re-proved: fails as "additions only", survives as "no fall" | a shortest sequence from the empty state containing an admission |
| D5 | The mass (both totals plus the record) never falls along a change; the has-a-term criterion fails; reachability among the states with a term is one-way | derived + computed | Lean `mass_addTerm`, `mass_addAssertion`, `mass_remove`, `mass_admit`, `mass_identify`, `Step16.mass_le`, `Reach16.mass_le`, `has_term_criterion_fails16`, `one_way16`; `records.mass_fell`, `diagonal_mass_fell` empty in every run; `given.json` `mass` | std | 9:D8, 9:D9 re-proved: do not survive (witness `ara` → one term) | a change lowering the mass; a sequence from `ara` once to the one-term state asserting nothing |
| D6 | A result reaches another exactly when the first is empty or some map of its terms into the other's carries at most each pair's mass onto it | computed (the criterion against search); necessity derived through the mass, sufficiency from the empty state and by admitting every leftover | `code/sixteenth/reach.py` `carries`; `reach_bound3_rounds5.csv`, `summary.json` `reachability` (`criterion_agrees_with_search` on 27 889 pairs; 17 624 pairs the ninth admits and this seed refuses; none the reverse; 4 227 pairs the two invariants admit and the criterion refuses); Lean `Reach16.mass_le`, `reach16_by_additions`, `reach16_admit_all` | std | 9:D8 computed again: the ninth's criterion admits every pair this seed admits and more | a pair the criterion admits with no sequence within a larger bound, or the reverse |
| D7 | The record grows without bound; the one-term results of round `k ≥ 1` number `(⌊(k−1)/2⌋+1)(⌈(k−1)/2⌉+1)` | computed (closed form checked against the exploration and the series in every run) | `code/sixteenth/orbits.py` `one_term_round_count`; `one_term_rounds_equal_closed_form` true in every run; `counts.csv` | — | 9:D11 replaced (the one-term count `k` does not survive) | a round whose one-term results differ from the closed form |
| D8 | Every well-formed state is a result; the ninth's results are exactly the empty-record results at the ninth's rounds and sequence counts; results are jointly free with any record; the count is the orbit count with a third factor `1/(1 − x^{2L})`, its record-free part the ninth's, not a product from two terms on | derived + computed | Lean `result16_iff`, `results_ninth_iff16`, `ninth_round_survives`, `results_pair16`, `leftOne_is_new`; `explored_equals_independent_count`, `ninth_derivation.empty_record_results_are_the_ninth_results` true in every run (7 271 / 2 301 / 6 526 empty-record results); `counts.csv`, `empty_record_counts_are_the_ninth_counts`, `count_exceeds_product_for_two_or_more_terms` | std | 9:D5 re-proved with any record; 9:D10 computed again as the record-free part | a well-formed state the exploration misses; a ninth result at another round; an explored count off the series |
| D9 | The feedback does not terminate: remove-then-admit is a two-change cycle at every state with an assertion, a term added and identified away at every state with a term; the ninth's add-then-remove is not a cycle | derived + computed | Lean `cycle2_assert16`, `admit_remove_unbounded`, `cycle2_16`, `identify_addTerm16`, `NSt.identify_addTerm`, `Reach16.unbounded`, `add_remove_ne`, `add_remove_st`; `results_with_a_two_change_cycle` = results − 1 in every run; `given.json` `cycles` | std | 9:D9's cycle survives with other changes; 9:D9's witness (add then remove) does not | a state with a term and no two-change cycle; a bound on the length of sequences to a result |
| D10 | The record is a count per pair carried by the state, not raised by any addition, lowered only by an admission, raised only by a removal; it is not an assertion | derived (the record's moves) + by construction (its place in the state, C-R1) | Lean `record_not_raised_by_addition` (`rfl`, definitional, disclosed), `record_moved_only_by_removal_and_admission`, `admitted_leftover_is_the_assertion`; `given.json` `direct_additions_that_change_the_record` empty | std | 14:D7 re-examined: fails as "not a third multiplicity", survives as "not a third relation" | a change of the four kinds other than a removal raising the record |
| D11 | A leftover left by a removal in `r` is admitted into `s`; the record of a removal does not depend on the relation | derived + by construction (the second clause is `rfl`, disclosed) | Lean `r_leftover_admitted_into_s`; `record_names_no_relation` (definitional); `given.json` `the_fourteenth_witness` (`asb` twice) | std | 14:D5 by construction, now with force | a removal in `r` whose leftover is not admissible into `s` |
| D12 | The exchange of the two relations is a symmetry of the results, the potential and the mass; the record is unchanged by it | derived + computed | Lean `Step16.swap`, `Reach16.swap`, `result16_swap`, `exchange_symmetry16`, `potential_swap`; `given.json` `exchange_keeps_the_record`; `results_*.csv` column `exchange` | std | 9:D16 re-proved | a result whose exchange is not a result |
| D13 | Every change projects to a change of the ninth on the ninth state, an admission to a direct addition; additions and identifications of the ninth embed; a removal of the ninth embeds into a state with one leftover recorded; well-formedness, a term, the first change and the one-way exit from the empty state are as the ninth's | derived | Lean `Step16.proj`, `Reach16.proj`, `Add9.embed`, `AddReach9.embed`, `Step9.embed_identify`, `Step9.embed`, `Step16.wf`, `Step16.nonempty_out`, `Step16.nonempty`, `Reach16.nonempty`, `first_change_adds_term16`, `reach16_empty_iff` | std | 9:D1, 9:D2, 9:D6 through the maps and re-proved | a change of the sixteenth with no ninth projection |
| D14 | Under C-R2 the same-relation identity fails; under C-R3 it holds and the ninth's has-a-term criterion agrees with search on every pair, the carrying criterion not | computed | `alternatives.json` (`same_relation_identity_failures` 10 / 0; `reachability`); `given.json` `set_reading` | — | 9:D8 computed again under C-R3: survives there | a set-reading removal whose admission is the identity everywhere; a C-R3 pair disagreeing with the ninth's criterion |

## Computed

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| K1 | Results within the bounds: 10 697 (3 terms, 8 rounds; by terms 1 / 70 / 2 749 / 7 877), 3 033 (4 terms, 7 rounds), 15 561 (2 terms, 10 rounds); of which with an empty record 7 271 / 2 301 / 6 526 = the ninth's; every count equals the independent count; totals by terms up to weight 8: 1, 95, 15 435, 523 915, 5 443 147 | computed | `summary.json`, `results_*.csv`, `counts.csv` | — | 9:K1 computed again as the empty-record part | regeneration gives other numbers |
| K2 | Results per round: 3 terms 1, 1, 3, 9, 32, 121, 490, 1 994, 8 046; 4 terms 1, 1, 3, 9, 33, 125, 529, 2 332; 2 terms 1, 1, 3, 8, 28, 85, 260, 692, 1 742, 4 005, 8 736 (the series with at most two terms); without bound 1, 1, 3, 9, 33, 126, 534, 2 376, 11 285, 56 345, 294 522 | computed | `rounds_*.csv`, `summary.json` | — | 9:K2 computed again (column `new_results_of_the_ninth_seed_within_bound`) | regeneration gives other numbers |
| K3 | Attempts: 53 993 / 13 165 / 97 864, of which admissions 1 472 / 290 / 8 268, every one performed, equal to the formula; changes checked 52 420, among them removals 7 494 / 1 584 / 22 020, checked 52 420 / 13 121 / 91 135, raising 45 202 / 11 403 / 76 138, lowering 7 218 / 1 718 / 14 997 | computed | `summary.json` (`records`) | — | 9:K3 with the admissions added | a run whose totals differ |
| K4 | Full log of 22 attempts at 2 terms and 3 rounds, every one performed, the first the term, each with its leftover writing and whether it is admissible on the outcome | computed | `attempts_bound2_rounds3.jsonl` | — | 9:K4 same shape | an attempt recorded as anything but performed |
| K5 | Frontier: one entry per result with `N` terms whose changes were attempted (1 573 / 44 / 6 729); results of the last round awaiting: 8 046 (190 340 changes), 2 332 (56 754), 8 736 (132 904) | computed | `frontier_*.csv`, `summary.json` | — | 9:K5 computed again | a frontier result with other counts |
| K6 | Reachability within 3 terms and 5 rounds: 10 099 of 27 889 ordered pairs reachable, 596 unordered pairs both ways; the criterion agrees with the search on every pair; the ninth's criterion admits 27 723 | computed | `reach_bound3_rounds5.csv`, `summary.json` (`reachability`) | — | 9:K8 computed again | a disagreement |
| K7 | Shortest sequences: totals 7 665 306 / 516 931 / 163 062 241; 18 / 17 / 21 results with one; every count exact | computed | `results_*.csv`, `summary.json` | — | 9:K7 computed again | a count not exact within the bound |
| K8 | Statements: none of the forty-six about a state holds in every result; none of the six about a change holds of every change | computed | `follows_*.csv`, `summary.json` | — | 9:D14 survives | a statement holding everywhere other than a tautology |
| K9 | Evidence is regenerable: a fresh run reproduces every computed file of `evidence/sixteenth/` byte for byte | computed | `python code/generate_sixteenth.py --check` | — | — | a `--check` reporting a difference |
| K10 | Tests of `code/sixteenth/` plus the fifteen earlier derivations; line and branch coverage of all of `code/` above the gate, every evidence module fully covered; `mypy --strict` clean; the prose watchlist clean, the sixteenth paper's hits in §14; the vacuous-check, definitional-citation and mutation-bite gates clean, the last with a sixteenth panel of twelve fields each biting | computed | `python -m pytest`; `python code/xry/gate.py coverage.json`; `python -m mypy`; `python ci/check_prose_watchlist.py`; `python ci/check_vacuous_checks.py`; `python ci/check_definitional_citations.py`; `python ci/check_mutation_bite.py` | — | — | a failing gate |

## Refuted

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| R1 | A change other than adding a term on the empty state | refuted | D13 (`first_change_adds_term16`) | std | 9:R1 re-proved | — |
| R2 | Reaching the empty state from a state with a term | refuted | D13 (`reach16_empty_iff`) | std | 9:R2 re-proved | — |
| R3 | A sequence to a result shorter than its potential; a shortest sequence with an admission | refuted | D3, D4 (`fewest_changes16_lower`, `no_fall_on_shortest16`) | std | 9:R3 re-proved with the record | — |
| R4 | A well-formed state that is not a result | refuted | D8 (`result16_iff`) | std | 9:R4 re-proved | — |
| R5 | A change that keeps the potential | refuted | D3 (`Step16.potential_step`) | std | 9:R5 re-proved | — |
| R6 | The size as the fewest changes off the empty-record results | refuted | D3 (`ninth_cost_fails_off_empty_record`) | std | 9:D4 does not survive there | — |
| R7 | The has-a-term criterion; mutual reachability among the states with a term | refuted | D5 (`has_term_criterion_fails16`, `one_way16`) | std | 9:D8, 9:D9 do not survive | — |
| R8 | The ninth's add-then-remove as a cycle; a bound on the feedback | refuted | D9 (`add_remove_ne`, `admit_remove_unbounded`) | std | 9:D9's witness does not survive | — |
| R9 | The count as the ninth's count times the record's, from two terms on | refuted | D8 (`count_exceeds_product_for_two_or_more_terms`) | — | 9:R12's shape | — |
| R10 | Clearing a leftover is not one of the four kinds | refuted | D10 (`clearing_is_a_kind16`) | std | 14:D6 does not survive | — |
| R11 | An admission raises the record, or a direct addition changes it | refuted | D10 (`record_moved_only_by_removal_and_admission`) | std | — | — |

## Does not follow

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| N1 | Anything about the asserting (forty-two ninth statements read on the ninth state) or about the record (empty; something recorded; a recorded pair asserted; every recorded pair unasserted) | do not follow (computed witnesses) | `follows_*.csv` | — | 9:N1 survives | a listed witness not being a result |
| N2 | That a change leaves nothing, a pair, a merge, an admissible writing, or is an admission | do not follow (computed witnesses) | `change_statements_that_do_not_follow` | — | 14:K2 with the admission added | — |
| N3 | That the two mass invariants decide reachability | refuted (4 227 pairs) | `summary.json` (`ordered_pairs_the_two_mass_invariants_admit_and_the_criterion_refuses`) | — | — | — |
| N4 | That a result is reached by finitely many sequences | refuted (D9) | Lean `Reach16.unbounded` | std | 9:N4 survives | — |

## Open

| ID | Statement | Status | Evidence | Axioms | Re-check | What would settle it |
|---|---|---|---|---|---|---|
| O1 | Results beyond the declared bounds | open: the frontier exported; the series gives every round | `frontier_*.csv`, `counts.csv` | — | 9:O2 | a larger run |
| O2 | A reachability criterion for the set reading C-R2 | open: neither the ninth's nor the carrying criterion agrees with search | `alternatives.json` | — | — | a criterion agreeing with search |
| O3 | The sufficiency half of the carrying criterion in Lean | open: computed on 27 889 pairs; necessity in Lean through the mass | `summary.json` (`reachability`); Lean `Reach16.mass_le` | — | — | the Lean proof |
| O4 | The diagonal mass in Lean | open: computed (`diagonal_mass_fell` empty) | `summary.json` | — | — | the Lean proof |
| O5 | A closed form for the shortest-sequence counts with two or more terms | open: exact counts within the bounds | `results_*.csv` | — | 9:O1 | a formula |
| O6 | Changes commute with rewriting (`rename16`) in Lean | not attempted in Lean; the sameness is implemented and every check is up to it | `code/sixteenth/state.py` `canonical16` | — | 9:D7 not carried over | the Lean proof |

```

## `atlas/archive/040_genesis_ongoing/paper/sixteenth/paper.md`

- original: `atlas/archive/040_genesis_ongoing/paper/sixteenth/paper.md`
- sha256: `43594bd5a4d23828f0442451c185efe98c844bbcaa722435112272d23211e625`
- words: 5382

```markdown
# What follows once a recorded leftover feeds back into the state

Sixteenth derivation. Input: `prompt/sixteenth/seed_prompt.md`. Task:
`prompt/sixteenth/prompt.md`. Claim IDs refer to `paper/sixteenth/claim_ledger.md`;
an ID written `9:D4` refers to the ninth derivation's ledger
(`paper/ninth/claim_ledger.md`), `14:D5` to the fourteenth's
(`paper/fourteenth/claim_ledger.md`). Lean names in the namespace
`Seed.Sixteenth` are in `lean4/Sixteenth/`; names in `Seed.Ninth` and
`Seed.Fourteenth` are the ninth's and the fourteenth's. The axiom report for
every theorem cited here is `evidence/sixteenth/lean_axioms.txt`. Computed
files are in `evidence/sixteenth/`, written by `python code/generate_sixteenth.py`.

Every notion below carries one source status: **given**, **chosen**,
**derived**, **computed**, **refuted**, **open**.

Where a result of an earlier derivation is used it is cited and re-checked
from the sixteenth seed, and the re-check says whether the result *survives
once the record feeds back*. The re-check is one of: *(no change)* the
statement mentions no record; *(through the maps)* a sixteenth state projects
to a ninth state (`RSt.toNDSt`, the record forgotten) and a ninth state embeds
as a sixteenth state with an empty record (`NDSt.ofRSt`), every change of the
sixteenth projecting to a change of the ninth (`Step16.proj`) and every
addition or identification of the ninth embedding (`Add9.embed`,
`Step9.embed_identify`) — but a removal of the ninth embeds only into a state
carrying one recorded leftover (`Step9.embed`); *(re-proved)* proved afresh for
states with a record; *(computed again)* the sixteenth exploration compared
with the ninth's at the same bound on the results with an empty record.

A claim of the tenth to fifteenth derivations that held *by construction*
because the record sat off the result is re-examined here (§9): the record is
now in the state, so "not a third multiplicity, not an assertion, not a change"
are no longer free.

## 0. Findings in brief

1. The sixteenth seed is the fourteenth with one sentence changed: a recorded
   leftover `xℓy` may be admitted, adding the assertion `xry` or the assertion
   `xsy`; an unadmitted leftover is not an assertion. The unadmitted leftovers
   must therefore be carried by the state (C-R1): a state is a ninth state
   together with its *record*, a count of unadmitted leftovers per ordered
   pair; an admission is a change of the fourth kind (adding an assertion),
   performed by admitting.
2. **Removing an assertion and admitting its leftover into the same relation
   is the identity** on the state, record included (D1, Lean
   `remove_admit_same`; 0 failures on the 7 494 removals checked within 3
   terms and 8 rounds). **Admitting it into the other relation is a result
   different from the start and from the direct addition** (D2,
   `remove_admit_other_ne`, `remove_admit_other_ne_direct`): its ninth state is
   the direct addition's (`remove_admit_other_st`); no *ninth* state is new —
   what is new is the pairing with an emptier record.
3. **The feedback does not terminate.** A removal followed by the admission of
   its leftover into the same relation is a two-change cycle at every state
   with an assertion (D9, `cycle2_assert16`, `admit_remove_unbounded`); a term
   added and identified away is one at every state with a term (`cycle2_16`);
   the record is unbounded (D7: the results of round `k` with one term number
   `(⌊(k−1)/2⌋+1)(⌈(k−1)/2⌉+1)`, every larger record in reach). A finite
   bound on terms and rounds is declared (C8′), the frontier exported, and
   completeness within it certified by an independent count (D8).
4. **The cost of a result is its potential, the ninth's size plus twice its
   record** (D3, `fewest_changes16`): a term, a direct assertion and a removal
   raise the potential by one, an admission and an identification lower it by
   one. **No shortest sequence from the empty beginning admits or identifies**
   (D4, `no_fall_on_shortest16`): an assertion that arrives by admission costs
   three changes where a direct addition costs one (`admission_costs_three`).
   The ninth's cost survives exactly on the results with an empty record
   (`fewest_changes16_of_empty_record`) and fails off them
   (`ninth_cost_fails_off_empty_record`: one term with one leftover recorded
   costs 3 against size 1).
5. **The mass — both totals plus the record — never falls** (D5,
   `Reach16.mass_le`), so the ninth's has-a-term criterion fails: `ara` once
   never returns to the one-term state asserting nothing
   (`has_term_criterion_fails16`), and reachability among the results with a
   term is one-way again (`one_way16`). What decides reachability is that the
   mass is *carried*: a result reaches another exactly when the first is empty
   or some map of its terms into the other's terms sends at most each pair's
   mass onto it (D6, computed: the criterion agrees with breadth-first search
   on all 27 889 ordered pairs of the 167 results within 3 terms and 5 rounds;
   the ninth's criterion admits 17 624 of those pairs and this seed refuses
   them, never the reverse).
6. **The results are every well-formed state** — a ninth state with any
   record over its terms (D8, `result16_iff`); the ninth's results are exactly
   those with an empty record, at the ninth's rounds and with the ninth's
   shortest-sequence counts (`results_ninth_iff16`, `ninth_round_survives`;
   computed again on 7 271 results). The count is the orbit count with a third
   factor `1 / (1 − x^{2L})` per cycle of pairs (D8): 10 697 results within 3
   terms and 8 rounds against the ninth's 7 271; it is not a product of the
   ninth's count and the record's (76 against 68 with two terms at weight 3).
7. **What survives** (§9): the ninth's results (as the empty-record results),
   jointly free results, the one-way exit from the empty state, the exchange
   symmetry, and the size as the cost on the empty-record results survive; the
   size as the cost in general, the has-a-term criterion, mutual reachability
   among the states with a term, and the add-then-remove cycle fail. Of the
   fourteenth: "leftover of `r` is leftover of `s`" survives and gains force
   (it is what admits an `r` leftover into `s`); "an unadmitted leftover is not
   an assertion" survives with that qualifier and no further; "clearing
   leftover is not one of the four kinds" fails (an admission clears a leftover
   and is a change of the fourth kind); "leftover is not a third multiplicity"
   is re-examined: the record is a count per pair in the state, but it is not
   a third relation — no addition raises it, only a removal does, and only an
   admission lowers it.

## 1. What the seed gives

| ID | Given |
|---|---|
| G1, G2⁗, G3″, G6, G7, G11–G14 | The sentences of the ninth seed, word for word (`diff` against `prompt/ninth/seed_prompt.md`) |
| G15′ | After every change, record what that change leaves. A leftover is written neither `xry` nor `xsy`. A recorded leftover `xℓy` may be admitted, adding the assertion `xry` or the assertion `xsy`; an unadmitted leftover is not an assertion. |

The `diff` against `prompt/fourteenth/seed_prompt.md` replaces one sentence
("A leftover is not an assertion and is not an answer.") by the last of G15′;
nothing else changes.

## 2. Notions and their sources

| Notion | Source | Note |
|---|---|---|
| term, assertion `xry` or `xsy`, multiplicity, empty beginning, four kinds | given (ninth) | the ninth state is the state part, `RSt.st` |
| a leftover recorded after every change, written neither `xry` nor `xsy` | given (G15′) | the fourteenth's writing, reused |
| a recorded `xℓy` may be admitted, adding `xry` or `xsy` | given (G15′) | the feedback |
| an unadmitted leftover is not an assertion | given (G15′) | the record is kept apart from the two multiplicity functions |
| the record: a count of unadmitted leftovers per ordered pair, carried by the state | chosen (C-R1) | the two unchosen readings C-R2, C-R3 kept and computed |
| an admission is a change of the fourth kind, performed by admitting; it consumes the leftover | chosen (C-R1) | refused alternatives in §3 |
| a removal records one leftover of its pair; additions record nothing | derived from G15′ + 14:C-F1 | `leftover_of16` |
| the merge writing of an identification is not admissible | derived (it is not written `xℓy`) | recorded on the change, as 14:C-F1 |
| an identification carries the record with the terms | chosen (C-R1) | the fifth's reading on the record |
| the potential `size + 2·record` as the cost | derived (D3) | Lean |
| the mass `Σ r + Σ s + record`, never falling | derived (D5) | Lean |
| the carrying criterion for reachability | computed (D6); necessity derived | Lean for the mass; search for the criterion |
| the results: every well-formed state; the count with a third factor | derived (D8) + computed | Lean, orbit count |
| the same-relation identity; the other-relation result | derived (D1, D2) | Lean |
| the feedback does not terminate | derived (D9) | Lean |
| the record as a third relation | refuted (D10) | not raised by any addition |
| the maps to and from the ninth: every change projects, additions and identifications embed, a removal embeds with one leftover recorded | derived (D13) | Lean |
| the exchange of the relations as a symmetry | derived (D12) | Lean |
| the criterion of the set reading C-R2 | open (O2) | neither the ninth's nor the carrying criterion |

## 3. Readings that had to be chosen

**C-R1 (chosen).** A state is a ninth state (9:C1′) together with its record:
for every ordered pair of its terms, how many leftovers `xℓy` are recorded and
not admitted. Each removal records one leftover ("record what that change
leaves" is said of every change, so two removals of a pair record two); an
addition records nothing (14:C-F1, kept); an identification's merge writing is
recorded on the change and is not admissible, since it is not written `xℓy`.
An *admission* of a recorded `xℓy` into `r` or into `s` is a change: it adds
the assertion, which is the fourth kind; it consumes the leftover, which is
then the assertion it added; it leaves nothing. The leftover names no relation
(14:D5), so a leftover left by a removal in `r` may be admitted into `s`. An
identification replaces both terms by one in the record as in every
assertion, the record of the merged pairs adding up (the fifth's reading,
9:C5⁗, applied to the record). Two results are the same when one rewriting of
the terms carries the two relations and the record together (9:C4 on three
functions). The attempt order, fewest additions first: identifications,
removals in `r`, in `s`, a term, the direct additions in `r`, in `s`, then
the admissions in `r`, in `s` (an admission adds an assertion and is listed
after the direct additions); the order fixes the log only, the rounds being
the potential (D3).

**C-R2 (unchosen, kept, computed).** The record is a set: a pair is recorded
or not, and a second removal of a recorded pair records nothing new. §10.

**C-R3 (unchosen, kept, computed).** An identification drops the leftovers
naming either merged term instead of carrying them. §10.

**Set aside, with the sentence that refuses each.** *Admission is not a
change*: it adds the assertion `xry`, and adding an assertion is one of the
four kinds (G6, G15′). *An admitted leftover stays recorded and may be admitted
again*: an unadmitted leftover is not an assertion, so an admitted one is the
assertion it added, and a second admission would add an assertion from no
leftover. *The merge writing is part of the result*: the fourteenth's C-F2,
cited (14:D12); it multiplies results by inert data that no change can act on,
and is not recomputed.

C3, C5⁗, C6, C8′, C9 of the ninth paper, unchanged in kind. Bounds used here
(C8′): 3 terms with 8 rounds; 4 terms with 7; 2 terms with 10; full attempt
logs at 2 terms and 3 rounds; reachability by search among the results of 3
terms and 5 rounds along the changes among those of 7 rounds; the unchosen
readings at 2 terms with 6 rounds, their reachability at 5 rounds along 8;
independent counts up to 4 terms and weight 8. Every run completes in seconds;
the seed's 100 rounds do not (the results of round 10 with two terms number
8 736, and every round is a level set of the potential, D3).

## 4. The same relation, and the other

**D1.** Removing `xqy` and admitting the leftover it records back into `q` is
the identity on the state, record included. Lean `remove_admit_same`: the
ninth state returns by `remove_add9` (the multiplicity rises to what it was),
and the record by lowering the count it had raised. Computed: on every
removal within 3 terms and 8 rounds — 7 494 removals among the 52 420
changes checked — the outcome of the admission is the state removed from
(`records.same_relation_not_identity` empty in every run); `given.json`
`same_relation`.

**D2.** Admitting the leftover into the other relation is a result different
from the start (Lean `remove_admit_other_ne`: the other relation's
multiplicity of the pair is one higher) and different from removing then
adding directly (`remove_admit_other_ne_direct`: the record differs by one
leftover); computed up to rewriting on every removal within the bounds
(`other_relation_same_as_start`, `other_relation_same_as_direct` empty). The
two outcomes have the same ninth state (`remove_admit_other_st`, by
construction). So no ninth state is new: every result's ninth state is a
result of the ninth (D8), and what admission into the other relation gives
is that ninth state *with an emptier record* — `ara` removed and admitted into
`s` is `asa` with nothing recorded, where removing then adding `asa` directly
is `asa` with `aℓa` recorded (`given.json` `other_relation`).

**D11.** A leftover left by a removal in `r` is admitted into `s`: on `arb`
and `asb` each once, removing `arb` records `aℓb`, which admitted into `s`
gives `asb` twice (Lean `r_leftover_admitted_into_s`, `given.json`
`the_fourteenth_witness`). The record of a removal does not depend on the
relation removed from (`record_names_no_relation`, by construction).

## 5. The cost

**D3.** The fewest changes from the empty beginning to a result is its
potential, the ninth's size plus twice its record. Lean: every change moves
the potential by exactly one — up for a term (`potential_addTerm`), a direct
assertion (`potential_addAssertion`) and a removal (`potential_remove`: the
multiplicity falls by one, the record rises by one), down for an admission
(`potential_admit`) and an identification (`potential_identify`; both totals
and the record are kept, one term is lost) — so a result reached in `n`
changes has potential at most `n` (`Reach16.potential_le`,
`fewest_changes16_lower`); and the empty state reaches every well-formed
state in exactly its potential (`reach16_by_additions`): the ninth's additions
to the ninth state (9:D4 through the embedding, `AddReach9.embed`), then an
addition and a removal for every recorded leftover (`reach16_record`). Both
in `fewest_changes16`. Computed: the round of every result is its potential
(`round_not_potential` empty in every run); every change within the bounds
moves the potential by exactly one in the direction its kind says
(`potential_not_moved_by_one`, `direction_mismatch` empty); the results of
round `k` within `N` terms, for `k ≤ N`, equal the unbounded count of the
states of potential `k` (`rounds_agreeing_with_unbounded_series`); the
potential and the length of a sequence have a fixed parity
(`Reach16.potential_parity`).

**D4.** No shortest sequence from the empty beginning admits or identifies.
Lean: a sequence counted with its *falls* (admissions and identifications,
`ReachD`) satisfies potential-at-the-end + 2·falls = length
(`ReachD.potential` from the empty state), so a sequence of length the
potential has no fall (`no_fall_on_shortest16`). Hence an assertion that
arrives by admission costs three changes (add, remove, admit) where a direct
addition costs one: `ara` is two changes from the empty state, four through
its leftover, and every sequence of length two to it admits nothing
(`admission_costs_three`; `given.json` `admission_costs_three`, the
potentials along the route `0, 1, 2, 3, 2`). Between results an admission
can be the only route: the identity of D1 is a state with a leftover reaching
the state without it, which no addition and no removal can do (the record is
lowered only by an admission, `record_moved_only_by_removal_and_admission`).

**What survives of the ninth's cost.** On the results with an empty record
the potential is the size, so the ninth's fewest changes survive there
(`fewest_changes16_of_empty_record`, `ninth_round_survives`); off them it
fails: one term with `aℓa` recorded costs three changes, its ninth size being
one (`ninth_cost_fails_off_empty_record`). Computed: `ninth_seed_cost_of_the_state`
equals `fewest_changes_by_formula` in `results_*.csv` exactly on the rows with
`nothing_recorded`.

## 6. The mass, and reachability

**D5.** The mass — both totals plus the record — never falls along a change:
a removal moves one unit from a multiplicity into the record (`mass_remove`),
an admission moves it back (`mass_admit`), an identification adds up
(`mass_identify`), a term leaves it (`mass_addTerm`), a direct assertion
raises it (`mass_addAssertion`). Lean `Step16.mass_le`, `Reach16.mass_le`.
Computed: `mass_fell` empty on every change within the bounds, and so is
`diagonal_mass_fell` (the mass on the pairs `(x, x)`; computed only, not in
Lean). Consequences in Lean: **the has-a-term criterion does not survive** —
`ara` once reaches the one-term state asserting nothing under the ninth seed
(9:D8) and never here, its mass 1 being above 0
(`has_term_criterion_fails16`); reachability among the results with a term is
**one-way** again (`one_way16`), where the ninth had it mutual (9:D9).

**D6 (computed; necessity derived).** A result reaches another exactly when
the first is empty, or there is a map of the terms of the first into the terms
of the second under which every pair of the second receives at most its own
mass (the *carrying* criterion, `sixteenth.reach.carries`). Why: along one
change the mass of a pair is kept by a removal and an admission, raised by a
direct addition, and added up over the merged pairs by an identification, and
a term is never lost except by merging; conversely such a map is realised by
identifying the terms it merges, adding the terms it misses, and then, pair by
pair, removing every assertion, adding the missing mass directly, removing it,
and admitting the wanted multiplicities. The computed form: the criterion
agrees with breadth-first search along the changes on every one of the 27 889
ordered pairs of the 167 results within 3 terms and 5 rounds
(`reach_bound3_rounds5.csv`, `summary.json` `reachability`); 10 099 pairs are
reachable, 17 790 not, 596 unordered pairs both ways. The ninth's criterion
admits 27 723 pairs (all but the 166 into the empty state); of them 17 624
this seed refuses, and it admits none the ninth refuses. The two mass
invariants alone (the mass and its diagonal part) admit 4 227 pairs the
criterion refuses — the criterion is finer than the invariants. In Lean: the
necessity through the mass (`Reach16.mass_le`), sufficiency from the empty
state (`reach16_by_additions`), from a state to the embedding of a ninth state
by admitting every leftover (`reach16_admit_all`), and the general sufficiency
not formalised (O3).

## 7. Termination, and the record's growth

**D9.** The feedback does not terminate: a leftover can be admitted and
re-removed without bound. Lean: removing an assertion and admitting its
leftover back is a cycle of two changes at every state with an assertion
(`cycle2_assert16`), so `ara` reaches itself in `2k` changes for every `k`
(`admit_remove_unbounded`); a term added and identified away is a cycle at
every well-formed state with a term (`cycle2_16`, through
`identify_addTerm16`), so the lengths of the sequences reaching a result are
unbounded (`Reach16.unbounded`). The ninth's add-then-remove is **not** a
cycle here — it leaves a leftover (`add_remove_ne`; its ninth state does
return, `add_remove_st`, the fourteenth's `add_remove`). Computed: every
result but the empty state has a two-change cycle
(`results_with_a_two_change_cycle` = results − 1 in every run), and the
ninth's add-then-remove on `ara` returns to `ara` with `aℓa` recorded
(`given.json` `cycles`).

**D7.** The record grows without bound: the one-term results of round `k ≥ 1`
number `(⌊(k−1)/2⌋ + 1)·(⌈(k−1)/2⌉ + 1)` — the triples `(α, β, γ)` with
`α + β + 2γ = k − 1` — computed and equal to the exploration in every run
(0, 1, 2, 4, 6, 9, 12, 16, 20, 25, 30 for `k = 0 … 10`), against the ninth's
`k` (9:D11). A finite bound is declared (C8′); the frontier is one entry per
result with `N` terms whose changes were attempted (1 573, 44, 6 729), the
attempt being the term; the results of the last round await their changes
(8 046 results with 190 340 changes; 2 332 with 56 754; 8 736 with 132 904).

## 8. The results and the count

**D8.** Every well-formed state — a ninth state with a record naming only its
terms — is a result (`result16_iff`); the ninth's results are exactly the
results with an empty record (`results_ninth_iff16`), at the ninth's round
(`ninth_round_survives`), and any two well-formed parts on the same terms with
any record on them make a result (`results_pair16`: jointly free, with the
record free too). The sixteenth has results no ninth sequence reaches
(`leftOne_is_new`). Computed again: in every run the results with an empty
record, read as ninth states, with their rounds and their shortest-sequence
counts, are exactly the ninth's at the same bound (`ninth_derivation` in
`summary_*.json`: 7 271 of 10 697, 2 301 of 3 033, 6 526 of 15 561) — a
comparison, not an identity, the sixteenth exploring a larger space along
more changes.

The count: the orbit method with the rewriting acting on all `n²` ordered
pairs three times — `1/(1 − x^L)` for `r`, the same for `s`, and
`1/(1 − x^{2L})` for the record, a recorded leftover weighing two — gives
the results by terms and weight (`counts.csv`); the explored results equal it
in every run (`explored_equals_independent_count`), which is the completeness
certificate within the bounds. Its record-free part is the ninth's count
(`empty_record_counts_are_the_ninth_counts`, 9:D10 recovered). Without a
bound on terms the results of round `k` number 1, 1, 3, 9, 33, 126, 534,
2 376, 11 285, 56 345, 294 522 (`k = 0 … 10`) against the ninth's 1, 1, 3, 8,
29, 104, 420, 1 783, 8 115, 38 813, 194 888. **The count is not a product**:
the ninth's count times the record's own count falls short from two terms on
(68 against 76 at weight 3, 216 against 248 at weight 4) and agrees for at
most one term, since one rewriting must fix all three functions at once.

**Attempts.** A result with `n` terms, `d_r + d_s` asserted pairs and `d_ℓ`
recorded pairs has `C(n, 2) + d_r + d_s + 1 + 2n² + 2·d_ℓ` changes, `2·d_ℓ`
of them admissions (`attempts_equal_formula`, `admissions_equal_formula` true
in every run; 53 993 attempts in the 3-term run, 1 472 admissions).

## 9. What of the earlier derivations survives

| Earlier result | Re-check | Verdict |
|---|---|---|
| 9:D4 fewest changes is the size | re-proved | survives on the empty-record results (`fewest_changes16_of_empty_record`), fails off them (`ninth_cost_fails_off_empty_record`); replaced by the potential (D3) |
| 9:D4(vi) every shortest sequence is additions only | re-proved | fails as stated (a removal raises the potential); survives as "no shortest sequence admits or identifies" (D4) |
| 9:D8 reachability is having a term | re-proved | fails (`has_term_criterion_fails16`); replaced by the carrying criterion (D6) |
| 9:D9 mutual among the states with a term; two-change cycle | re-proved | mutuality fails (`one_way16`); the cycle survives with other changes (`cycle2_16`, `cycle2_assert16`), the ninth's add-then-remove is no cycle (`add_remove_ne`) |
| 9:D2 the empty state is never returned to; a term stays | through the maps | survives (D13: `reach16_empty_iff`, `Reach16.nonempty`) |
| 9:D1 the first change adds a term | re-proved | survives (D13: `first_change_adds_term16`) |
| 9:D5 every well-formed state is a result; jointly free | re-proved | survives with any record (`result16_iff`, `results_pair16`); the ninth's results are the empty-record results (`results_ninth_iff16`) |
| 9:D10 the count, not a product | computed again | survives as the record-free part; the full count has a third factor and is again not a product |
| 9:D11 one-term results of round `k` number `k` | computed | fails; `(⌊(k−1)/2⌋+1)(⌈(k−1)/2⌉+1)` (D7) |
| 9:D16 the exchange is a symmetry | re-proved | survives (D12: `Step16.swap`, `exchange_symmetry16`; the record is unchanged by it) |
| 9:D3 changes per result | computed | survives with `+ 2·d_ℓ` |
| 14:D3 leftover is not an assertion | re-examined | survives of an *unadmitted* leftover only (G15′); an admitted one is the assertion it added (`admitted_leftover_is_the_assertion`) |
| 14:D5 leftover of `r` is leftover of `s` | by construction, now with force | survives (`record_names_no_relation`) and is what admits an `r` leftover into `s` (D11) |
| 14:D6 clearing leftover is not one of the four kinds | re-examined | fails: an admission clears a leftover and is a change of the fourth kind (`clearing_is_a_kind16`) |
| 14:D7 leftover is not a third multiplicity | re-examined | fails as stated: the record is a count per pair carried by the state (C-R1); it is not a third *relation* — no addition raises it (`record_not_raised_by_addition`), only a removal does, only an admission lowers it (`record_moved_only_by_removal_and_admission`) — and it is not an assertion (G15′) |
| 14:D9–D11 the ninth's cost, reachability, results survive under C-F1 | re-examined | the identity on states that carried them is gone; each is re-decided above |
| 14:C-F1 leftover on the change | partly kept | the merge writing and the writing of every change stay on the change (`writing_not_the_fourteenth` empty); the pair writing of a removal also enters the state |
| 15 admission of a *result* | without object | a different notion; the fifteenth's passage is not in this seed |
| 10–13 the record off the result, "by construction" | without object here | their seeds are unchanged; the sixteenth is the case where the construction does not apply |

## 10. The unchosen readings (D14)

**C-R2 (the record as a set).** At 2 terms and 6 rounds: 381 results against
386 (1, 1, 3, 8, 28, 84, 256 per round), equal to its own count (the third
factor `1 + x^{2L}`); the round of every result is still its potential; but
**the same-relation identity fails** — 10 removals within the bound, the first
on `a; asa; aℓa` removing `asa`: the pair being recorded already, the removal
records nothing new, and the admission then lowers the record below what it
was (`given.json` `set_reading`, `alternatives.json`). Its reachability is
neither the ninth's criterion (2 653 disagreements with search on 15 625
pairs) nor the carrying criterion (7 479): open (O2).

**C-R3 (an identification drops the leftovers of a merged term).** The same
results and rounds as C-R1 at 2 terms and 6 rounds (386), the identity holds,
and **the ninth's has-a-term criterion agrees with search on every one of
the 15 876 ordered pairs** while the carrying criterion disagrees on 10 284: a
leftover naming a term can be dropped by adding a term and identifying the two,
so the record can always be emptied and the mass is not carried. The choice of
what an identification does to the record decides whether reachability is
one-way.

**C-R1 (chosen)** at the same bound: 386 results, the identity, one-way
reachability by the mass. The three readings agree on the results' ninth
states and differ on the identity (C-R2) and on reachability (C-R3).

## 11. The task's questions

- **Is removing an assertion and admitting its leftover into the same
  relation the identity?** Yes (D1), on the state with its record, and by
  the identity of D1 only: the direct addition instead of the admission
  restores the ninth state and leaves the leftover recorded. Under the set
  reading it is not (§10).
- **Is admitting it into the other relation a genuinely new result?** It is a
  result different from the start and from the direct addition (D2); its
  ninth state is the direct addition's and is a ninth result. New is the
  pairing of that ninth state with a record one leftover lighter — the
  admission is the only change that lightens a record.
- **Does the feedback terminate?** No (D9): a leftover is admitted and
  re-removed without bound, and the record grows without bound (D7). The
  declared bound is C8′; the frontier is exported; the count certifies
  completeness within it (D8).
- **What is the cost of a result?** Its potential, the size plus twice the
  record (D3). An assertion arriving by admission costs three changes, a
  direct addition one, and no shortest sequence from the beginning admits
  (D4).
- **What do reachability, the result set and the count become?** Reachability
  is the carrying of the mass (D5, D6): one-way where the ninth's was mutual.
  The results are every ninth state with any record (D8); the count gains a
  third factor and is again not a product (D8).
- **Which earlier results survive?** §9.

## 12. What does not follow

Each item has two witnesses among the results, or a proof.

- The record is empty — fails: `a; nothing; aℓa` (round 3); holds: every
  result of rounds 0–2 (`nothing_recorded` does not follow).
- A recorded pair is also asserted — fails: `a; nothing; aℓa`; holds: `a; ara;
  aℓa` (`some_recorded_pair_asserted`).
- A change leaves nothing / a pair / a merge / an admissible writing / is an
  admission — each holds of some performed change and fails of another
  (`change_statements_that_do_not_follow`, all six); "is an assertion writing"
  holds of none.
- Any of the ninth's forty-two statements about the asserting, read on the
  ninth state — none holds in every result (9:D14 survives:
  `statements_holding_in_every_result` empty in every run).
- The ninth's add-then-remove returns to the state — refuted (`add_remove_ne`);
  it returns to the ninth state (`add_remove_st`).
- A direct addition changes the record — refuted (`record_not_raised_by_addition`;
  `direct_additions_that_change_the_record` empty).
- The carrying criterion is the two mass invariants — refuted: 4 227 pairs the
  invariants admit and the criterion refuses (§6).
- The count is the ninth's count times the record's — refuted from two terms
  on (§8).

## 13. Open

- O1. Results beyond the declared bounds: the frontier is exported; the
  series gives the count of every round.
- O2. A reachability criterion for the set reading C-R2: neither the ninth's
  nor the carrying criterion agrees with search (§10).
- O3. The sufficiency half of the carrying criterion in Lean (the per-pair
  reshaping path and the identifications following the map); computed only.
  The necessity is in Lean through the mass, not through the map.
- O4. The diagonal mass in Lean (computed: `diagonal_mass_fell` empty).
- O5. A closed form for the number of shortest sequences with two or more
  terms (9:O1 restated); the counts are exact within the bounds
  (`results_with_exact_sequence_count` = results).
- O6. `rename16` (changes commute with rewriting the terms of a state with a
  record): not attempted in Lean; the sameness is implemented and every
  computed check is up to it.

## 14. Nearest known results, and how the findings differ

References are from memory; no network was used, so they are unchecked.

- **Edit distance from the empty two-coloured multigraph.** D3 is an edit
  distance in which a deleted arc is not gone: it becomes a token of its pair,
  a third annotation on the pair beside the two arc colours, weighing two
  (a deletion and an insertion) and convertible into an arc of either colour.
  The ninth's distance (vertices plus arcs) is the special case of an empty
  token set.
- **Conservation in vector addition systems and Petri nets.** D5 is a
  conservation law: the total of arcs and tokens is never lowered by any move,
  and a deletion only moves a unit between an arc and a token. Reachability
  (D6) is then not a token-count test but a carrying condition through a map
  of vertices, since vertices can be merged and never split; that is what
  makes it one-way. The identity of D1 is the reversibility of the
  arc-to-token move, and C-R3 shows the conservation depends on merged
  vertices keeping their tokens.
- **Enumeration of coloured structures (Pólya).** D8 is the cycle index with
  three colour weights per pair, the third doubled; the non-product is the
  ninth's, with a third function.

What appears to be specific to this seed: that the record can enter the state
only as a count per pair that no addition raises and only an admission lowers;
that admission into the same relation is the identity and into the other a
lighter-record twin of the direct addition; that no shortest sequence from
nothing ever admits; that the mass is carried and never lost, which makes
reachability one-way again after the ninth had made it mutual; and that the
one unchosen reading in which a merged term's leftovers vanish restores the
ninth's criterion exactly.

```
