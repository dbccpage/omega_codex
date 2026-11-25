# prose bundle for atlas/archive/040_genesis_ongoing/paper/tenth

Part 1. Unique sources: 3.

## `atlas/archive/040_genesis_ongoing/paper/tenth/change_log.md`

- original: `atlas/archive/040_genesis_ongoing/paper/tenth/change_log.md`
- sha256: `55d21b9b484bacb5fef9cb3681e622b2dd952321022f9488c533cca52f84051e`
- words: 605

```markdown
# Change log, tenth derivation

Each material change, and its reason. Newest last. Commits are on the branch
`worktree-tenth-derivation`.

1. **`run_contract.md` gained the tenth derivation's plan and stopping conditions,
   committed before any other work.** Reason: required by
   `prompt/tenth/prompt.md`. The earlier plans above it are unchanged.

2. **Lean: a tenth library `Tenth` in the same Lake package, importing
   `Ninth`; the lakefile gained the target (recorded in
   `paper/change_log.md`).** Targets 1–3 closed; target 4 (every-writing /
   leftover under exchange for identifications) was attempted once and
   closed for additions and removals (`leftover_swap_addTerm`,
   `leftover_swap_remove`), with the identification identity marked not in
   Lean (O2). D8 (uncleared identification) is paper plus computation (O1):
   dependent elimination on `Step9` against that pair of states did not
   close. Written: `LeftOver`, `leftoverOf`, `Tagged`, `Step10` as `Step9`,
   clearing of a removal, restorability of identifying two empty terms, the
   ninth's cost/reach/results through the identity, the tagged witnesses
   that C-L2 is not the ninth.

3. **Layout: a new package `code/tenth/` importing from the earlier
   packages only what leftover leaves intact; no earlier module is
   modified.** Defined afresh: leftover outcomes, the attempt record, the
   comparison with the ninth, the unchosen tagged exploration.

4. **Bounds lowered relative to the ninth's 5-term run.** Reason: under
   C-L1 the results are the ninth's, already certified at 5 terms with 8
   rounds; leftover classification is checked on every performed change
   within 3 terms and 6 rounds (and 2 terms and 8). The tagged reading is
   at 2 terms and 4 rounds. Declared in `Plan` and in the paper (C8′).

5. **Review repairs (pull request #26).** Each item corrects a defect found
   at review; no computed number moved.
   - *Lean and Python read "restores" differently.* `leftoverOf` asked for
     `Step9 t s` exactly, while `restores_in_one` compares up to writing
     (`same`). They disagreed: with a loop on term 1 of two terms,
     identifying 0 and 1 was clearable in Python and uncleared in Lean
     (identifying in the other order was clearable in both), so the Lean
     outcome depended on which term the identification kept. `leftoverOf`
     now asks for some `Step9 t (rename9 π s)`, the seed's "differ only in
     how their terms are written"; `rename9_refl` gives the witness for
     `leftover_identify_twoEmpty`.
   - *The identification check restated its definition.* `check_leftovers`
     compared `leftover_of` with the same `restores_in_one` test it is made
     of, so it could not disagree. It now compares it with an independent
     criterion computed from the start alone (`bare_criterion`: clearable iff
     one of the two terms is bare), proved in the paper (D8, which it
     generalizes from the one witness it had) and checked on every
     identification of every run. A test drives it with a flipped outcome.
   - *Two injection tests never called the code under test.* In
     `test_compare_with_ninth_notices` the shifted-round and lost-result
     cases changed the exploration and then asserted only their own change.
     They now call `compare_with_ninth` and assert the round disagreement,
     the missing result and the failed independent count.
   - *Claims narrowed to their evidence.* D10: the comparison with the ninth
     is an identity (the C-L1 exploration wraps the ninth's), so only the
     independent count is a check. D6: by construction of C-L1;
     `no_third_rel` and `leftover_not_assertion` are definitional and no
     longer cited as its proof. D12: `tagged_cost_fails` exhibits a route
     of 3, an upper bound; that 3 is the fewest is computed. K2: attributed
     to the committed 2-term 8-round run (and the 2-term 4-round test), not
     to a 2-term 4-round run the evidence does not contain. §0, §10: the
     third outcome is "neither identified term is bare", not "an assertion
     between them" (two terms each with a loop are also uncleared).
   - `code/tenth/evidence.py`: a dead variable removed, and the local
     `is_addition_kind` replaced by the imported `is_addition`.

```

## `atlas/archive/040_genesis_ongoing/paper/tenth/claim_ledger.md`

- original: `atlas/archive/040_genesis_ongoing/paper/tenth/claim_ledger.md`
- sha256: `084ed71ab65f4611384edceb5f62e723e81c14b0aae48a0e55394df453e6eb4c`
- words: 1256

```markdown
# Claim ledger, tenth derivation

Status: **given**, **chosen**, **derived**, **computed**, **refuted**, **open**
(see `paper/tenth/paper.md`). Lean names in namespace `Seed.Tenth` are in
`lean4/Tenth/`; names in `Seed.Ninth` are the ninth's. Axiom report:
`evidence/tenth/lean_axioms.txt`; "std" means the theorem depends on
`propext`, `Classical.choice`, `Quot.sound` only (some on a subset). No
`sorry`, `admit`, or declared axiom occurs anywhere in `lean4/` (scanned by
`code/tenth/leanreport.py`).

The column **Re-check** says how a cited earlier result was re-checked from
the tenth seed and whether it *survives leftover outcomes*: *no change*
(the statement mentions no leftover), *identity* (`NDSt` / `Step9` as
`Step10`), *computed again* (tenth exploration against the ninth's), or "—"
for a claim new to this derivation.

## Given

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| G1, G2⁗, G3″, G6, G7, G11–G14 | The ninth seed, word for word | given | `diff` of `prompt/tenth/seed_prompt.md` against `prompt/ninth/seed_prompt.md` | — | 9:G* no change | a sentence of the tenth seed that differs elsewhere |
| G15 | After every change, record what that change leaves; a leftover is not an assertion; three outcomes; declare which for every change | given | `prompt/tenth/seed_prompt.md` | — | — | a sentence making leftover an assertion or naming a fifth kind |

## Chosen

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| C-L1 | Leftover is recorded on the change; a result is a two-relation state; additions leave nothing; a removal is cleared by adding that assertion; an identification is clearable iff some one later change restores the start up to writing | chosen | `code/tenth/leftover.py` (`restores_in_one`, with `same`); Lean `leftoverOf` (some `Step9 t (rename9 π s)`) — the two agree since the review repair (change log 5) | — | — | a seed sentence putting leftover in the result |
| C-L2 | Unchosen, kept: leftover tags the result | chosen (unchosen) | `code/tenth/state.py` `Tagged`; Lean `Tagged` | — | — | — |
| C8′ | Bounds: 3 terms / 6 rounds; 3 / 5; 2 / 8; log 2 / 3; tagged 2 / 4 | chosen | `code/tenth/evidence.py` `Plan` | — | 9:C8′ lowered | — |

## Derived

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| D3 | An addition leaves nothing | derived + computed | Lean `leftover_addTerm`, `leftover_addAssertion`, `first_change_leftover`; `given.json` | std | identity on `Step9.addTerm` / `addAssertion` | an addition whose leftover is not nothing left |
| D4 | A removal leaves a leftover cleared by adding that assertion | derived + computed | Lean `leftover_remove`, `clears_remove`, `remove_add_of_pos`; `given.json` `remove_ara_leftover` | std | identity on `Step9.remove` | a removal not restored by adding that assertion |
| D5 | A leftover of a removal in one relation is not cleared by a change of the other | derived + computed | Lean `other_rel_not_clear`; `given.json` `other_relation_clears_a_removal` false; `leftovers_*.csv` `other_relation_cleared` empty | std | — | a removal restored by adding an assertion of the other relation |
| D6 | Leftover is not a third multiplicity beside `r` and `s` | chosen (C-L1, by construction) | the state is `NDSt`, which has no field for leftover. Lean `no_third_rel` and `leftover_not_assertion` are definitional (`rfl` on `proj`; a case split on the three outcomes) and do not mention leftover as a multiplicity: they are not a proof of D6 | std | identity on `NDSt` | a seed sentence making leftover a multiplicity |
| D7 | Identifying two terms asserting nothing is restored by adding a term | derived + computed | Lean `identify_twoEmpty_restored`, `leftover_identify_twoEmpty`; `given.json` `two_term_empty_identify_leftover` | std | — | that pair of states with no one restoring change |
| D8 | An identification is restored by one later change iff one of the two terms is bare (in no assertion of either relation); so identifying two terms with an assertion between them is not | derived (paper §4) + computed | paper §4 D8 proof; `code/tenth/invariants.py` `bare_criterion`, compared with the search `restores_in_one` on every identification of every run (`identify_disagreements` empty); `given.json` `two_term_between_identify_leftover`. Not in Lean (O1) | — | — | an identification of two non-bare terms restored by one change, or of a bare term not restored |
| D9 | Under C-L1 fewest changes is the size | derived | Lean `fewest_changes10` (the ninth's `fewest_changes9`) | std | 9:D4 identity | a C-L1 result whose round is not its size |
| D10 | C-L1 results, rounds, sequences and count are the ninth's; count not a product for `n ≥ 2` | derived (identity) + computed | the C-L1 exploration *is* the ninth's (`tenth.explore.explore` wraps `ninth.explore.explore`), so `same_results`, the round and the sequence comparisons in `compare_with_ninth` agree by construction and show only determinism; the one independent check is `explored_equals_independent_count` (the ninth's orbit count, `ninth.orbits.count_results`), true in every run; 9:D10 for the non-product | — | 9:D5, 9:D10 identity / no change | an explored count different from the independent count |
| D11 | Reachability is having a term; jointly free results; exchange carries leftover of additions and removals | derived | Lean `reach10_iff`, `results_pair10`, `leftover_swap_addTerm`, `leftover_swap_remove` | std | 9:D8, 9:D5, 9:D16 identity | a pair the criterion admits with no sequence |
| D12 | Under C-L2 the one-term state is two results; the clearable tag costs 3 against size 1 | derived (two results; a route of 3) + computed (3 is the fewest) | Lean `tagged_one_nothing`, `tagged_extra` (two results), `tagged_cost_fails` (a route of 3 changes: an upper bound only, not the fewest); `tagged.json` `one_term_clearable_cost` = 3 (breadth-first, the fewest within the bound) | std | 9:D4 does not survive on tagged results | a unique tag per ninth state; a route to the clearable one-term state shorter than 3 |

## Computed

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| K1 | All three leftover outcomes are inhabited | computed | `given.json` `three_outcomes_inhabited`; leftovers of the 2-term 8-round run | — | — | an empty leftover class at those witnesses |
| K2 | Leftover statements about a change do not follow | computed | the 2-term 8-round run (`summary_bound2_rounds8.json`): all three outcomes inhabited (`leftovers.three_outcomes_inhabited`), so each of the three statements holds of some change and fails of some, and `leftover_statements_holding_of_every_change` is empty; `tests/test_tenth_follows.py` at 2 terms and 4 rounds | — | 9:D14 for state statements, identity | a leftover statement true of every performed change within 2 terms and 8 rounds |
| K3 | C-L2 at 2 terms and 4 rounds has more results than the ninth | computed | `tagged.json` | — | 9:K results computed again and exceeded | equal tagged and ninth counts at that bound |

## Open

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| O1 | Lean of D8 | open in Lean | paper §4 D8; Python `bare_criterion` against `restores_in_one` | — | — | a Lean proof of the bare-term criterion |
| O2 | `leftoverOf s.swap t.swap = leftoverOf s t` for identifications | open in Lean | `leftover_swap_addTerm`, `_remove`; 9:D16 `Step9.swap` | — | — | a counterexample under swap |
| O3 | Results beyond the declared bounds | open as a listing | ninth frontier; 9:D11 | — | 9:O2 | — |

```

## `atlas/archive/040_genesis_ongoing/paper/tenth/paper.md`

- original: `atlas/archive/040_genesis_ongoing/paper/tenth/paper.md`
- sha256: `65b9d86f4014be8a9abb4a4a3935fa813759f637e200b295ee83fe1402725adf`
- words: 2273

```markdown
# What follows once every change records a leftover

Tenth derivation. Input: `prompt/tenth/seed_prompt.md`. Task:
`prompt/tenth/prompt.md`. Claim IDs refer to `paper/tenth/claim_ledger.md`;
an ID written `9:D4` refers to the ninth derivation's ledger
(`paper/ninth/claim_ledger.md`, paper `paper/ninth/paper.md`). Lean names in
the namespace `Seed.Tenth` are in `lean4/Tenth/`; names in `Seed.Ninth` are
the ninth's (`lean4/Ninth/`). The axiom report for every theorem cited here
is `evidence/tenth/lean_axioms.txt`. Computed files are in `evidence/tenth/`,
written by `python code/generate_tenth.py`.

Every notion below carries one source status: **given**, **chosen**,
**derived**, **computed**, **refuted**, **open**.

Where a result of an earlier derivation is used it is cited and re-checked
from the tenth seed, and the re-check says whether the result *survives once
every change carries a leftover outcome*. The re-check is one of: *(no
change)* the statement mentions no leftover; *(identity)* a tenth state is a
ninth state (`NDSt`) and a tenth change is a ninth change (`Step10` as
`Step9`); *(computed again)* the tenth exploration under C-L1 is compared
with the ninth's at the same bound.

## 0. Findings in brief

1. The tenth seed is the ninth (nothing given, two relations, four kinds,
   nothing forbidden) with one passage added: after every change, record what
   that change leaves. A leftover is not an assertion. Three outcomes:
   nothing left; a leftover that a later change of the four kinds can clear;
   a leftover that none of them can.
2. **Leftover is not a third relation.** Under the chosen reading C-L1 it is
   recorded on the change, not as a multiplicity beside `r` and `s` (D6,
   `no_third_rel`). The unchosen reading C-L2 that tags a result with leftover
   is kept: that tag is a third *record* of the result, not a third relation
   (D12, `tagged_extra`).
3. **The three outcomes split the ninth's changes.** Additions leave nothing
   (D3, `leftover_addTerm`, `leftover_addAssertion`). A removal leaves a
   leftover cleared by adding that same assertion (D4, `clears_remove`) and
   not by a change of the other relation (D5, `other_rel_not_clear`). An
   identification leaves a leftover that a later change can clear when some
   one change restores the start up to writing (two terms asserting nothing:
   D7, `leftover_identify_twoEmpty`) and a leftover that none of them can
   otherwise. Which of the two is decided by the start alone: the leftover
   is clearable exactly when one of the two identified terms is bare, in no
   assertion of either relation (D8, proved in §4 and checked against the
   search on every identification). All three outcomes are inhabited
   (`given.json`).
4. **A leftover of one relation does not constrain the other.** A removal in
   `r` is not restored by adding an assertion of `s` (D5). An identification
   leftover is not of one relation (identification acts on both). Under C-L1
   later changes of either relation remain the ninth's list.
5. **The ninth's cost, reachability, jointly free results and non-product
   count survive under C-L1** (D9–D11): the states and the changes are the
   ninth's. Under C-L2 they do not: the one-term state asserting nothing is
   two tagged results, and the clearable tag costs 3 against size 1 (D12:
   a route of 3 in Lean, `tagged_cost_fails`; that 3 is the fewest is
   computed).
6. The first seed's obstruction is not restored: every change is performed;
   leftover is three-way and is not a bar.

## 1. What the seed gives

| ID | Given |
|---|---|
| G1, G2⁗, G3″, G6, G7, G11–G14 | The sentences of the ninth seed, word for word (`diff`) |
| G15 | After every change, record what that change leaves. A leftover is not an assertion. Nothing left, a leftover that a later change of the four kinds can clear, and a leftover that none of them can, are three outcomes. Declare which, for every change. |

## 2. Notions and their sources

| Notion | Source | Note |
|---|---|---|
| term, assertion `xry` or `xsy`, multiplicity, empty beginning, four kinds | given (ninth) | identity on `NDSt` / `Step9` |
| leftover; the three outcomes | given (G15) | not an assertion |
| leftover recorded on the change, not in the result | chosen (C-L1) | the result remains a two-relation state |
| leftover as a tag on the result | chosen unchosen, kept (C-L2) | different results; computed |
| leftover as a third multiplicity | refuted as a reading | G15: a leftover is not an assertion |
| "a later change can clear" | chosen (C-L1) | some one change of the four kinds restores the start, up to writing |
| cost, reachability, results, count under C-L1 | derived (D9–D11) | the ninth's, through the identity |
| the three outcomes inhabited | computed (K1) | `given.json` |

## 3. Readings that had to be chosen

**C-L1 (chosen).** Leftover is recorded on the change. A result is still a
two-relation state up to sameness (9:C6). An addition leaves nothing; a
removal leaves a leftover cleared by adding that assertion; an identification
leaves a leftover that is clearable iff some one later change restores the
start up to writing. Python (`restores_in_one`, through `same`) and Lean
(`leftoverOf`: some `Step9 t (rename9 π s)`) both read "restores" up to
writing. The Lean definition first asked for `Step9 t s` exactly, which made
the outcome of an identification depend on which term it kept; that
disagreement was found at review and repaired (change log 5).

**C-L2 (unchosen, kept).** A result is a ninth state together with the leftover
of the incoming change; the beginning is tagged nothing left. Both computed.

C3, C5⁗, C6, C8′, C9 of the ninth paper, unchanged in kind. Bounds used here
(C8′): 3 terms with 6 rounds; 3 terms with 5; 2 terms with 8; full logs at 2
terms and 3 rounds; tagged reading at 2 terms with 4 rounds. Completeness of
the C-L1 results is the ninth's independent count at those bounds (D10).

## 4. What leftover is

**D3.** An addition leaves nothing. Lean `leftover_addTerm`,
`leftover_addAssertion`; the added thing is a term or an assertion.

**D4.** A removal leaves a leftover that adding that assertion clears. Lean
`leftover_remove`, `clears_remove`, `remove_add_of_pos`.

**D5.** A change of the other relation does not restore a removal: the
removed multiplicity stays lowered. Lean `other_rel_not_clear`. So a leftover
of one relation does not constrain the other relation's later changes.

**D6.** Leftover is not a third multiplicity beside `r` and `s`. This is
the chosen reading C-L1, by construction: the state is `NDSt`, which has no
place for leftover. Lean `no_third_rel` (`rfl` on the two projections) and
`leftover_not_assertion` (a case split on the three outcomes) are
definitional and are not cited as a proof of it.

**D7.** Identifying two terms in a state that asserts nothing is restored by
adding a term (the same result up to writing). Lean
`identify_twoEmpty_restored`, `leftover_identify_twoEmpty`.

**D8.** An identification is restored by one later change exactly when one
of the two identified terms is *bare*: in no assertion of either relation,
as either term of the pair. Proof. Identifying lowers the number of terms by
one; removing or adding an assertion keeps it, and identifying lowers it
again, so a change that returns to the start's number of terms adds a term,
and an added term is bare. The start must therefore be the outcome with one
bare term more. If neither identified term is bare, the merged term is not
bare either, so the outcome has as many bare terms as the start and the
outcome plus a bare term has one more: no one change restores the start. If
one of them, say `x`, is bare, identifying it into the other leaves the
other's assertions as they were, and adding a bare term gives the start back
up to writing. So identifying two terms with an assertion between them is
never restored in one change (`given.json`
`two_term_between_identify_leftover`), nor is identifying two terms that
each carry a loop, and that inhabits the third outcome. Computed:
`bare_criterion` (`code/tenth/invariants.py`) is compared with the search
`restores_in_one` on every identification of every run, and they never
disagree (`identify_disagreements` empty). Not in Lean (O1).

The three leftover statements about a change (leaves nothing; leaves a
clearable leftover; leaves an uncleared leftover) each hold of some change
and fail of some change within 2 terms and 8 rounds: all three outcomes are
inhabited there (`summary_bound2_rounds8.json`, `leftovers`), and
`leftover_verdicts` finds no statement holding of every change; the same
holds within 2 terms and 4 rounds (`tests/test_tenth_follows.py`).

## 5. What of the ninth survives

**D9.** Under C-L1 the fewest changes to a result is its size. Lean
`fewest_changes10` (the ninth's `fewest_changes9`). Leftover is not counted
among terms or assertions.

**D10.** The C-L1 results, rounds and shortest-sequence counts are the
ninth's at the same bound. This is an identity, not a second computation:
the C-L1 exploration is the ninth's (`tenth.explore.explore` wraps
`ninth.explore.explore` and adds leftover), so the result, round and
sequence comparisons in `compare_with_ninth` agree by construction and show
only that the exploration is deterministic. The independent check is the
count: every run's explored results equal the ninth's orbit count at that
bound (`explored_equals_independent_count`, true in every run). The count is
not a product for `n ≥ 2` (9:D10, no change: leftover is not in the count).

**D11.** Reachability is having a term, or the start is empty. Lean
`reach10_iff`. Jointly free results: `results_pair10`. The exchange carries
leftover of an addition and of a removal (`leftover_swap_addTerm`,
`leftover_swap_remove`); the identification case is 9:D16 through
`Step9.swap` and is not re-closed as a single leftover identity (O2).

## 6. The unchosen tag

**D12.** Under C-L2 a ninth state may be several results. The one-term state
asserting nothing is reached tagged nothing left in one change
(`tagged_one_nothing`) and tagged clearable by a route of three
(`tagged_cost_fails`, which exhibits the route and so bounds the cost above;
it does not show that no shorter route exists); those are different results
(`tagged_extra`). The tagged exploration at 2 terms and 4 rounds has more
results than the ninth's (42 against 36; `tagged.json`). The ninth's "fewest
changes is the size" fails for the clearable tag: breadth-first, the fewest
changes to it is 3 against size 1 (computed, `one_term_clearable_cost`).

## 7. The task's questions

- **Is leftover a third kind of record beside the two relations?** Under
  C-L1, no: it is a classification of changes. Under C-L2, yes as a tag on
  the result, and no as a third relation (it is not a multiplicity on pairs).
- **Do the three outcomes split the ninth's changes?** Yes: additions /
  removals / identifications (the last split further by restorability).
- **Does a leftover of one relation constrain the other?** No for a removal
  (D5). An identification leftover is joint, not of one relation.
- **Which of the ninth's cost, reachability, results and count survive?**
  All four under C-L1. None of cost-as-size, the result-set, or the count
  as the ninth's, under C-L2.

## 8. What does not follow

Each item has two legal witnesses, or a proof of independence.

- Every change leaves nothing — fails: a removal; holds: the first term.
- Every change leaves a leftover none can clear — fails: an addition; holds:
  identifying two terms with an assertion between them.
- Leftover is a third relation — refuted as a reading of G15; the unchosen
  tag is not a relation.
- The ninth's cost is the size of a tagged result — fails: one-term
  clearable, 3 against 1; holds: one-term nothing left, 1 against 1.

## 9. Open

- O1. Lean statement of D8 (an identification is clearable iff one of the
  two terms is bare): proved in the paper (§4) and checked against the
  search by computation. The dependent elimination on `Step9` against a
  pair of states did not close on the first attempt.
- O2. `leftoverOf s.swap t.swap = leftoverOf s t` in full generality: the
  addition and removal cases are in Lean; the identification case is
  `Step9.swap` plus restorability, recorded here rather than closed as one
  identity.
- O3. Results beyond the declared bounds: the frontier of the ninth
  exploration is the C-L1 frontier; the ninth's two-term closed form (9:D11)
  gives every round with at most two terms.

## 10. Nearest known results, and how the findings differ

References are from memory; no network was used, so they are unchecked.

- **Graph edits with a residue that is not an arc.** D3–D8 classify each
  edit as leaving nothing (an insertion is the new vertex or arc), a residue
  that the inverse insertion clears (a deletion), or a residue that no one
  edit of the four kinds restores (a contraction of two vertices neither of
  which is isolated). That is
  not the first seed's binary obstruction (a forbidden loop), which the sixth
  dropped and this seed does not restore.
- **Edit distance from the empty two-coloured multigraph.** D9 is the ninth's
  D4: the distance is vertices plus arcs of either colour, leftover not
  counted. D12 is that tagging each arrival with the residue of the last edit
  makes that distance fail (the one-vertex graph, residue of a contraction of
  two empty vertices, costs three edits).
- **Pólya enumeration of two-coloured multigraphs.** D10 is the ninth's
  count, leftover not in the cycle index. The tagged reading's extra results
  are not that enumeration.

What appears to be specific to this seed: that recording a leftover after
every change, with leftover not an assertion, classifies the ninth's four
kinds without adding a third relation and without restoring a forbidden pair;
that the three outcomes are all inhabited, the third exactly when an
identification merges two terms neither of which is bare; that a leftover of one relation does not
constrain the other; and that the ninth's collapses and independence survive
exactly so long as leftover is kept off the result.

```
