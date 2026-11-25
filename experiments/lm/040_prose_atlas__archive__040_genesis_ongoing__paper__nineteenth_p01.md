# prose bundle for atlas/archive/040_genesis_ongoing/paper/nineteenth

Part 1. Unique sources: 3.

## `atlas/archive/040_genesis_ongoing/paper/nineteenth/change_log.md`

- original: `atlas/archive/040_genesis_ongoing/paper/nineteenth/change_log.md`
- sha256: `8108c06bdbd1ad755edc0c7cc693194a4f4507bf27a3bd3cc1e003da9716eeea`
- words: 165

```markdown
# Change log

1. **Plan in `run_contract.md`, committed alone.** The nineteenth, twentieth, and
   twenty-first plans share that commit because the three seeds were run
   together. Each diffs the base.

2. **`lean4/lakefile.toml`: library `Nineteenth`.** The lakefile is shared.
   The same edit adds `Twentieth` and `Twentyfirst`. Recorded in
   `paper/change_log.md`.

3. **`ci/check_mutation_bite.py`: a nineteenth panel.** One mutation per
   disagreement field of `PartialCheck`. The same edit adds the twentieth
   and twenty-first panels.

4. **The package, the library, the evidence, and this paper.** P1 is the
   exploration. P2 is computed beside it. The one-term state is unreachable,
   in Lean and in the census.

5. **Review repair.** O2 ("a return from 4 terms inside the bound") was left
   open, and its re-check said the base leaves it open. The paper's own
   `PReach.card_ge` closes it: no change of this seed lowers the number of
   terms, so nothing that leaves the bound comes back. It is now N13
   (derived). The base theorems the ledger cites (`addTerm_legal`,
   `givenA_to_oneTerm`) are printed in the axiom report.

```

## `atlas/archive/040_genesis_ongoing/paper/nineteenth/claim_ledger.md`

- original: `atlas/archive/040_genesis_ongoing/paper/nineteenth/claim_ledger.md`
- sha256: `8129502ad4f7cd9e6e70777be75b2f393fae4bffb31715eb9b8a947a57c22cdb`
- words: 586

```markdown
# Claim ledger

Status: **given**, **chosen**, **derived**, **computed**, **refuted**, **open**.
Lean names are in namespace `Seed.Nineteenth`. Axiom report:
`evidence/nineteenth/lean_axioms.txt`. "std" means `propext`,
`Classical.choice`, and `Quot.sound` only.

| ID | Statement | Status | Evidence | Axioms | What would falsify it | re-check |
|---|---|---|---|---|---|---|
| N1 | The changed sentence, and the rest of the base seed | given | `prompt/nineteenth/seed_prompt.md` | — | a sentence of the seed that says otherwise | — |
| N2 | P1: one pair that mentions at least one of the two terms; the terms stay; an unchanged pair is not a change; a loop is refused | chosen | `code/nineteenth/changes.py` | — | a partial identification that erases a term | — |
| N3 | P2, only a pair naming both terms, is kept and reaches the same results while performing none | chosen + computed | `evidence/nineteenth/summary.json` (`cooccur_performed` 0, equal closures) | — | a result of one reading that the other misses | — |
| N4 | Rewriting one pair leaves the terms | derived | `performPartial_terms` | std | a partial identification whose term set differs | the base `identify` does not survive |
| N5 | A pair naming both terms becomes a loop | derived | `cooccur_is_loop` | std | a survivor that leaves the two endpoints distinct | — |
| N6 | A one-sided rewrite can be legal, and it is not the base identification | derived | `side_partial_eq`, `side_partial_legal`, `side_not_identify` | std | the three-term witness equaling `side.identify` | base identification rewrites every assertion |
| N7 | The base identification of what is given has fewer terms | derived | `identify_smaller` | std | equal term counts | base `identify` |
| N8 | No sequence of these changes reaches the one-term state | derived | `PStep.card_ge`, `PReach.card_ge`, `oneTerm_unreachable` | std | a sequence whose term count falls | base `givenA_to_oneTerm` does not survive |
| N9 | Inside 3 terms and 12 rounds the counts are those in the paper | computed | `evidence/nineteenth/summary.json` | — | a regeneration with other counts | base closure 109 / 20, of which 68 / 19 remain |
| N10 | On a legal state a partial identification is obstructed exactly when the pair names both terms, and removing that pair is already reached | computed | `obstruction_not_between`, `removal_answer_outside` | — | a disagreement in either list | base D10, re-checked inside the bound: the removal is an ordinary change |
| N11 | Global identification is recovered by iterating partial ones | refuted | N8, N9 | std | a run whose least term count is 1 | — |
| N12 | Adding a term is never obstructed, so there is no last result | derived | base `addTerm_legal`; the frontier counts in N9 | std | an added term that asserts `xrx` | survives: the changed sentence is not about adding a term |
| O1 | A closed form for 68 and 19 | open | the rounds in N9 | — | a proved formula | — |
| N13 | No sequence that adds a fourth term returns inside the bound, so the closure inside 3 terms is every result with at most 3 terms | derived | `PStep.card_ge`, `PReach.card_ge` (over a superset of the seed's changes) | std | a change of this seed that lowers the number of terms | differs from the base, where an identification lowers it |

```

## `atlas/archive/040_genesis_ongoing/paper/nineteenth/paper.md`

- original: `atlas/archive/040_genesis_ongoing/paper/nineteenth/paper.md`
- sha256: `f61c02f7db61c3247f74d67b8b29a887ddc9fe164f9d0fc7828f5a481f715a79`
- words: 1156

```markdown
# Identification in one chosen assertion

The seed is the base seed with one sentence changed. Identifying two terms
replaces both by one term in one chosen assertion, and nowhere else. The
parent is the base derivation. Nothing later is an input.

## 1. Notions

| Notion | Status |
|---|---|
| Terms, assertions, the ban on `xrx`, the two beginnings, the base sameness | given |
| The other three kinds of change, obstruction, refusal | given |
| A partial identification: two terms, one asserted pair that mentions at least one of them, and which of the two terms is written in that pair. The terms stay. A rewrite that does not change the pair is not a change | chosen (P1) |
| Only a pair in which the two terms already both occur | unchosen, kept, computed (P2) |
| Dropping a term while rewriting only one assertion | set aside: an assertion would then name a term that is not there |
| The declared bound: 3 terms, 12 rounds | chosen |

P2 is not dropped. Every such rewrite writes a loop (`cooccur_is_loop`), so
every such change is obstructed and refused. The results are the same as
under P1. What differs is the attempts: P2 performs no partial
identification.

## 2. What one chosen assertion does

Rewriting one pair does not change the set of terms (`performPartial_terms`).
On a state with terms `0`, `1`, `2` and the assertion `0 r 2`, writing `1`
for `0` in that pair yields `1 r 2`, still three terms, and still legal
(`side_partial_eq`, `side_partial_legal`). That outcome is not what the
base's identification of `0` with `1` does (`side_not_identify`).

A pair that already names both terms becomes a loop, whatever survivor is
written. The change is obstructed and refused. On a legal state this is the
only way a partial identification is obstructed: the census records no
disagreement (`obstruction_not_between`).

The base identification of `a` with `b` in what is given erases a term
(`identify_smaller`). Adding a term does not lower the number of terms, and
neither does a removal, an added assertion, or a partial identification
(`PStep.card_ge`). No sequence of them reaches the one-term state
(`PReach.card_ge`, `oneTerm_unreachable`).

Refusing the loop and instead removing the chosen assertion is an ordinary
removal. Inside the bound, that result is already reached
(`removal_answer_outside` is empty).

## 3. What is reached

Both beginnings, names kept: 68 results. The base reaches 109. The 41
missing results are exactly the base results in which `a` and `b` are one
term, and one of those has one term. Nothing is reached that the base does
not reach. The least number of terms is 2. P1 performs 384 partial
identifications and refuses 392. P2 performs none and refuses 392. The two
readings reach the same 68 results. 64 attempts would add a fourth term.
The new results per round, from what is given with `arb` only, are
1, 3, 9, 20, 22, 11, 2, and then none. From the beginning that also asserts
`bra`: 1, 3, 11, 29, 20, 4, and then none. The two beginnings reach the same
set.

Names forgotten: 19 results. The base reaches 20. The missing result is the
one-term class. P1 performs 96 partial identifications and refuses 102. P2
performs none. 16 attempts would add a fourth term. Rounds from `arb` only:
1, 3, 5, 4, 4, 1, 1, and then none. From `bra` as well: 1, 2, 5, 9, 1, 1,
and then none. The two beginnings reach the same set.

The one-sided rewrites are real changes, and they do not add a result the
other changes have not reached. Global identification is not recovered by
iterating them. There is no cost for that recovery, because the one-term
results are not results of this seed.

Adding a term is never obstructed, as in the base. The process does not
terminate. Inside the bound it finishes: the last round above is empty, and
no change was invented to fill 100 rounds.

## 4. What does not follow

- A partial identification does not erase a term. Witness: the three-term
  state above, and `performPartial_terms`.
- The two readings do not have different results. They do have different
  attempts: 384 performed against none, names kept.
- The base's one-term result does not survive. Witness: `oneTerm_unreachable`,
  and the census (41 missing with the names kept, 1 with the names forgotten).
- It does not follow that every base result with two or more terms survives.
  With the names kept, 40 of the missing results have two or more terms.
  They are the ones in which `a` and `b` are already one term. With the
  names forgotten, every class with two or more terms survives.
- Removing the loop instead of refusing it does not reach a new result
  inside the bound.

## 5. What survives of the base

| Base claim | Used the global identification? | Here |
|---|---|---|
| sameness, the ban on `xrx`, the other three kinds | no | kept |
| an identification erases a term and can merge the names | yes | not a change of this seed; `oneTerm_unreachable` |
| fewest changes, for a result the base reaches by an identification | yes | that result is not reached, so the count is not a count of this seed |
| answers reach nothing the unobstructed changes do not (D10) | the answers, not this sentence | a removal of the chosen pair is already a removal; the census finds no new result |
| adding a term is never obstructed, so there is no last result | no | kept; the frontier is those attempts |
| the closure inside 3 terms, names kept, has 109 results | yes, it counts the merged names | 68 of them remain |

## 6. Open

- **O1.** A closed form for the 68 and the 19. The rounds are computed.

The question whether a sequence that adds a fourth term can return inside
the bound is closed, not open: no change of this seed lowers the number of
terms (`PStep.card_ge`, `PReach.card_ge`; `PStep` admits more steps than the
seed does — a rewrite of any pair, an assertion anywhere — so the bound holds
for every sequence of the seed's changes). An attempt that leaves the bound
never returns, so the closure inside 3 terms is every result with at most 3
terms, and the frontier is exact.

## 7. Nearest known results, and how the findings differ

The nearest result in this repository is the base derivation, whose
identification rewrites every assertion and erases one term. This seed
rewrites one assertion and leaves both terms. The one-term results of the
base are not results here, and neither are the results in which the two
names have become one term. The other base results remain, at the same
bound, and the process still does not terminate.

```
