# prose bundle for atlas/archive/040_genesis_ongoing/paper/thirteenth

Part 1. Unique sources: 3.

## `atlas/archive/040_genesis_ongoing/paper/thirteenth/change_log.md`

- original: `atlas/archive/040_genesis_ongoing/paper/thirteenth/change_log.md`
- sha256: `196905b76d4829910a748f7db4139d101428641d5f25857fe10940ccdd04d5c1`
- words: 506

```markdown
# Change log, thirteenth derivation

Each material change, and its reason. Newest last. Commits are on the branch
`worktree-thirteenth-derivation`.

1. **`run_contract.md` gained the thirteenth derivation's plan and stopping conditions,
   committed before any other work.** Reason: required by
   `prompt/thirteenth/prompt.md`. The earlier plans above it are unchanged.

2. **Lean: a thirteenth library `Thirteenth` in the same Lake package, importing
   `Twelfth`; the lakefile gained the target (recorded in
   `paper/change_log.md`).** Targets 1–4 closed: the coarser writing is the
   sum of the two relations; it determines the finer one when nothing is
   asserted and fails on `0 r 1`; adding in `r` and adding in `s` land on
   the same coarser writing; the size descends; the ninth's
   cost/reach/results through the identity; the exchange keeps the coarser
   writing (`coarse_swap`) and carries changes (`Step13.swap`); the coarser
   witnesses that C-C2 is not the ninth's count. O2 (preimages up to
   rewriting) is paper plus computation.

3. **Layout: a new package `code/thirteenth/` importing from the earlier
   packages only what the coarser writing leaves intact; no earlier
   module is modified.** Defined afresh: coarser writings, whether they
   determine the finer one, same coarser result, the comparison with the
   ninth, the unchosen coarser exploration.

4. **Bounds lowered relative to the ninth's 5-term run.** Reason: under
   C-C1 the results are the ninth's, already certified at 5 terms with 8
   rounds; coarser classification is checked on every result within
   3 terms and 6 rounds (and 2 terms and 8). The coarser reading is at 2
   terms and 5 rounds. Declared in `Plan` and in the paper (C8′).

5. **Watchlist pin for the thirteenth paper's final section.** The census
   gained `paper/thirteenth/paper.md` (hits of graph-theory terms in §10).
   Reason: the gate tracks every watched hit; the body of the paper has
   none.

6. **Review repairs (pull request #29).** Each item corrects a defect found
   at review; the committed swap-collapse counts move (see below).
   - *The "swap collapses" count treated differing written tuples as
     different results.* `invariants.py` `swap_collapses` and
     `follows.py` `swap_same_coarse` tested `state.r != state.s` for "the
     exchange is a different finer result". A state and its exchange can have
     differing `r` and `s` tuples yet be the same result up to renaming the
     terms (for example `2::1-1*1|0-0*1`, whose exchange renames to itself).
     Both now test `not same(state, swap(state))`. The committed
     `swap_collapses` fall accordingly: 1532→1516 at 2/8, 130→124 at 3/5,
     502→492 at 3/6 (8 at 2/3 unchanged); the CSV column and `coarse_verdicts`
     follow. A regression test pins that a self-symmetric state is excluded.
   - *Claims narrowed to their evidence.* D10 is an identity (the C-C1
     exploration wraps the ninth's), so only the independent count is a
     check. K2 is attributed to the committed 2-term 8-round run, not a
     2-term 4-round run the evidence does not contain.

7. **Definitional-citation gate (`ci/check_definitional_citations.py`).** The
   new OEWAS gate flagged D6 ("the coarser writing is not a third
   multiplicity") as marked *derived* on `no_third_rel`/`coarse_not_assertion`,
   which are `rfl` on the projections and never name the coarser writing. D6
   is now marked chosen by construction (the state is `NDSt`, no coarse
   field); the Lean is definitional, not a proof of it.

```

## `atlas/archive/040_genesis_ongoing/paper/thirteenth/claim_ledger.md`

- original: `atlas/archive/040_genesis_ongoing/paper/thirteenth/claim_ledger.md`
- sha256: `476251c84c8d0a120484fabca329724abd9ddec70b0c1e52a03a10caee312fb9`
- words: 1151

```markdown
# Claim ledger, thirteenth derivation

Status: **given**, **chosen**, **derived**, **computed**, **refuted**, **open**
(see `paper/thirteenth/paper.md`). Lean names in namespace `Seed.Thirteenth` are in
`lean4/Thirteenth/`; names in `Seed.Ninth` are the ninth's. Axiom report:
`evidence/thirteenth/lean_axioms.txt`; "std" means the theorem depends on
`propext`, `Classical.choice`, `Quot.sound` only (some on a subset). No
`sorry`, `admit`, or declared axiom occurs anywhere in `lean4/` (scanned by
`code/thirteenth/leanreport.py`).

The column **Re-check** says how a cited earlier result was re-checked from
the thirteenth seed and whether it *survives a coarser writing that forgets
which relation asserted*: *no change* (the statement mentions no coarser
writing), *identity* (`NDSt` / `Step9` as `Step13`), *computed again*
(thirteenth exploration against the ninth's), or "—" for a claim new to this
derivation.

## Given

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| G1, G2⁗, G3″, G6, G7, G11–G14 | The ninth seed, word for word | given | `diff` of `prompt/thirteenth/seed_prompt.md` against `prompt/ninth/seed_prompt.md` | — | 9:G* no change | a sentence of the thirteenth seed that differs elsewhere |
| G18 | A coarser writing of an assertion forgets whether it was written with `r` or with `s`; every result is recorded also in that coarser writing; two results that differ only in which relation wrote their assertions may be the same coarser result | given | `prompt/thirteenth/seed_prompt.md` | — | — | a sentence making the coarser writing a third multiplicity or a fifth kind of change |

## Chosen

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| C-C1 | The coarser writing is the sum of the two multiplicities, recorded on the result; a result is a two-relation state | chosen | `code/thirteenth/coarse.py`; Lean `coarse` | — | — | a seed sentence putting the coarser writing in the result as its identity |
| C-C2 | Unchosen, kept: the result is the coarser writing | chosen (unchosen) | `code/thirteenth/explore.py` `explore_coarse`; Lean `coarse_extra` | — | — | — |
| C8′ | Bounds: 3 terms / 6 rounds; 3 / 5; 2 / 8; log 2 / 3; coarser 2 / 5 | chosen | `code/thirteenth/evidence.py` `Plan` | — | 9:C8′ lowered | — |

## Derived

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| D3 | The coarser writing determines the finer one iff nothing is asserted | derived + computed | Lean `determines_of_nothing`, `empty_determines`, `not_determines_twoBetween`; `given.json`; 4 of 518 results at 3 terms / 6 rounds | std | — | a state asserting something with a unique finer preimage; an empty-assertion state with two preimages |
| D4 | Adding in `r` and adding in `s` land on the same coarser writing; exchange keeps it | derived + computed | Lean `coarse_addAssertion_r_s`, `coarse_swap`; `given.json` `add_r_or_s_same_coarser` | std | — | an add-`r` / add-`s` pair with different coarser writings |
| D5 | Two finer results that differ only in which relation wrote the assertion may be the same coarser result; a collision on one pair does not constrain another | derived + computed | Lean `r_and_s_same_coarse`, `coarse_extra`, `no_cross_constraint`; `given.json` `r_and_s_same_coarser` | std | — | `0 r 1` and `0 s 1` having different coarser writings |
| D6 | The coarser writing is not a third multiplicity beside `r` and `s` | chosen (by construction) | the state is `NDSt`, with no field for the coarser writing; Lean `no_third_rel`, `coarse_not_assertion` are `rfl` on the projections and do not mention the coarser writing | std | identity on `NDSt` | a seed sentence making the coarser writing a multiplicity of a third relation |
| D8 | The size of the coarser writing equals the size of the finer state; having a term is preserved | derived + computed | Lean `size_coarse`, `coarse_cost_descends`, `coarse_has_term`; `given.json` `size_descends_between` | std | 9:D4 identity on size | a coarser writing whose size differs from its finer state's |
| D9 | Under C-C1 fewest changes is the size; the cost descends | derived + computed | Lean `fewest_changes13`; `summary_*.json` `ninth_derivation.same_results` | std | 9:D4 identity | a C-C1 result whose round is not its size |
| D10 | C-C1 results, rounds, sequences and count are the ninth's; count not a product for `n ≥ 2` | derived (identity) + computed | the C-C1 exploration wraps the ninth's, so `same_results`, rounds and sequences agree by construction; the one independent check is `explored_equals_independent_count` (the ninth's orbit count); 9:D10 for the non-product | — | 9:D5, 9:D10 identity / no change | an explored count different from the independent count |
| D11 | Reachability is having a term; jointly free results; exchange keeps the coarser writing | derived | Lean `reach13_iff`, `results_pair13`, `coarse_swap`, `Step13.swap`, `coarse_has_term` | std | 9:D8, 9:D5, 9:D16 identity | a pair the criterion admits with no sequence |
| D12 | Under C-C2 `0 r 1` and `0 s 1` are one result; 25 coarser results against 101 ninth results at 2 terms / 5 rounds; cost-as-size survives | derived + computed | Lean `coarse_extra`; `coarse.json` | std | 9:D4 survives as size; 9:D5, 9:D10 fail as a count | equal coarser and ninth counts at that bound; a coarser cost not equal to the size |

## Computed

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| K1 | `0 r 1` and `0 s 1` same coarser, different finer; empty determines; size descends; add-`r` / add-`s` same coarser | computed | `given.json` | — | — | those witnesses failing |
| K2 | Coarser statements about a result do not follow | computed | `coarse_verdicts`; `coarse_statements_holding_of_every_result` empty in the committed `summary_bound2_rounds8.json`. The exchange statement counts a result different from its exchange up to writing (`not same`), not merely differing `r`/`s` tuples (corrected at review) | — | 9:D14 for state statements, identity | a coarser statement true of every result within 2 terms and 8 rounds |
| K3 | C-C2 at 2 terms and 5 rounds has 25 results against the ninth's 101; seventh independent count agrees | computed | `coarse.json` | — | 9:K results computed again and quotiented | equal coarser and ninth counts at that bound |

## Open

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| O1 | Results beyond the declared bounds | open as a listing | ninth frontier; 9:D11; seventh two-term form for C-C2 | — | 9:O2 | — |
| O2 | Number of finer preimages up to rewriting of terms | open in Lean | paper §9; Python `splits` in a fixed writing | — | — | a Lean enumeration of preimages up to rewriting |

```

## `atlas/archive/040_genesis_ongoing/paper/thirteenth/paper.md`

- original: `atlas/archive/040_genesis_ongoing/paper/thirteenth/paper.md`
- sha256: `d285086dbe19053967300c3d95febd0103ee4d44be81a70c0a451995aff1d7ae`
- words: 2255

```markdown
# What follows once a coarser writing forgets which relation asserted

Thirteenth derivation. Input: `prompt/thirteenth/seed_prompt.md`. Task:
`prompt/thirteenth/prompt.md`. Claim IDs refer to `paper/thirteenth/claim_ledger.md`;
an ID written `9:D4` refers to the ninth derivation's ledger
(`paper/ninth/claim_ledger.md`, paper `paper/ninth/paper.md`). Lean names in
the namespace `Seed.Thirteenth` are in `lean4/Thirteenth/`; names in `Seed.Ninth`
are the ninth's (`lean4/Ninth/`). The axiom report for every theorem cited here
is `evidence/thirteenth/lean_axioms.txt`. Computed files are in `evidence/thirteenth/`,
written by `python code/generate_thirteenth.py`.

Every notion below carries one source status: **given**, **chosen**,
**derived**, **computed**, **refuted**, **open**.

Where a result of an earlier derivation is used it is cited and re-checked
from the thirteenth seed, and the re-check says whether the result *survives
once a coarser writing of an assertion forgets whether it was written with
`r` or with `s`*. The re-check is one of: *(no change)* the statement
mentions no coarser writing; *(identity)* a thirteenth state is a ninth
state (`NDSt`) and a thirteenth change is a ninth change (`Step13` as
`Step9`); *(computed again)* the thirteenth exploration under C-C1 is
compared with the ninth's at the same bound.

## 0. Findings in brief

1. The thirteenth seed is the ninth (nothing given, two relations, four
   kinds, nothing forbidden) with one passage added: a coarser writing of an
   assertion forgets whether it was written with `r` or with `s`; every
   result is recorded also in that coarser writing; two results that differ
   only in which relation wrote their assertions may be the same coarser
   result.
2. **The coarser writing is not a third relation.** Under the chosen reading
   C-C1 it is the one-relation state whose multiplicity at each pair is the
   sum of the `r` and `s` multiplicities (a seventh state), computed from
   the result, not a multiplicity beside `r` and `s` (D6, `no_third_rel`,
   `coarse_not_assertion`).
3. **The coarser writing determines the finer one exactly when nothing is
   asserted** (D3, `determines_of_nothing`, `not_determines_twoBetween`).
   The splits of a sum `N` are the pairs `(A, B)` with `A + B = N`; that
   pair is unique iff `N` is zero. Within 3 terms and 6 rounds, 4 results
   determine (the empty-assertion states on 0–3 terms) and 514 do not.
4. **Two finer results that differ only in which relation wrote the
   assertion may be the same coarser result.** `0 r 1` and `0 s 1` are
   different finer results and the same coarser result (D5, `coarse_extra`,
   `r_and_s_same_coarse`). Adding in `r` and adding in `s` land on the same
   coarser writing (D4, `coarse_addAssertion_r_s`).
5. **A coarser collision on one pair does not constrain another.** The two
   splits of `0-1` agree on the loop `(0, 0)` (D5, `no_cross_constraint`).
6. **The ninth's cost, reachability, jointly free results and non-product
   count survive under C-C1** (D9–D11): the states and the changes are the
   ninth's. The size of the coarser writing equals the size of the finer
   state (`size_coarse`), and the coarser writing has a term exactly when
   the finer state has one (`coarse_has_term`), so cost and reachability
   *descend*. Under C-C2 they do not as a *count of results*: at 2 terms
   and 5 rounds the ninth has 101 results and the coarser writing has 25
   (the seventh's count); `0 r 1` and `0 s 1` collapse (D12, `coarse_extra`).

## 1. What the seed gives

| ID | Given |
|---|---|
| G1, G2⁗, G3″, G6, G7, G11–G14 | The sentences of the ninth seed, word for word (`diff`) |
| G18 | A coarser writing of an assertion forgets whether it was written with `r` or with `s`. For every result, record also its coarser writing. Two results that differ only in which relation wrote their assertions may be the same coarser result. |

## 2. Notions and their sources

| Notion | Source | Note |
|---|---|---|
| term, assertion `xry` or `xsy`, multiplicity, empty beginning, four kinds | given (ninth) | identity on `NDSt` / `Step9` |
| coarser writing of an assertion | given (G18) | not a change |
| coarser writing as the sum of the two multiplicities, recorded on the result | chosen (C-C1) | the result remains a two-relation state |
| coarser writing as the result | chosen unchosen, kept (C-C2) | fewer results; computed |
| coarser writing as a third multiplicity | refuted as a reading | G18: a writing that *forgets* which relation |
| "same coarser result" | chosen (C-C1) | same one-relation state up to rewriting of terms |
| "determines the finer one" | chosen (C-C1) | unique two-relation preimage |
| cost, reachability, results, count under C-C1 | derived (D9–D11) | the ninth's, through the identity |
| coarser writing of `0 r 1` equals that of `0 s 1`; size descends | derived + computed | `given.json` |

## 3. Readings that had to be chosen

**C-C1 (chosen).** The coarser writing of a two-relation state is the
one-relation state whose multiplicity at each ordered pair is the sum of
the `r` and `s` multiplicities. A result is still a two-relation state up
to sameness (9:C6). "Record also its coarser writing" is extra data on the
result, not a third multiplicity. Two finer results are the same coarser
result when those one-relation states are the same up to rewriting of
terms.

**C-C2 (unchosen, kept).** A result *is* the coarser writing. Two finer
states with the same sum are one result. Both computed.

C3, C5⁗, C6, C8′, C9 of the ninth paper, unchanged in kind. Bounds used here
(C8′): 3 terms with 6 rounds; 3 terms with 5; 2 terms with 8; full logs at 2
terms and 3 rounds; coarser reading at 2 terms with 5 rounds. Completeness of
the C-C1 results is the ninth's independent count at those bounds (D10).
Completeness of the C-C2 results is the seventh's independent count (D12).

## 4. What the coarser writing is

**D3.** The coarser writing determines the finer one exactly when nothing
is asserted. Lean `determines_of_nothing`, `empty_determines`,
`not_determines_twoBetween`; `given.json` `empty_determines`,
`two_term_between_determines`. The number of finer splits of a writing of
the terms is the product of `N(p) + 1` over ordered pairs; that product is
1 iff nothing is asserted. Within 3 terms and 6 rounds, 4 results
determine and 514 do not (`summary_bound3_rounds6.json`).

**D5.** Two finer results that differ only in which relation wrote the
assertion may be the same coarser result. Two terms, `0 r 1` once, nothing
with `s`, and the exchange of the relations: different finer, same coarser.
Lean `r_and_s_same_coarse`, `coarse_extra`, `no_cross_constraint`;
`given.json` `r_and_s_same_coarser`. The collision is on the pair `(0, 1)`;
the loop `(0, 0)` is split the same way in both (nothing asserted there).

**D4.** Adding in `r` and adding in `s` land on the same coarser writing
and differ as finer results. Lean `coarse_addAssertion_r_s`; `given.json`
`add_r_or_s_same_coarser`. Exchanging the relations keeps the coarser
writing (`coarse_swap`).

**D6.** The coarser writing is not a third multiplicity beside `r` and
`s`. Lean `no_third_rel`, `coarse_not_assertion`. The state is `NDSt`; the
coarser writing is a seventh state (`NSt`).

**D8.** The size of the coarser writing equals the size of the finer
state (terms counted once, both totals). Lean `size_coarse`,
`coarse_cost_descends`; `given.json` `size_descends_between`. The coarser
writing has a term exactly when the finer state has one (`coarse_has_term`).

The coarser statements (determines the finer one; unique split; exchange
is a different finer result with the same coarser writing; both relations
used) each hold of some result and fail of some result within 2 terms and
8 rounds (`coarse_verdicts`; `coarse_statements_holding_of_every_result`
empty in the committed `summary_bound2_rounds8.json`). None holds of every
result. "A different finer result with the same coarser writing" is read as
difference up to writing (`not same`), not as differing written tuples: a
state and its exchange can have differing `r` and `s` tuples yet be the same
result up to renaming the terms, and those are excluded (corrected at
review; change log).

## 5. What of the ninth survives

**D9.** Under C-C1 the fewest changes to a result is its size. Lean
`fewest_changes13` (the ninth's `fewest_changes9`). A coarser writing is
not counted among terms or assertions. The size of the coarser writing is
that same number, so the cost *descends*.

**D10.** The C-C1 results, rounds and shortest-sequence counts are the
ninth's at the same bound. This is an identity, not a second computation:
the C-C1 exploration is the ninth's (`thirteenth.explore.explore` wraps
`ninth.explore.explore`), so the result, round and sequence comparisons in
`compare_with_ninth` agree by construction and show only determinism (518
results at 3 terms and 6 rounds, 140 at 3 and 5, 1556 at 2 and 8, 12 at 2
and 3). The one independent check is the count: every run's explored results
equal the ninth's orbit count (`explored_equals_independent_count`). The
count is not a product for `n ≥ 2` (9:D10, no change: a coarser writing is
not in the C-C1 count).

**D11.** Reachability is having a term, or the start is empty. Lean
`reach13_iff`. Jointly free results: `results_pair13`. The exchange keeps
the coarser writing (`coarse_swap`) and carries every change
(`Step13.swap`). The has-a-term criterion *descends* (`coarse_has_term`).

## 6. The unchosen coarser result

**D12.** Under C-C2 two ninth states may be one result. `0 r 1` and
`0 s 1` are the same coarser result. Lean `coarse_extra`. The coarser
exploration at 2 terms and 5 rounds has 25 results against the ninth's
101 (`coarse.json`); the 25 are the seventh's independent count of
one-relation states within that bound. The ninth's "fewest changes is the
size" *survives* on coarser results (every finer preimage has that size;
`coarse_cost_equals_size`). Jointly free as a count of pairs of parts does
not: `(A, 0)` and `(0, A)` collapse. The non-product of the ninth becomes
the seventh's one-relation count.

## 7. The task's questions

- **When does the coarser writing determine the finer one?** Exactly when
  nothing is asserted (D3).
- **When are two finer results that disagree in which relation wrote the
  assertion the same coarser result?** When they have the same terms (up to
  rewriting) and the same sum of multiplicities; in particular whenever one
  is the exchange of the other, and whenever one is obtained from the other
  by moving assertions between `r` and `s` while keeping the sum (D4, D5).
- **Do the ninth's cost and reachability descend to the coarser writing?**
  Yes: size is preserved (`size_coarse`) and having a term is preserved
  (`coarse_has_term`). Under C-C1 they are the ninth's. Under C-C2 they
  remain the size and the has-a-term criterion of the coarser writing.
- **Which of the ninth's results and count survive?** All of them under
  C-C1. Under C-C2 the result-set and the count are strictly smaller once
  anything is asserted; jointly-free-as-a-product and the non-product count
  of two-relation states do not survive as counts of coarser results.

## 8. What does not follow

Each item has two legal witnesses, or a proof of independence.

- The coarser writing always determines the finer one — fails: `0 r 1`
  (two splits); holds: nothing asserted.
- Two finer results that differ in which relation wrote the assertion are
  always different coarser results — fails: D5; holds: `0 r 1` once versus
  `0 r 1` twice (different sums).
- The two relations always both assert something — fails: `0 r 1`, nothing
  with `s`; holds: `0 r 1` and `0 s 1`.
- The ninth's count of results is the coarser count — fails: 101 against 25
  at 2 terms and 5 rounds; holds: the empty state, round 0.

## 9. Open

- O1. Results beyond the declared bounds: the frontier of the ninth
  exploration is the C-C1 frontier; the ninth's two-term closed form (9:D11)
  gives every round with at most two terms. The seventh's two-term closed
  form gives every C-C2 round with at most two terms.
- O2. The number of finer preimages of a coarser writing, up to rewriting
  of terms (not just in a fixed writing): the Python `splits` counts in a
  fixed writing; Lean proves uniqueness only for the empty-assertion case
  and exhibits one collision. Recorded here rather than closed as a Lean
  enumeration of preimages.

## 10. Nearest known results, and how the findings differ

References are from memory; no network was used, so they are unchecked.

- **Forgetting the colour of a two-coloured multigraph.** D3–D5 classify
  the map that adds the two colours' multiplicities pair by pair. That is
  not a graph homomorphism (which would send arcs of one colour to arcs of
  one colour) and not the ninth's exchange (which swaps the colours without
  adding them). The fibre is a product of simplices, one per ordered pair,
  unique only at zero (D3).
- **Edit distance from the empty two-coloured multigraph.** D9–D11 are the
  ninth's: the results up to writing are the ninth's, the distance from
  empty is vertices plus arcs of either colour, a coarser writing not
  counted. D8 is that this distance equals the distance of the
  one-coloured image (the size descends). D12 is that taking the
  one-coloured image as the result makes the count fail (101 two-coloured
  writings against 25 one-coloured, at 2 vertices and 5 edits).
- **Pólya enumeration of two-coloured versus one-coloured multigraphs.**
  D10 is the ninth's count, the coarser writing not in the cycle index.
  The coarser reading's 25 results are the seventh's enumeration, not that
  two-coloured count.

What appears to be specific to this seed: that recording a coarser writing
which forgets which relation asserted classifies the ninth's results
without adding a third relation; that the coarser writing determines the
finer one only when nothing is asserted; that a collision of one pair does
not constrain another; and that the ninth's collapses and independence
survive exactly so long as the coarser writing is kept off the identity of
the result.

```
