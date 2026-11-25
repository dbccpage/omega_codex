# prose bundle for atlas/archive/040_genesis_ongoing/paper/eleventh

Part 1. Unique sources: 3.

## `atlas/archive/040_genesis_ongoing/paper/eleventh/change_log.md`

- original: `atlas/archive/040_genesis_ongoing/paper/eleventh/change_log.md`
- sha256: `2dea7bf58e9a92ddc5456cf73806831a6145460655a45b33551d64281f840185`
- words: 566

```markdown
# Change log, eleventh derivation

Each material change, and its reason. Newest last. Commits are on the branch
`worktree-eleventh-derivation`.

1. **`run_contract.md` gained the eleventh derivation's plan and stopping conditions,
   committed before any other work.** Reason: required by
   `prompt/eleventh/prompt.md`. The earlier plans above it are unchanged.

2. **Lean: an eleventh library `Eleventh` in the same Lake package, importing
   `Tenth`; the lakefile gained the target (recorded in
   `paper/change_log.md`).** Targets 1–4 closed: injective writings determine;
   a collision forbids coarser writings; a collision of one relation need not
   be a collision of the other; identifying drops a term and writing does not;
   the ninth's cost/reach/results through the identity; the exchange carries
   determination (`determines_swap`) and changes (`Step11.swap`); the labeled
   witnesses that C-W2 is not the ninth's count. O2 (reading a determining
   collision is not identifying) is paper plus computation.

3. **Layout: a new package `code/eleventh/` importing from the earlier
   packages only what writing leaves intact; no earlier module is
   modified.** Defined afresh: writings, determination, coarser writings,
   the comparison with the ninth, the unchosen labeled exploration.

4. **Bounds lowered relative to the ninth's 5-term run.** Reason: under
   C-W1 the results are the ninth's, already certified at 5 terms with 8
   rounds; writing classification is checked on every explored result
   within 3 terms and 6 rounds (and 2 terms and 8). The labeled reading is
   at 2 terms and 4 rounds. Declared in `Plan` and in the paper (C8′).

5. **Watchlist pin for the eleventh paper's final section.** The census
   gained `paper/eleventh/paper.md` (one hit of the graph-theory term in
   §10). Reason: the gate tracks every watched hit; the body of the paper
   has none.

6. **Review repairs (pull request #27).** No committed number moved (the
   two-term evidence is unchanged); each item corrects a defect found at
   review.
   - *The labeled reading (C-W2) over-counted at three or more terms.*
     `labeled_of` paired a state with every restricted-growth writing, so
     writings related by the state's own automorphisms — the same result up
     to how the terms are written — were counted separately (the bare
     three-term state gave five, not three). It now returns one writing per
     orbit under the state's automorphisms (`writing.py` `writing_orbits`);
     the bell-sum cross-check, which merely re-summed the same per-writing
     count, is replaced by an independent Burnside orbit count
     (`orbit_count_burnside`, flag `labeled_equals_orbit_count`). At two
     terms every writing is its own orbit, so the committed two-term
     evidence is unchanged.
   - *Two injection tests never called the code under test.* In
     `test_compare_with_ninth_notices` the shifted-round and lost-result
     cases changed the exploration and asserted only their own change. They
     now call `compare_with_ninth` and assert the round disagreement, the
     missing result and the failed independent count.
   - *Claims narrowed to their evidence.* D6 is by construction of C-W1, not
     a Lean theorem (`no_third_rel` is `rfl` and mentions no writing). D10 is
     an identity (the C-W1 exploration wraps the ninth's), so only the
     independent count is a check. D8's `collide_keeps_terms` is a card fact
     that a writing does not change (a writing is not a state operation).
     D12's "two results" is the computed `labeled_of`; the Lean `labeled_extra`
     illustrates rather than proves it, and `labeled_cost_is_size` is a
     definitional unfold. K2 is attributed to the committed 2-term 8-round
     run, not a 2-term 4-round run the evidence does not contain.
   - *The reading of "determines" recorded its alternative.* §3 now names the
     weaker term-by-term reading and eliminates it (it does not make the
     assertions recoverable from the writing), rather than leaving it
     unstated.

```

## `atlas/archive/040_genesis_ongoing/paper/eleventh/claim_ledger.md`

- original: `atlas/archive/040_genesis_ongoing/paper/eleventh/claim_ledger.md`
- sha256: `0d008ee54e6fe15702686dae2668e4ae72f5053102cb9f924704ce12a98d4005`
- words: 1217

```markdown
# Claim ledger, eleventh derivation

Status: **given**, **chosen**, **derived**, **computed**, **refuted**, **open**
(see `paper/eleventh/paper.md`). Lean names in namespace `Seed.Eleventh` are in
`lean4/Eleventh/`; names in `Seed.Ninth` are the ninth's. Axiom report:
`evidence/eleventh/lean_axioms.txt`; "std" means the theorem depends on
`propext`, `Classical.choice`, `Quot.sound` only (some on a subset). No
`sorry`, `admit`, or declared axiom occurs anywhere in `lean4/` (scanned by
`code/eleventh/leanreport.py`).

The column **Re-check** says how a cited earlier result was re-checked from
the eleventh seed and whether it *survives a writing that can collide terms
it does not identify*: *no change* (the statement mentions no writing),
*identity* (`NDSt` / `Step9` as `Step11`), *computed again* (eleventh
exploration against the ninth's), or "—" for a claim new to this derivation.

## Given

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| G1, G2⁗, G3″, G6, G7, G11–G14 | The ninth seed, word for word | given | `diff` of `prompt/eleventh/seed_prompt.md` against `prompt/ninth/seed_prompt.md` | — | 9:G* no change | a sentence of the eleventh seed that differs elsewhere |
| G16 | A writing of terms may give two terms the same letter while they remain two; assertions are read from the writing; if two terms are written the same and their assertions differ, the writing does not determine the assertions | given | `prompt/eleventh/seed_prompt.md` | — | — | a sentence making writing a change or an identification |

## Chosen

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| C-W1 | A writing is a reading of a result's terms; a result is a two-relation state; determination is constant multiplicity on every letter-pair rectangle (chosen so the assertions are recoverable from the writing — the weaker term-by-term reading is recorded and eliminated in the paper §3); coarser means further collision | chosen | `code/eleventh/writing.py`; Lean `determines`, `coarser` | — | — | a seed sentence putting the writing in the result |
| C-W2 | Unchosen, kept: the writing tags the result, counted up to renaming letters and up to the state's automorphisms (`writing_orbits`; cross-checked by Burnside, `labeled_equals_orbit_count`); at two terms this equals the per-writing count | chosen (unchosen) | `code/eleventh/state.py` `Labeled`, `code/eleventh/writing.py` `writing_orbits`; Lean `Labeled` | — | — | two writings of one orbit counted as two results |
| C8′ | Bounds: 3 terms / 6 rounds; 3 / 5; 2 / 8; log 2 / 3; labeled 2 / 4 | chosen | `code/eleventh/evidence.py` `Plan` | — | 9:C8′ lowered | — |

## Derived

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| D3 | An injective writing determines the assertions | derived + computed | Lean `inj_determines`, `apart_determines_twoBetween`; `given.json` | std | — | an injective writing whose rectangles are not constant |
| D4 | A collision forbids every coarser writing from determining | derived + computed | Lean `coarser_of_not_determines`; `given.json` `collision_forbids_coarser` | std | — | a coarser writing of a collision that determines |
| D5 | A collision of one relation need not be a collision of the other | derived + computed | Lean `r_collision_not_s`, `no_cross_constraint`; `given.json` `r_collision_not_s` | std | — | every `r`-collision is an `s`-collision |
| D6 | A writing is not a third multiplicity beside `r` and `s` | chosen (C-W1, by construction) | the state is `NDSt`, with no field for a writing; Lean `no_third_rel`, `writing_not_assertion` are definitional (`rfl` on the projections) and do not mention a writing | std | identity on `NDSt` | a seed sentence making writing a multiplicity |
| D8 | Identifying two terms drops a term; a writing is not a state change, so writing them the same leaves both | derived + computed | Lean `identify_drops_a_term` (a card fact); `collide_keeps_terms` records only `twoTerms9.T.card = 2` (the writing absent from state and statement); `writing_not_identify`; `given.json` | std | identity on `Step9.identify` | a colliding writing that drops a term |
| D9 | Under C-W1 fewest changes is the size | derived + computed | Lean `fewest_changes11`; `summary_*.json` `ninth_derivation.same_results` | std | 9:D4 identity | a C-W1 result whose round is not its size |
| D10 | C-W1 results, rounds, sequences and count are the ninth's; count not a product for `n ≥ 2` | derived (identity) + computed | the C-W1 exploration wraps the ninth's, so `same_results`, rounds and sequences agree by construction; the one independent check is `explored_equals_independent_count` (the ninth's orbit count); 9:D10 for the non-product | — | 9:D5, 9:D10 identity / no change | an explored count different from the independent count |
| D11 | Reachability is having a term; jointly free results; exchange carries writings | derived | Lean `reach11_iff`, `results_pair11`, `determines_swap`, `Step11.swap` | std | 9:D8, 9:D5, 9:D16 identity | a pair the criterion admits with no sequence |
| D12 | Under C-W2 the two-term empty state is two results (two writing orbits); the cost is still the size | computed (two results; cost) + illustrated in Lean | `labeled_of` gives two results; `labeled.json`. Lean `labeled_extra` only shows two `Labeled` records with different letter functions differ (not up to renaming); `labeled_cost_is_size` is `rfl` (definition unfold) | std | 9:D4 survives on labeled cost, not on the count | one orbit counted as two results; a labeled cost unequal to size |

## Computed

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| K1 | An `r`-collision that is not an `s`-collision is inhabited; identifying drops a term | computed | `given.json` `r_collision_not_s`, `identify_drops_a_term` | — | — | those witnesses failing |
| K2 | Writing statements about a (state, writing) pair do not follow | computed | `writing_verdicts`; `writing_statements_holding_of_every_writing` empty in the committed 2-term 8-round run (`summary_bound2_rounds8.json`) | — | 9:D14 for state statements, identity | a writing statement true of every writing of every result within 2 terms and 8 rounds |
| K3 | C-W2 at 2 terms and 4 rounds has more results than the ninth | computed | `labeled.json` | — | 9:K results computed again and exceeded | equal labeled and ninth counts at that bound |

## Open

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| O1 | Results beyond the declared bounds | open as a listing | ninth frontier; 9:D11 | — | 9:O2 | — |
| O2 | Reading a determining colliding writing is not the identification of the collided terms | open in Lean | paper §9; Python `read_from` vs `perform` identify | — | — | a Lean identity of those two operations |

## Refuted as readings

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| R1 | Writing is identifying | refuted | G16 "remain two terms"; D8 | — | — | a seed sentence making writing a change of the four kinds |
| R2 | Writing is a third multiplicity | refuted | G16 a writing of terms; D6 | — | — | a seed sentence making writing an assertion |

```

## `atlas/archive/040_genesis_ongoing/paper/eleventh/paper.md`

- original: `atlas/archive/040_genesis_ongoing/paper/eleventh/paper.md`
- sha256: `e302a6afb17110fcab147d5235f2663082b033bc5d6d4d57e6c5ce692bdbf7e3`
- words: 2206

```markdown
# What follows once a writing can collide terms it does not identify

Eleventh derivation. Input: `prompt/eleventh/seed_prompt.md`. Task:
`prompt/eleventh/prompt.md`. Claim IDs refer to `paper/eleventh/claim_ledger.md`;
an ID written `9:D4` refers to the ninth derivation's ledger
(`paper/ninth/claim_ledger.md`, paper `paper/ninth/paper.md`). Lean names in
the namespace `Seed.Eleventh` are in `lean4/Eleventh/`; names in `Seed.Ninth`
are the ninth's (`lean4/Ninth/`). The axiom report for every theorem cited here
is `evidence/eleventh/lean_axioms.txt`. Computed files are in `evidence/eleventh/`,
written by `python code/generate_eleventh.py`.

Every notion below carries one source status: **given**, **chosen**,
**derived**, **computed**, **refuted**, **open**.

Where a result of an earlier derivation is used it is cited and re-checked
from the eleventh seed, and the re-check says whether the result *survives
once a writing can collide terms it does not identify*. The re-check is one
of: *(no change)* the statement mentions no writing; *(identity)* an eleventh
state is a ninth state (`NDSt`) and an eleventh change is a ninth change
(`Step11` as `Step9`); *(computed again)* the eleventh exploration under C-W1
is compared with the ninth's at the same bound.

## 0. Findings in brief

1. The eleventh seed is the ninth (nothing given, two relations, four kinds,
   nothing forbidden) with one passage added: a writing of terms may give two
   terms the same letter while they remain two terms; assertions are read from
   the writing; if two terms are written the same and their assertions differ,
   the writing does not determine the assertions.
2. **A writing is not identifying, and is not a third relation.** Under the
   chosen reading C-W1 it is a function from a result's terms to letters, not
   a multiplicity beside `r` and `s` — by construction, the state having no
   place for it (D6). Identifying two terms drops a term; a writing is not a
   change of the state at all, so it leaves both (D8, `writing_not_identify`).
3. **An injective writing always determines the assertions** (D3,
   `inj_determines`, `apart_determines_twoBetween`). A writing determines
   exactly when, in each relation, the multiplicity is constant on every
   letter-pair rectangle.
4. **A collision forbids every coarser writing from determining** (D4,
   `coarser_of_not_determines`). That is what "same writing, different
   assertions" forbids of every coarser writing.
5. **A collision of one relation does not constrain the other.** Two terms
   written the same, `xry` asserted and nothing with `s`, fails to determine
   `r` and determines `s` (D5, `r_collision_not_s`, `no_cross_constraint`).
6. **The ninth's cost, reachability, jointly free results and non-product
   count survive under C-W1** (D9–D11): the states and the changes are the
   ninth's. Under C-W2 they do not as a *count of results*: a result is a
   state with a writing of its terms up to the state's automorphisms, and the
   two-term state asserting nothing is two labeled results (its two writings
   lie in different orbits; D12). The fewest changes to a labeled result is
   still the size (computed; the Lean `labeled_cost_is_size` only unfolds the
   definition).

## 1. What the seed gives

| ID | Given |
|---|---|
| G1, G2⁗, G3″, G6, G7, G11–G14 | The sentences of the ninth seed, word for word (`diff`) |
| G16 | A writing of terms may give two terms the same letter while they remain two terms. Assertions are read from the writing. If two terms are written the same and their assertions differ, the writing does not determine the assertions. |

## 2. Notions and their sources

| Notion | Source | Note |
|---|---|---|
| term, assertion `xry` or `xsy`, multiplicity, empty beginning, four kinds | given (ninth) | identity on `NDSt` / `Step9` |
| writing; two terms the same letter; remaining two terms | given (G16) | not a change |
| writing recorded as a reading, not in the result | chosen (C-W1) | the result remains a two-relation state |
| writing as a label on the result | chosen unchosen, kept (C-W2) | different results; computed |
| writing as a third multiplicity | refuted as a reading | G16: a writing of *terms* |
| writing as identifying | refuted as a reading | G16: they remain two terms |
| "determines the assertions" | chosen (C-W1) | constant multiplicity on every letter-pair rectangle, each relation |
| "coarser writing" | chosen (C-W1) | writes together every pair the first writes together, and possibly more |
| cost, reachability, results, count under C-W1 | derived (D9–D11) | the ninth's, through the identity |
| injective writings determine; collision forbids coarser; `r` not `s` | derived + computed | `given.json` |

## 3. Readings that had to be chosen

**C-W1 (chosen).** A writing is a function from a result's terms to letters.
A result is still a two-relation state up to sameness (9:C6). The writing
determines the assertions exactly when each relation is constant on every
letter-pair rectangle. A writing `w'` is coarser than `w` when it writes
together every pair `w` writes together, and possibly more.

**C-W2 (unchosen, kept).** A result is a ninth state together with a writing
of its terms, counted up to renaming letters *and* up to the state's own
automorphisms — two writings a term-symmetry of the state carries onto each
other label the same result, since results that differ only in how their
terms are written are the same. `labeled_of` returns one writing per orbit,
and the count is cross-checked against Burnside's orbit count
(`labeled_equals_orbit_count`), independent of that enumeration. At two terms
every writing is its own orbit, so this equals the count of writings there,
and the committed two-term evidence is unchanged; the distinction first bites
at three terms, where the three "one pair shares a letter" writings are one
orbit. Both computed.

An earlier reading paired a state with *every* restricted-growth writing,
which at three or more terms counts a labeled result once per symmetric copy;
that was corrected at review (change log; the two-term evidence did not move).

**The reading of "determines" (chosen), and the alternative not taken.**
"Determines" is read as: in each relation the multiplicity is constant on
every letter-pair rectangle, so the assertions can be *read back* from the
writing alone. The seed gives only the converse direction (two terms written
the same whose assertions differ do not determine); a weaker reading is
available — "no two terms sharing a letter have differing assertions read
term by term" — which asks only that same-lettered terms agree, not that
distinct letter-pairs are separated. The two disagree: two terms with `0 r 0`
and `1 r 1`, written the same, agree term by term yet leave `0 r 1`
unreadable, so the rectangle reading calls them undetermined and the weaker
one determined. The rectangle reading is chosen because "determines" is used
here to mean the assertions are recoverable from the writing, which the
weaker reading does not deliver; the weaker reading is recorded and
eliminated on that ground rather than kept.

C3, C5⁗, C6, C8′, C9 of the ninth paper, unchanged in kind. Bounds used here
(C8′): 3 terms with 6 rounds; 3 terms with 5; 2 terms with 8; full logs at 2
terms and 3 rounds; labeled reading at 2 terms with 4 rounds. Completeness of
the C-W1 results is the ninth's independent count at those bounds (D10).

## 4. What a writing is

**D3.** An injective writing determines the assertions: no two terms share a
letter, so every rectangle is a singleton. Lean `inj_determines`,
`apart_determines_twoBetween`; `given.json` `two_term_between_injective_determines`.

**D4.** If a writing does not determine, neither does any coarser writing.
Lean `coarser_of_not_determines`; `given.json` `collision_forbids_coarser`
(three terms, `0 r 1` once, writing that collides the first two, coarser
writing that collides all three).

**D5.** A collision of one relation need not be a collision of the other.
Two terms, `0 r 1` once, nothing with `s`, both written the same letter:
`r` is not determined, `s` is. Lean `r_collision_not_s`,
`no_cross_constraint`; `given.json` `r_collision_not_s`.

**D6.** A writing is not a third multiplicity beside `r` and `s`. This is
the chosen reading C-W1, by construction: the state is `NDSt`, which has no
field for a writing. The Lean `no_third_rel` and `writing_not_assertion` are
`⟨rfl, rfl⟩` about the two projections and do not mention a writing; they are
not cited as a proof of D6.

**D8.** Identifying two terms drops a term (`identify_drops_a_term`, a
genuine card fact). A writing is not a change of the state, so writing two
terms the same leaves the state and its two terms as they were; the Lean
`collide_keeps_terms` records only that the two-term state has two terms
(`twoTerms9.T.card = 2`), the writing being absent from the statement because
it is absent from the state. `writing_not_identify` bundles the two; `given.json`
`identify_drops_a_term`, `collide_keeps_two_terms`.

The writing statements (injective; determines; collides; collides in `r`
only) each hold of some writing of some result and fail of some writing of
some result within 2 terms and 8 rounds (`writing_verdicts`;
`writing_statements_holding_of_every_writing` empty there).

## 5. What of the ninth survives

**D9.** Under C-W1 the fewest changes to a result is its size. Lean
`fewest_changes11` (the ninth's `fewest_changes9`). A writing is not counted
among terms or assertions.

**D10.** The C-W1 results, rounds and shortest-sequence counts are the
ninth's at the same bound. This is an identity, not a second computation:
the C-W1 exploration is the ninth's (`eleventh.explore.explore` wraps
`ninth.explore.explore`), so the result, round and sequence comparisons in
`compare_with_ninth` agree by construction and show only determinism. The one
independent check is the count: every run's explored results equal the
ninth's orbit count (`explored_equals_independent_count`). The count is not a
product for `n ≥ 2` (9:D10, no change: a writing is not in the count).

**D11.** Reachability is having a term, or the start is empty. Lean
`reach11_iff`. Jointly free results: `results_pair11`. The exchange carries
determination (`determines_swap`) and carries every change (`Step11.swap`).

## 6. The unchosen label

**D12.** Under C-W2 a ninth state may be several results, one per writing
orbit. The two-term state asserting nothing has two writings, `(0, 1)` and
`(0, 0)`, in different orbits, so it is two labeled results, both at cost 2,
the size (computed, `labeled.json`). The Lean `labeled_extra` shows only that
two `Labeled` records with different letter *functions* are unequal — its
`letter : ℕ → ℕ` is neither up to renaming letters nor restricted to the
terms — so it illustrates rather than proves "two results"; the two-results
count is the computed `labeled_of`. The labeled exploration at 2 terms and 4
rounds has more results than the ninth's (`labeled.json`). The ninth's
"fewest changes is the size" survives on labeled results (computed;
`labeled_cost_is_size` is a definitional unfold, `t.size = t.state.size`);
the ninth's *count* does not.

## 7. The task's questions

- **When does the writing determine the assertions?** Exactly when each
  relation is constant on every letter-pair rectangle (C-W1). In particular
  every injective writing determines (D3).
- **What does a collision forbid of every coarser writing?** Determining
  the assertions (D4).
- **Does a collision of one relation constrain the other?** No (D5).
- **Which of the ninth's cost, reachability, results and count survive?**
  All four under C-W1. Under C-W2 the result-set and the count are larger;
  cost-as-size and has-a-term reachability of the underlying state survive.

## 8. What does not follow

Each item has two legal witnesses, or a proof of independence.

- Every writing determines the assertions — fails: two terms, `0 r 1`, both
  written the same; holds: any injective writing.
- Every writing collides — fails: the empty state's only writing; holds: the
  colliding writing of two terms with `0 r 1`.
- A collision of `r` is a collision of `s` — fails: D5; holds: two terms,
  `0 r 1` and `0 s 1`, both written the same.
- Writing two terms the same is identifying them — refuted by G16 and D8.
- The ninth's count of results is the labeled count — fails: two writings of
  the two-term empty state; holds: the empty state, one writing.

## 9. Open

- O1. Results beyond the declared bounds: the frontier of the ninth
  exploration is the C-W1 frontier; the ninth's two-term closed form (9:D11)
  gives every round with at most two terms.
- O2. Whether a writing that determines, read as letter-pair multiplicities,
  is the same two-relation state as the identification of every pair it
  collides: it is not (identifying *adds* multiplicities; reading takes the
  constant value). Recorded here rather than closed as a Lean identity of
  two different operations.

## 10. Nearest known results, and how the findings differ

References are from memory; no network was used, so they are unchecked.

- **Quotient of a labelled two-coloured multigraph.** D3–D5 classify a
  writing of the vertices as determining the arcs exactly when every pair of
  labels sees one multiplicity in each colour. That is not a graph
  homomorphism (which would send arcs to arcs) and not a contraction (which
  would identify vertices and *add* the arcs, D8). A collision forbids every
  coarser labelling from determining (D4), the usual monotonicity of a
  partition refinement, here read on two colours independently (D5).
- **Enumeration of two-coloured multigraphs up to relabelling.** D9–D11 are
  the ninth's: the results up to writing are the ninth's, the distance from
  empty is vertices plus arcs of either colour, a writing not counted. D12
  is that tagging each result with a partition of its vertices, up to the
  graph's automorphisms, makes that count fail (the two-vertex empty graph,
  two partitions, two results).

```
