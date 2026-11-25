# prose bundle for atlas/archive/040_genesis_ongoing/paper/fifteenth

Part 1. Unique sources: 3.

## `atlas/archive/040_genesis_ongoing/paper/fifteenth/change_log.md`

- original: `atlas/archive/040_genesis_ongoing/paper/fifteenth/change_log.md`
- sha256: `aa5c3a60174d47218021d0909b8d255fe87ae2f9b2f1905db92add1abb0844e0`
- words: 623

```markdown
# Change log, fifteenth derivation

Each material change, and its reason. Newest last. Commits are on the branch
`worktree-fifteenth-derivation`.

1. **`run_contract.md` gained the fifteenth derivation's plan and stopping conditions,
   committed before any other work.** Reason: required by
   `prompt/fifteenth/prompt.md`. The earlier plans above it are unchanged.

2. **Lean: a fifteenth library `Fifteenth` in the same Lake package, importing
   `Fourteenth`; the lakefile gained the target (recorded in
   `paper/change_log.md`).** Targets 1–4 closed: admission records
   (`reaching`, `admitted`); reaching does not admit
   (`reaching_does_not_admit`); every reached result can be admitted
   (`every_reached_can_be_admitted`); admission is not an assertion and not
   a kind; admission of `r` is admission of `s` as records of a result;
   the ninth's cost/reach/results through the identity; the exchange keeps
   the admission record (`admission_swap`, `Step15.swap`); the tagged
   witnesses that C-A2 is not the ninth's count. O2 (`Step9` to
   `Admission`) is paper: `Step9` is a `Prop`.

3. **Layout: a new package `code/fifteenth/` importing from the earlier
   packages only what admission-not-given-by-reaching leaves intact; no
   earlier module is modified.** Defined afresh: admission records, whether
   they are assertions of either relation, whether every reached result can
   be admitted, whether admission of one relation constrains the other, the
   comparison with the ninth, the unchosen tagged exploration.

4. **Bounds lowered relative to the ninth's 5-term run.** Reason: under
   C-A1 the results are the ninth's, already certified at 5 terms with 8
   rounds; admission classification is checked on every performed change
   within 3 terms and 6 rounds (and 2 terms and 8). The tagged reading is
   at 2 terms and 5 rounds. Declared in `Plan` and in the paper (C8′).

5. **Watchlist pin for the fifteenth paper's final section.** The census
   gained `paper/fifteenth/paper.md` (hits of graph-theory terms in §10).
   Reason: the gate tracks every watched hit; the body of the paper has
   none.

6. **Review repairs (pull request #31).** No committed number moved; each
   item corrects a defect found at review.
   - *The cross-relation check compared a value with a copy of itself.*
     `check_admissions` compared `admission_of_reaching(arrived)` with the
     record it had already computed from the same function on the same state,
     so it could not disagree. It now compares each result's record with the
     record of its `r/s` exchange (`swap`), which a relation-dependent record
     would break; a test drives it with such a record.
   - *Two injection tests never called the code under test.* In
     `test_compare_with_ninth_notices` the lost-result case removed a result
     and asserted only its own change; it now calls `compare_with_ninth` and
     asserts the missing result and the failed independent count.
   - *Claims narrowed to their evidence.* The admission model is a constant
     under the chosen reading C-A1 (reaching leaves not-admitted; every
     result can be admitted; the record names no relation), so D3–D8 are by
     construction, not derived; their Lean theorems are definitional
     (`reaching_does_not_admit`, `admission_not_a_kind`, `r_admission_is_s`,
     `admission_swap` are `reaching = .notAdmitted` or `x = x`; `no_third_rel`
     is `rfl`) and are no longer cited as proofs. "Every reached result can be
     admitted" (D6) is the chosen reading C-A1, not a derived fact; its Lean
     `every_reached_can_be_admitted` is the C-A2 record constructor. D10 is an
     identity (the C-A1 exploration wraps the ninth's), so only the
     independent count is a check. D12's `tagged_cost_fails` is an upper bound
     (a route of 2); the minimum of 2 is computed. §8's items are refuted by
     the chosen reading rather than given absent or mismatched witnesses.

7. **Definitional-citation gate.** The gate flagged D11's ledger row for
   citing `admission_swap`/`admission_swap_admitted` (`reaching = reaching`,
   `admitted = admitted`) as *derived*; the row now discloses that the
   exchange-keeps-record part is definitional (matching the paper §5).

## Whole-repo review repairs (2026-09-23)

- F009: printed two cited Fourteenth witnesses and regenerated the Lean report and manifest. F012: admission availability in given.json now calls the model function, with an injected drift test; regenerated evidence. No claim or theorem statement changed.

```

## `atlas/archive/040_genesis_ongoing/paper/fifteenth/claim_ledger.md`

- original: `atlas/archive/040_genesis_ongoing/paper/fifteenth/claim_ledger.md`
- sha256: `8b6201de03fb52ac14ba7cf9225edda0d0025ce9c98755064866864a20ae0d4d`
- words: 1242

```markdown
# Claim ledger, fifteenth derivation

Status: **given**, **chosen**, **derived**, **computed**, **refuted**, **open**
(see `paper/fifteenth/paper.md`). Lean names in namespace `Seed.Fifteenth` are in
`lean4/Fifteenth/`; names in `Seed.Ninth` are the ninth's. Axiom report:
`evidence/fifteenth/lean_axioms.txt`; "std" means the theorem depends on
`propext`, `Classical.choice`, `Quot.sound` only (some on a subset). No
`sorry`, `admit`, or declared axiom occurs anywhere in `lean4/` (scanned by
`code/fifteenth/leanreport.py`).

The column **Re-check** says how a cited earlier result was re-checked from
the fifteenth seed and whether it *survives a reached result not thereby
admitted*: *no change* (the statement mentions no admission),
*identity* (`NDSt` / `Step9` as `Step15`), *computed again* (fifteenth
exploration against the ninth's), or "—" for a claim new to this derivation.

## Given

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| G1, G2⁗, G3″, G6, G7, G11–G14 | The ninth seed, word for word | given | `diff` of `prompt/fifteenth/seed_prompt.md` against `prompt/ninth/seed_prompt.md` | — | 9:G* no change | a sentence of the fifteenth seed that differs elsewhere |
| G15 | A result of the changes is reached; whether it is admitted is not given by the reaching; record for every result whether it is admitted; reaching a result does not make it admitted | given | `prompt/fifteenth/seed_prompt.md` | — | — | a sentence making reaching admit, or making admission an assertion or a fifth kind |

## Chosen

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| C-A1 | Admission is recorded with the result; a result is a two-relation state; reaching leaves not-admitted; every reached result can be admitted by a record that is not a change | chosen | `code/fifteenth/admission.py`; Lean `reaching`, `admitted`, `every_reached_can_be_admitted` | — | — | a seed sentence putting admission in the result as its identity |
| C-A2 | Unchosen, kept: admission record tags the result | chosen (unchosen) | `code/fifteenth/state.py` `Tagged`; Lean `Tagged` | — | — | — |
| C8′ | Bounds: 3 terms / 6 rounds; 3 / 5; 2 / 8; log 2 / 3; tagged 2 / 5 | chosen | `code/fifteenth/evidence.py` `Plan` | — | 9:C8′ lowered | — |

## Derived

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| D3 | Admission is not an assertion of `r` or of `s` | chosen (by construction: the record is `admitted`/`not-admitted`) + computed | Lean `admission_not_assertion` is a case split on the two constructors; `reaching_does_not_admit` is `reaching = .notAdmitted`; `given.json` `first_admission_is_assertion` false | none | — | a record written `xry` or `xsy` |
| D4 | Reaching a result does not make it admitted | chosen (C-A1: `admission_of_reaching` is constant not-admitted) + computed | Lean `reaching_does_not_admit`, `first_change_does_not_admit`, `step_reaches_not_admitted` are all `reaching = .notAdmitted` (definitional); `given.json` `the_first_change_does_not_admit` | none | — | a performed change recorded admitted under C-A1 |
| D5 | Admission of a result asserting only in `r` is admission of a result asserting only in `s` | chosen (by construction: the record names no relation) + computed | Lean `r_admission_is_s` is `reaching = reaching` (definitional); `twoBoth_remove_r`, `twoBoth_remove_s` show both removals legal; `given.json` `r_and_s_same_admission`; the check compares each result's record with its `r/s` swap's | std | — | a record that reads the relation |
| D6 | Admitting is not one of the four kinds (by construction); every reached result can be admitted (chosen, C-A1) | chosen | Lean `admission_not_a_kind` is `reaching = .notAdmitted` (definitional); `every_reached_can_be_admitted` is the C-A2 `StepTagged.record` constructor, exhibiting the admitted copy, not proving reached ⇒ admissible; G6 nothing else is a change | none / std | — | a seed sentence making admission a fifth kind |
| D7 | Admission is not a third multiplicity beside `r` and `s` | chosen (C-A1, by construction) | the state is `NDSt`, with no admission field; Lean `no_third_rel`, `admission_not_in_M` are `rfl` on the projections and do not mention admission | std | identity on `NDSt` | a seed sentence making admission a multiplicity |
| D8 | An admitted result does not constrain the other relation | chosen (by construction: admission is of the result, not a projection) | Lean `no_cross_constraint` is `rfl` with two `Step9.remove` facts on `twoBoth`; `admission_not_of_relation` is `reaching = .notAdmitted`; neither states a constraint | std | — | a record that reads a projection |
| D9 | Under C-A1 fewest changes is the size | derived + computed | Lean `fewest_changes15`; `summary_*.json` `ninth_derivation.same_results` | std | 9:D4 identity | a C-A1 result whose round is not its size |
| D10 | C-A1 results, rounds, sequences and count are the ninth's; count not a product for `n ≥ 2` | derived (identity) + computed | the C-A1 exploration wraps the ninth's, so `same_results`, rounds and sequences agree by construction; the one independent check is `explored_equals_independent_count` (the ninth's orbit count); 9:D10 for the non-product | — | 9:D5, 9:D10 identity / no change | an explored count different from the independent count |
| D11 | Reachability is having a term; jointly free results; exchange keeps the admission record | derived (reach/results) + definitional (the exchange) | Lean `reach15_iff`, `results_pair15`; that the exchange keeps the record is definitional (`admission_swap`, `admission_swap_admitted` are `reaching = reaching` / `admitted = admitted`), the record naming no relation; the change is carried by `Step15.swap` | std | 9:D8, 9:D5, 9:D16 identity | a pair the criterion admits with no sequence |
| D12 | Under C-A2 the one-term state is two results; the admitted tag costs 2 against size 1 | derived (two results; a route) + computed (2 is the fewest) | Lean `tagged_one_nothing`, `tagged_extra` (two results); `tagged_cost_fails` exhibits a route of 2 (an upper bound, not the minimum); `tagged.json` 137 against 101, admitted one-term cost 2 (the fewest) | std | 9:D4 does not survive on tagged results | a route to the admitted copy shorter than 2; a unique admission record per ninth state |

## Computed

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| K1 | Admission of `r` and of `s` agree; admission is not an assertion and not a kind; reaching does not admit | computed | `given.json` | — | — | `r_and_s_same_admission` false |
| K2 | Under C-A1, "is not admitted" and "can be admitted" hold of every result; "is admitted" holds of none | computed | `admission_verdicts`; `admission_statements_holding_of_every_result` | — | 9:D14 for state statements, identity | a C-A1 result that is admitted |
| K3 | C-A2 at 2 terms and 5 rounds has 137 results against the ninth's 101 | computed | `tagged.json` | — | 9:K results computed again and exceeded | equal tagged and ninth counts at that bound |

## Open

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| O1 | Results beyond the declared bounds | open | ninth frontier; 9:D11 two-term closed form | — | 9:O bounds | a complete run of 100 rounds within minutes |
| O2 | A Lean function `Step9 s t → Admission` | open in Lean | paper §9; Python `admission_of_reaching`; Lean `reaching` is of the result, not a `Step9` | — | — | a definition eliminating `Step9` into `Admission` without `Prop`→`Type` |

```

## `atlas/archive/040_genesis_ongoing/paper/fifteenth/paper.md`

- original: `atlas/archive/040_genesis_ongoing/paper/fifteenth/paper.md`
- sha256: `da00db33b7fa8ba0fc5edc0729545fa3a4898c7b0b4da3e209a655e1a2034399`
- words: 2164

```markdown
# What follows once reaching a result does not make it admitted

Fifteenth derivation. Input: `prompt/fifteenth/seed_prompt.md`. Task:
`prompt/fifteenth/prompt.md`. Claim IDs refer to `paper/fifteenth/claim_ledger.md`;
an ID written `9:D4` refers to the ninth derivation's ledger
(`paper/ninth/claim_ledger.md`, paper `paper/ninth/paper.md`). Lean names in
the namespace `Seed.Fifteenth` are in `lean4/Fifteenth/`; names in `Seed.Ninth` are
the ninth's (`lean4/Ninth/`). The axiom report for every theorem cited here
is `evidence/fifteenth/lean_axioms.txt`. Computed files are in `evidence/fifteenth/`,
written by `python code/generate_fifteenth.py`.

Every notion below carries one source status: **given**, **chosen**,
**derived**, **computed**, **refuted**, **open**.

Where a result of an earlier derivation is used it is cited and re-checked
from the fifteenth seed, and the re-check says whether the result *survives
once a reached result is not thereby admitted*. The re-check is one of:
*(no change)* the statement mentions no admission; *(identity)* a fifteenth
state is a ninth state (`NDSt`) and a fifteenth change is a ninth change
(`Step15` as `Step9`); *(computed again)* the fifteenth exploration under
C-A1 is compared with the ninth's at the same bound.

The tenth leftover grading, the eleventh colliding writing, the twelfth
identification record, the thirteenth coarser writing and the fourteenth
leftover-as-writing are not in this seed.

## 0. Findings in brief

1. The fifteenth seed is the ninth (nothing given, two relations, four
   kinds, nothing forbidden) with one passage added: a result of the
   changes is reached; whether it is admitted is not given by the
   reaching; record for every result whether it is admitted; reaching a
   result does not make it admitted.
2. **Admission is independent of the two relations** — by construction of
   the chosen reading C-A1. The record is `admitted`/`not-admitted`, which is
   not an assertion of `r` or of `s` and names no relation (D3). Admission of
   a result asserting only in `r` is the same record as admission of a result
   asserting only in `s` (D5), the record being relation-blind; the
   consistency check compares a result with its own `r/s` exchange.
3. **Every reached result can be admitted** — this is the chosen reading
   C-A1, not a derived fact: reaching leaves not-admitted (D4), and recording
   admission is a separate act, not one of the four kinds (D6). Nothing else
   is a change (G6).
4. **An admitted result does not constrain the other relation** (D5, D8) —
   again by construction: admission is of the result, not of a projection.
   Both `Step9.remove` exist on `twoBoth`.
5. **The ninth's cost, reachability, jointly free results and non-product
   count survive under C-A1** (D9–D11): the states and the changes are the
   ninth's. Under C-A2 they do not as a count of results: the one-term
   state asserting nothing is two tagged results, and the admitted copy costs
   2 against size 1 (D12: a route of 2 in Lean, `tagged_cost_fails`, an upper
   bound; that 2 is the fewest is computed).
6. Admission is not a third relation — by construction (the state is `NDSt`).

## 1. What the seed gives

| ID | Given |
|---|---|
| G1, G2⁗, G3″, G6, G7, G11–G14 | The sentences of the ninth seed, word for word (`diff`) |
| G15 | A result of the changes is reached. Whether it is admitted is not given by the reaching. Record for every result whether it is admitted. Reaching a result does not make it admitted. |

## 2. Notions and their sources

| Notion | Source | Note |
|---|---|---|
| term, assertion `xry` or `xsy`, multiplicity, empty beginning, four kinds | given (ninth) | identity on `NDSt` / `Step9` |
| admission recorded of every result; not given by reaching | given (G15) | a record, not an assertion |
| admission recorded with the result, not in the state | chosen (C-A1) | the result remains a two-relation state |
| admission as a field of the result | chosen unchosen, kept (C-A2) | different results; computed |
| admission as an assertion of `r` or of `s` | refuted | G15: recorded of a result, not written `xry`/`xsy` |
| admission as a fifth kind of change | refuted | G6: nothing else is a change |
| admission as a third multiplicity | refuted as a reading | G15: admission is not an assertion |
| cost, reachability, results, count under C-A1 | derived (D9–D11) | the ninth's, through the identity |
| admission of `r` is admission of `s` as records of a result | derived (D5) | the record names no relation |

## 3. Readings that had to be chosen

**C-A1 (chosen).** Admission is recorded with the result as extra data. A
result is still a two-relation state up to sameness (9:C6). Reaching leaves
the record as not-admitted. Every reached result can be admitted by a
record that is not a change of the four kinds. The record names no
relation.

**C-A2 (unchosen, kept).** A result is a ninth state together with an
admission record; the beginning is not admitted. A change of the four kinds
lands on the unadmitted copy. Recording admission (not a change of the
seed) produces the admitted copy. Both computed.

C3, C5⁗, C6, C8′, C9 of the ninth paper, unchanged in kind. Bounds used here
(C8′): 3 terms with 6 rounds; 3 terms with 5; 2 terms with 8; full logs at 2
terms and 3 rounds; tagged reading at 2 terms with 5 rounds. Completeness of
the C-A1 results is the ninth's independent count at those bounds (D10).

## 4. What admission is

**D3.** Admission is not an assertion of `r` or of `s`, by construction: the
record is `not-admitted`/`admitted`, containing neither `r` nor `s`. The Lean
`admission_not_assertion` is a case split on the two constructors and does not
by itself say the record is not an assertion; `reaching_does_not_admit` is
`reaching = .notAdmitted` (definitional). Computed: `given.json`
`admitted_written_uses_neither_r_nor_s`.

**D4.** Reaching a result does not make it admitted — the chosen reading
C-A1: `admission_of_reaching` is not-admitted for every result. The Lean
`reaching_does_not_admit`, `first_change_does_not_admit`,
`step_reaches_not_admitted` are all `reaching = .notAdmitted`, definitional.
Computed: `given.json` `the_first_change_does_not_admit`; every performed
change within the bound leaves not-admitted (`admissions_*.csv`).

**D5.** Admission of a result asserting only in `r` is the same record as
admission of a result asserting only in `s` — by construction, the record
naming no relation. The Lean `r_admission_is_s` is `reaching = reaching`
(definitional). The witnesses `twoBoth_remove_r`, `twoBoth_remove_s` show
both removals are legal. Computed: `given.json` `r_and_s_same_admission`, and
the consistency check in `code/fifteenth/invariants.py` compares the record
of each result with the record of its `r/s` exchange (`swap`), which a
relation-dependent record would break.

**D6.** Admitting is not one of the four kinds (`admission_not_a_kind`, i.e.
`reaching = .notAdmitted`, definitional). That **every reached result can be
admitted** is the chosen reading C-A1, not a derived fact: the Lean
`every_reached_can_be_admitted` is the `StepTagged.record` constructor of the
unchosen reading C-A2, exhibiting the admitted copy, not proving reachedness
implies admissibility. The four kinds act on terms and on assertions;
admission is neither. Nothing else is a change (G6).

**D7.** Admission is not a third multiplicity beside `r` and `s`, by
construction: the state is `NDSt`, with no admission field. Lean
`no_third_rel`, `admission_not_in_M` are `rfl` on the projections and do not
mention admission.

**D8.** An admitted result does not constrain the other relation — by
construction (admission is of the result, not of a projection). Lean
`no_cross_constraint` is `rfl` with two `Step9.remove` facts on `twoBoth`,
and `admission_not_of_relation` is `reaching = .notAdmitted`; neither
mentions a constraint.

The admission statements about a result (is not admitted; is admitted; is
an assertion record; can be admitted) under C-A1: "is not admitted" and
"can be admitted" hold of every reached result; "is admitted" and "is an
assertion record" hold of none (`admission_verdicts`). All four are settled
by the chosen reading, not emergent.

## 5. What of the ninth survives

**D9.** Under C-A1 the fewest changes to a result is its size. Lean
`fewest_changes15` (the ninth's `fewest_changes9`). Admission is not counted
among terms or assertions.

**D10.** The C-A1 results, rounds and shortest-sequence counts are the
ninth's at the same bound. This is an identity, not a second computation:
the C-A1 exploration is the ninth's (`fifteenth.explore.explore` wraps
`ninth.explore.explore`), so the result, round and sequence comparisons in
`compare_with_ninth` agree by construction and show only determinism. The one
independent check is the count: every run's explored results equal the
ninth's orbit count (`explored_equals_independent_count`). The count is not a
product for `n ≥ 2` (9:D10, no change: admission is not in the count).

**D11.** Reachability is having a term, or the start is empty. Lean
`reach15_iff`. Jointly free results: `results_pair15`. That the exchange keeps
the admission record is definitional (`admission_swap`,
`admission_swap_admitted` are `reaching = reaching` / `admitted = admitted`),
since the record names no relation; the change itself is carried by
`Step15.swap`.

## 6. The unchosen tag

**D12.** Under C-A2 a ninth state may be several results. The one-term state
asserting nothing is reached not-admitted in one change
(`tagged_one_nothing`) and admitted in two; those are different results
(`tagged_extra`). The Lean `tagged_cost_fails` exhibits a route of 2 to the
admitted copy, an upper bound; that 2 is the fewest is computed. The tagged
exploration at 2 terms and 5 rounds has 137 results against the ninth's 101
(`tagged.json`). The ninth's "fewest changes is the size" fails for the
admitted tag (2 against 1, computed).

## 7. The task's questions

- **Is admission independent of the two relations?** Yes, by construction of
  C-A1 (D3, D5, D7): the record is not an assertion of `r` or of `s`, names
  no relation, and is not a third multiplicity.
- **Can every reached result be admitted?** Yes — this is the chosen reading
  C-A1 (D4, D6), not a derived fact: reaching leaves not-admitted, and
  recording admission is a separate act available for every ninth state, not
  a change of the four kinds.
- **Does an admitted result in one relation constrain the other?** No
  (D5, D8): admission is of the result, not of a projection.
- **Which of the ninth's cost, reachability, results and count survive?**
  All of them under C-A1 (D9–D11). Under C-A2 the result-set is strictly
  larger and the cost of a tagged state can exceed its size (D12).

## 8. What does not follow

Each item has two legal witnesses, or a proof of independence.

- Reaching a result admits it — refuted by the chosen reading C-A1 (D4):
  reaching leaves not-admitted, so there is no witness where it holds. This
  is a chosen reading, not a statement with two witnesses.
- Admission of a result asserting only in `r` differs from admission of a
  result asserting only in `s` — refuted by D5 (the record names no
  relation), so the two agree by construction and there is no witness where
  they differ. (The two records not-admitted and admitted on one ninth state
  under C-A2 witness a *different* statement — that a state has two admission
  copies — not this one.)
- Every admission record is an assertion — refuted (D3): the record is
  `admitted`/`not-admitted`, never an assertion, so there is no witness
  where it holds.
- The ninth's count of results is the tagged count — fails: C-A2 at 2 terms
  and 5 rounds; holds: C-A1, identity on states.

## 9. Open

- O1. Results beyond the declared bounds: the frontier of the ninth
  exploration is the C-A1 frontier; the ninth's two-term closed form (9:D11)
  gives every round with at most two terms.
- O2. A Lean function `Step9 s t → Admission` would eliminate `Prop` into
  `Type` and is not defined; admission is a record of the result
  (`reaching`, `admitted`), not a recursor on `Step9`. Recorded here rather
  than closed as a recursor on `Step9`.

## 10. Nearest known results, and how the findings differ

References are from memory; no network was used, so they are unchecked.

- **Traces and logs of graph edits.** Recording, of each two-coloured
  multigraph reached by edits, whether that state is admitted, is a mark on
  the state, not a third colour. D3–D8 classify that mark: it is not an arc
  of either colour, it is not a fifth kind of edit, and it is independent
  of which colour is present. That is not a graph homomorphism and not the
  first seed's refusal of an obstructed change.
- **Edit distance from the empty two-coloured multigraph.** D9–D11 are the
  ninth's: the results up to writing are the ninth's, the distance from
  empty is vertices plus arcs of either colour, an admission record not
  counted. D12 is that taking the admission record as part of the result
  makes the count fail and the distance exceed the size.
- **Pólya enumeration of two-coloured multigraphs.** D10 is the ninth's
  count, admission not in the cycle index.

What appears to be specific to this seed: that reaching a result does not
make it admitted; that every reached result can be admitted by a record
that is not a change; that admission of one relation is admission of the
other as records of the same result; and that the ninth's collapses and
independence survive exactly so long as admission is kept off the identity
of the result.

```
