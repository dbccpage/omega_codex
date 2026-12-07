# Compressed cosmos

AuthorityEffect: None. This note is a side draft. It does not supersede a DAG claim, a register row, or a frozen archive. Nothing here has landed in the derivation DAG, in `lean4/`, or in Rust.

The file shape follows the gemini notebook: one prose note, one core Lean file, and Python that checks the Lean. Gemini’s theorems were not copied. There is no TeX and no PDF. `S(n)` and `MSS-N` are not defined in this note.

The catalog of every absorbed file is `source_inventory.json` in this directory. Each row has the file name, the location, a summary taken from that file, and what the file contributes to the comparison pair called U0 in this draft. The JSON also records that `S(n)` and `MSS-N` have no definition in these sources.

## Question

Which statements in the grok packets are the same fact in prose and in Lean, and which readings are already killed, so that a short cosmos can state the first and exhibit the second?

The prior condensation `experiments/grok_cosmos` on `origin/main` answered that question with six fresh statements. This directory absorbs that condensation and the grok packets. The six stay fresh. The kills stay kills.

## Terms

A result has force only on terms: what must hold between the parties for it to count. Terms obtain only between the parties. There is no outside viewer, and the list of terms may stay open.

Kernel axioms are not Terms. `propext`, `Classical.choice`, and `Quot.sound` are not supplied by a sentence in this note.

Four records stay separate:

- Formal distinction. `cosmos.lean` states the six fresh facts and two mismatch exhibits. Core Lean 4, `autoImplicit` false, no Mathlib, no `sorry`, no custom axiom.
- Structural obstruction. A `KEEP_AS_KILL` packet, and the single `KILL` packet G06, block a stronger reading. The obstruction is the result. It is not rewritten as a positive theorem.
- Operational specification. `cosmos.py` computes the same integers and the same failures. `primary()` is the entry. Two calls return the same dict.
- Performed witnessing. This note records no experiment, no laboratory run, and no institutional act. Woland’s and Jesus’s acceptances of the source note add no theorem and grant no standing.

## U0 in this draft

U0 in this note is a label for the comparison pair, and only that pair. The seam notes and the theory note do not define a term U0. The string appears there inside paths.

- `Difference X R` is `X → X → R`.
- `ZeroRelation R` is `R → Prop`.
- Sameness of an ordered pair is `Z (D x y)`.

That pair does not include a diagonal law, a symmetry law, or a wall. The one-point carrier with a constantly false zero test is a kept countermodel: the only point fails sameness with itself (G05). Diagonal zero plus a failed zero test yields inequality of the inputs, and the Boolean witness is `false ≠ true`. There is no converse (G03).

## S(n) and MSS-N

`S(n)` is not defined. `team_4_seam/proposals/G39/prose.md` says the packet does not build a cosmological ladder `S(n)` out of five integers, and that the neighboring gemini and glm openings are not values of those counters. `toe_sections/12_five_scores.md` uses `S(Q2)` as a name for the shared numeral `14/5`. That name is not a definition of `S(n)`.

G39 stores two different 5-tuples. The prose table stores item cost 2, glyph tally 4, carrier cardinality 6, demand 1, and homological degree 0, that is `(2, 4, 6, 1, 0)`. `Witness.lean` and `example.py` store `(2, 3, 4, 5, 6)` and prove that this tuple is not constant. The arbiter file is the token `KEEP_AS_KILL` and does not choose between the tuples. `primary()["g39_records_agree"]` is `False`. Neither tuple is adopted as one sequence, as a formula for `g(m)`, or as `S(n)`.

`MSS-N` and `MSS(n)` are not defined here. G39 names the path `dag/derivations/05_mssn_sn/` and does not claim that a dossier there proves a fresh-glyph increment. The gemini notebook's `MSS(n)` language was not copied.

## Fresh

These six are the same fact in the packet Lean and in `cosmos.lean`.

1. G01. `Difference X R = X → X → R` and `ZeroRelation R = R → Prop`.
2. G02. `Sameness D Z x y = Z (D x y)`.
3. G03. If `Z (D x x)` and not `Z (D x y)`, then `x ≠ y`. The Bool witness is `false ≠ true`.
4. G14. If `cellWidth ≤ 2 * eps`, `L ≤ (N : Int) * cellWidth`, and `0 ≤ (N : Int)`, then `L ≤ (N : Int) * (2 * eps)`. The example is `N = 4`, `cellWidth = 3`, `eps = 2`, `L = 12`.
5. G21. `chsh(a, b, c, d) = a + b + c - d` and `chsh(1, 1, 1, -1) = 4`. Integer arithmetic.
6. G22. `(14 : Int) * 14 < 8 * (5 * 5)`. The sides are 196 and 200.

## Exhibits that stay thrown out

`primary()` carries these failures. A passing check means the forbidden reading fails.

| Key | Value | What the value exhibits |
| --- | --- | --- |
| `g14_example` | `True` | Fresh covering example `(4, 3, 2, 12)` |
| `g03_false_ne_true` | `True` | Fresh Bool witness |
| `g21_chsh` | `4` | Fresh integer value of `chsh(1, 1, 1, -1)` |
| `g22_left` | `196` | Fresh left side |
| `g22_right` | `200` | Fresh right side |
| `g22_holds` | `True` | Fresh comparison `196 < 200` |
| `refused_ceiling_n100` | `False` | At `eps = 1`, `c0 = 0`, `c1 = 1`, `100 ≤ 2 + ceil((1 - 0) / 1)` fails. The proved shape is the product bound above. |
| `g06_left_false_true_is_zero` | `True` | Left-input sheet: `D x y = x`, zero when the result is `false`, so `false` against `true` counts as zero |
| `g06_ineq_false_true_is_zero` | `False` | Inequality sheet: `x != y`, so `false` against `true` does not count as zero |
| `g06_sheets_agree` | `False` | G06 is `KILL` because the sheets differ. Neither sheet is adopted. |
| `g23_same_as_g22` | `False` | `(196, 200)` and `(14, 10)` are different pairs |
| `g39_records_agree` | `False` | The G39 prose 5-tuple and the G39 code 5-tuple differ |

G06 is not repaired. The Lean exhibit is `g06SheetsDisagree`. The pair exhibit is `g22PairNeG23Pair`.

## Readings that stay killed

The charter and the arbiters already killed these readings. This compression keeps the kill.

- A black-wall theorem. G10 is finite separation: two reports equal `false`, decisions `false` and `true`, and no `Bool → Bool` reproduces both rows.
- One sequence made from item cost 2, `g(m)`, `carrierCard`, demand, and homological degree. See G39 above.
- One census made by identifying the live-folder 151 with the archive census 151. G18 keeps the two records apart. Both sums can be 151 while the records differ.
- One object made by identifying the Q2 correlators, the constant-loss score, monograph §19.11, the inequalities `14 * 14 < 8 * 25` and `14 > 10`, and the Wigner tuple. G21 through G28 keep those as separate arithmetic statements. G22 is `196 < 200`. G23 is `14 > 10`. They are not the same comparison.
- The cover ceiling `2 + ceil((c1 - c0) / ε)`. The G14 product bound is the proved shape. The ceiling check at `N = 100` fails.
- `receipt_verification_independent_of_jurisdiction` read as hash invariance. G15 is two constant-true verifiers with different jurisdiction and appeal bits.
- Discharge of GEN-WDP-O01..O05, OWE-4264, DER-9304, OWE-05, the fifteen partial seeds, Tsirelson attainment, Born uniqueness, an all-temperature Meron limit, institutional standing, or a CODA, Prime, DDC, or PFP execution mandate. G29’s Lean fact is `(14 : Int) * 10 < 29 * 5`, which is `140 < 145`, and that comparison is not attainment of `2√2` and not the G22 gap. G30 stores `9 + 16 = 25` beside a scalar `1` and does not select the Born rule. G36 stores `verified = true` and `terminal = open` and does not discharge OWE-4264. G38’s executor slot is empty.
- Reactivating WDP-P001-017, PGM-023, the Čech half of PGM-024, or the pentagon and bisimulation clauses of PGM-027.
- A theorem added by joining `TOE.md`. The join adds no theorem. G06 remains `KILL`. This file is not `TOE.md`.
- A zeta-zero theorem, an analytic `F(s)`, or a containerless-universe theorem copied from gemini. G16’s `F(s)` is one component of a class-count record at horizon two (`29771`). It is not in the fresh six.

## Verdicts

Closed by the packet arbiters and by `TOE_BRIEF.md`. A `KEEP_AS_KILL` row is an obstruction. The mathematical opening of each packet is the `math_opening` field of `source_inventory.json`. The minimum Lean file carries G01, G02, G03, G14, G21, and G22 only. The other kept statements stay in the catalog.

| Id | Verdict | What the packet states |
| --- | --- | --- |
| G01 | KEEP | Difference and zero-relation, as abbreviations |
| G02 | KEEP | Sameness is `Z(D(x, y))` |
| G03 | KEEP | Diagonal zero and a failed zero test yield inequality; no converse |
| G04 | KEEP | On `Bool`, pair equality, with `false` a nothingness witness against an offer of only `false` |
| G05 | KEEP | The one-point carrier fails self-sameness under a false zero test |
| G06 | KILL | Prose uses `D x y = x`; Lean uses `x != y` |
| G07 | KEEP | A transcript of `Prod.fst` collides on `(false, false)` and `(false, true)` |
| G08 | KEEP | Parties who read only the first coordinate miss the second |
| G09 | KEEP | A right-factor switch leaves the `fst` inequality false and sends `snd` to true |
| G10 | KEEP_AS_KILL | Equal reports, unequal decisions; finite separation |
| G11 | KEEP | `DECIDE_0`, `DECIDE_1`, and abstain on `Int` |
| G12 | KEEP | Separated cells decide the noisy endpoints |
| G13 | KEEP | Overlap abstains; separation empties that interval |
| G14 | KEEP | Covering product `L ≤ N * (2 * eps)` |
| G15 | KEEP | Two constant-true verifiers, different jurisdiction and appeal bits |
| G16 | KEEP | Class count `29771` at horizon two |
| G17 | KEEP | `706440 = 4 * 21 * 841 * 10` at the one point `(4, 1, 1/10)` |
| G18 | KEEP_AS_KILL | Archive 151 and live-folder 151 are different records |
| G19 | KEEP | Five declaration names, and no sixth name `WD2-T1` |
| G20 | KEEP_AS_KILL | A two-point cut has no cost field; annotations 0 and 2 differ |
| G21 | KEEP | `chsh(1, 1, 1, -1) = 4` |
| G22 | KEEP | `196 < 200` |
| G23 | KEEP | `14 > 10` |
| G24 | KEEP | Q2 signed sum `14/5`, as that row’s sum |
| G25 | KEEP | Wigner signed sum `14/5`, and the row differs from Q2 |
| G26 | KEEP | Section 19.11 signed sum `14/5`, and the row differs from Q2 |
| G27 | KEEP | Constant loss `(3/20, 3/20, 3/20, 3/20)` differs from the Q2 tuple |
| G28 | KEEP | The three tuples are pairwise unequal, and the two integer comparisons stay two statements |
| G29 | KEEP_AS_KILL | `140 < 145` is not Tsirelson attainment |
| G30 | KEEP_AS_KILL | `9 + 16 = 25` does not select the Born rule |
| G31 | KEEP | Two carriers, one shared report, opposite decisions, no report-to-decision map |
| G32 | KEEP | Evaluation true on both rows does not determine authorization |
| G33 | KEEP | A coboundary on `Fin 3` has triangle sum 0; the constant loop `1` is not a coboundary |
| G34 | KEEP | Open face count 0 and filled face count 1 on vertices `{0, 1, 2}`; a count |
| G35 | KEEP | Five true fields do not determine the standing bit |
| G36 | KEEP | `verified = true` and `terminal = open` leaves OWE-4264 undischarged |
| G37 | KEEP_AS_KILL | The OWE-4264 tag and the no-total-decider tag are different records |
| G38 | KEEP_AS_KILL | The executor slot is empty |
| G39 | KEEP_AS_KILL | The code tuple `(2, 3, 4, 5, 6)` is not constant; it is not the prose tuple; it is not `S(n)` |
| G40 | KEEP_AS_KILL | Finite report refusal on two rows; no handover |

`pd_sources/` is a migrated primitive-difference development (`PrimitiveDifference`, quotients, a finite cochain complex). It is catalogued. It is not imported, and none of its theorems is restated here. `REVIEW.md` on `origin/main` records an earlier check of the forty witnesses: ninety-nine named packet theorems elaborate with dependencies inside `{propext, Quot.sound}`, while `G24.g24`, `G25.g25`, and `G25.g25_tuples_differ` also report `Classical.choice` through `Rat`. Those three are not restated in `cosmos.lean`. The two Mathlib-dependent source modules are not restated either. The theory note `TOE.md`, `WOLAND.md`, and `JESUS.md` are catalogued. `WOLAND.md` and `JESUS.md` accept the note. The copied body of `TOE.md`, including `toe_sections/18_still_open.md`, still says they have not sat. Either reading adds no theorem.

## How to run

From the worktree root:

```
py -3 experiments/0_u0_u1_genesis_results/0_jeremys_insanity/cosmos/cosmos.py
py -3 experiments/0_u0_u1_genesis_results/0_jeremys_insanity/cosmos/test_cosmos.py
lean experiments/0_u0_u1_genesis_results/0_jeremys_insanity/cosmos/cosmos.lean
```

The Python module uses the standard library. The test file calls the module. The Lean file is a single core file.

## Where the sources went

This branch removes both source trees:

- `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/grok/`
- `experiments/grok_cosmos/`

`source_inventory.json` is the record of what those files said. `gemini/`, `glm/`, `atlas/archive`, pin `e38945d`, and `documentation/grok_passes` stay where they are.
