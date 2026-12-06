# Grok swarm cosmos

AuthorityEffect: None. This note is a side draft in the shape of the gemini prose notebook: one question, the terms that survived, the readings that were thrown out, and how to run the check. It does not supersede a DAG claim, a register row, or a frozen archive. Nothing in this packet has landed in the derivation DAG, in `lean4/`, or in Rust.

The source corpus stays where it is:

`C:\Users\a343o\source\repos\omega_codex_1\experiments\0_u0_u1_genesis_results\0_jeremys_insanity\grok`

The gemini folder supplied the shape only (`jeremys_insanity.md`, `jeremys_insanity.lean`, `CHANGELOG.md`). Its theorems were not copied. No TeX and no PDF were written. The revision record that would have been a second changelog is this note.

## Question

Which statements in the grok packets are the same fact in prose and in Lean, and which readings are already killed, so that a short cosmos can state the first and exhibit the second without repairing them?

## How to run

From the worktree root:

```
py -3 -m pytest experiments/grok_cosmos/test_grok_cosmos.py
py -3 experiments/grok_cosmos/grok_cosmos.py
lean experiments/grok_cosmos/grok_cosmos.lean
```

The Python module uses the standard library. Pytest is the runner, not an import of the module. The Lean file is core Lean 4.33: no Mathlib, no `sorry`, no custom axiom. `primary()` is the entry. Two calls return the same dict.

## Seat graph

Two teams and eleven seats. Five seats on each team, plus one shared Woland. The order is:

researcher/proposer → developer (Python and Lean) → tester → opposer/falsifier → reviewer (send the proposal back for revisions or throw it out) → Woland as aggregator and final judge of what is fresh and what is not.

One developer on each team wrote both Python and Lean. Woland is the only seat that uses the word fresh. There is no Jesus seat.

### Team A (packets G01–G20)

1. Researcher/proposer. Recommended G01, G02, G03, and the G14 covering inequality. Quoted P-A-ceiling and P-A-g06-repair so they could be refused.
2. Developer (Python and Lean). Drafted those four statements and a G06 mismatch exhibit. Did not state a ceiling theorem.
3. Tester. Lean exit 0. Two Python runs matched.
4. Opposer/falsifier. The ceiling attack and the G06-repair attack failed against the draft.
5. Reviewer. SEND BACK: drop `set_option linter.unusedVariables false` and write `def leftCompare (x _y : Bool) : Bool := x`. THROW OUT P-A-ceiling. THROW OUT P-A-g06-repair. G01, G02, G03, and the covering example were not sent back.

### Team B (packets G21–G40 and the theory note)

1. Researcher/proposer. Recommended G21 and G22 only. Quoted P-B-identify and P-B-tsirelson so they could be refused. G23 stayed a different numeral.
2. Developer (Python and Lean). Drafted `chsh(1,1,1,-1) = 4` and `14 * 14 < 8 * (5 * 5)`. The pair of sides is not the pair `(14, 2 * 5)`.
3. Tester. Lean exit 0. Two Python runs matched. No square root and no `140` or `145` in the draft.
4. Opposer/falsifier. The identification attack and the Tsirelson attack did not land in the draft.
5. Reviewer. THROW OUT P-B-identify. THROW OUT P-B-tsirelson. G21 and G22 were not sent back.

### Woland

Shared eleventh seat. Accepted the Team A send-back as already applied. Labeled the six statements below fresh. Labeled every kill passage below not fresh. Did not repair G06. Did not add a theorem to the theory-note join.

## Fresh

1. G01. `Difference X R = X → X → R` and `ZeroRelation R = R → Prop`.
   `grok\team_1_primitive\proposals\G01\Witness.lean` lines 9–15.
2. G02. `Sameness D Z x y = Z (D x y)`.
   `grok\team_1_primitive\proposals\G02\Witness.lean` lines 13–18.
3. G03. Diagonal zero plus a failed zero test yields `x ≠ y`. The Bool witness is `false ≠ true`. No converse.
   `grok\team_1_primitive\proposals\G03\Witness.lean` lines 21–32 (`sameBit` and `bitZero` are lines 13–19 of that file).
4. G14 covering inequality. If `cellWidth ≤ 2 * eps`, `L ≤ (N : Int) * cellWidth`, and `0 ≤ (N : Int)`, then `L ≤ (N : Int) * (2 * eps)`. Example `N = 4`, `cellWidth = 3`, `eps = 2`, `L = 12`.
   `grok\team_2_wdp\proposals\G14\Witness.lean` lines 13–31.
5. G21. `chsh(a,b,c,d) = a + b + c - d` and `chsh(1,1,1,-1) = 4`, integer arithmetic, not a quantum bound.
   `grok\team_3_bell\proposals\G21\Witness.lean` lines 6–11. The bound refusal is `grok\WOLAND.md` line 53.
6. G22. `(14 : Int) * 14 < 8 * (5 * 5)`. The sides are 196 and 200. Not a tuple and not `14 > 2 * 5`.
   `grok\team_3_bell\proposals\G22\math.md` lines 7–9. The Lean statement is `grok\team_3_bell\proposals\G22\Witness.lean` lines 5–7.

## Not fresh

A passage that kills a reading is not labeled fresh.

- P-A-ceiling, thrown out by the Team A reviewer. At `eps = 1`, `cellWidth = 2`, `L = 0`, `N = 100`, `c0 = 0`, `c1 = 1`, the covering hypotheses hold and `100` is not at most `3 = 2 + ceil((1 - 0) / 1)`.
  `grok\team_2_wdp\proposals\G14\math.md` lines 21–29. `grok\CHARTER.md` line 44.
- P-A-g06-repair, thrown out by the Team A reviewer. The left-input sheet counts `false` against `true` as zero (`grok\team_1_primitive\proposals\G06\prose.md` lines 7–9). The inequality sheet does not (`grok\team_1_primitive\proposals\G06\Witness.lean` lines 6–23; `example.py` lines 1–15). Neither sheet is adopted.
  `grok\team_1_primitive\proposals\G06\arbiter.md` line 1. `grok\toe_sections\06_g06_kill.md` lines 1–11. `grok\CHARTER.md` line 18.
- The G06 kill itself. `g06SheetsDisagree` ships as the mismatch exhibit. It is not a repaired comparison and not a fresh law.
  `grok\team_1_primitive\proposals\G06\arbiter.md` line 1.
- P-B-identify, thrown out by the Team B reviewer. `14 * 14 < 8 * 25` is not `14 > 10`, not the Q2 row, not the monograph §19.11 tuple, not the constant-loss score, and not the Wigner tuple.
  `grok\CHARTER.md` line 43. `grok\WOLAND.md` lines 55–67.
- P-B-tsirelson, thrown out by the Team B reviewer. No statement of `2 * sqrt 2`. The source Lean proves only `(14 : Int) * 10 < 29 * 5`, and that comparison is not attainment and not the G22 gap.
  `grok\team_3_bell\proposals\G29\Witness.lean` lines 1–11. `grok\WOLAND.md` line 69. `grok\CHARTER.md` line 46.
- Black-wall reading. G10 is finite separation only. This packet does not declare a wall.
  `grok\CHARTER.md` line 40. `grok\team_1_primitive\proposals\G10\arbiter.md` line 1.
- No fresh theorem from the theory-note join. `grok\TOE.md` line 3 says the join adds no theorem and G06 remains KILL. `grok\TOE.md` line 11 says this file is not `TOE.md`. That sentence is not repaired here. `grok\WOLAND.md` lines 7–9 accept the source note as a bounded side draft with AuthorityEffect None.

## Primary values

`grok_cosmos.primary()` returns:

| Key | Value | Status |
| --- | --- | --- |
| `g14_example` | `True` | fresh covering example `(4, 3, 2, 12)` |
| `g03_false_ne_true` | `True` | fresh Bool witness |
| `g21_chsh` | `4` | fresh integer value of `chsh(1, 1, 1, -1)` |
| `g22_left` | `196` | fresh left side |
| `g22_right` | `200` | fresh right side |
| `g22_holds` | `True` | fresh comparison `196 < 200` |
| `refused_ceiling_n100` | `False` | thrown out; `100 <= 3` fails |
| `g06_left_false_true_is_zero` | `True` | left sheet of a killed packet |
| `g06_ineq_false_true_is_zero` | `False` | inequality sheet of the same kill |
| `g06_sheets_agree` | `False` | the kill: the sheets disagree |
| `g23_same_as_g22` | `False` | thrown-out identification; the pairs differ |

## Revision record

Team A sent the unused-argument line back. The condensed Lean file uses `def leftCompare (x _y : Bool) : Bool := x` and does not set `linter.unusedVariables`. No theorem statement changed. The ceiling, the G06 repair, the 14/5 identification, and Tsirelson attainment were thrown out and are not restated as theorems. The Python checks for the ceiling and for sheet agreement are passing assertions that those readings fail.
