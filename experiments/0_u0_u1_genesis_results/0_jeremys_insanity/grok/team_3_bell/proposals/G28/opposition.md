# Opposition to G28

AuthorityEffect: None. This note tries to break the "equal sums do not identify" packet. A shared sum of `14/5` is not Tsirelson attainment and not Born uniqueness.

Reader 2's `prose.md` and `math.md` were not on disk. The attack is against the brief and against `Witness.lean` and `example.py` in this directory.

## What was filed

`Witness.lean` stores three numerator tuples over a shared denominator `5`:

- Q2 `(3, 3, 4, -4)`
- §19.11 `(4, 4, 4, -2)`
- Wigner `(3, 4, 4, -3)`

`numSum` is the first plus the second plus the third minus the fourth. Three theorems give the three pairwise tuple inequalities. One theorem says all three numerator sums equal `14`. The header comment says `14 * 14 < 8 * 25` and `14 > 2 * 5` are different statements and are not these tuple comparisons. Those two comparisons are not themselves theorems in the file.

`example.py` repeats the three rational rows, asserts that all three signed sums equal `14/5`, and asserts the three pairwise inequalities. It does not assert the two integer comparisons.

## Attacks

1. **The sums really do agree, so sum-equality cannot be the distinction.** `3 + 3 + 4 - (-4) = 14`, `4 + 4 + 4 - (-2) = 14`, and `3 + 4 + 4 - (-3) = 14`. The filed `g28_sums_agree` is the obstruction to "different tuples cannot share a CHSH sum," not a proof that the tuples coincide. The pairwise `≠` theorems are what keep the rows apart. This attack does not break them.

2. **Not every coordinate differs.** The filed `≠` is tuple inequality, which is the right statement, but it is easy to over-read.
   - Q2 and Wigner both start with `3`. They differ at the second place, `3` against `4`.
   - Q2 and §19.11 both have third numerator `4`. They differ at the first place, `3` against `4`.
   - §19.11 and Wigner both have second and third numerators `4, 4`. They differ at the first place, `4` against `3`, and at the fourth, `-2` against `-3`.
   A gloss "pairwise, every coordinate differs" is false. The theorems do not say it. A prose sentence that says it would be the break.

3. **The two inequalities are only a comment.** The brief asks Lean to leave `14*14 < 8*(5*5)` and `14 > 2*5` as different statements. The file leaves them by naming them in the header and not proving them. A comment is not a second theorem and not a proof that the two comparisons are independent. The independence is outside this file: numerator `0` satisfies `0 < 8*(5*5)` and fails `0 > 2*5`; numerator `15` satisfies `15 > 10` and fails `225 < 200`. Those countermodels are not in `Witness.lean`. The gap is real relative to the brief's sentence "leaves the two inequalities as different statements" if that sentence is read as two formal declarations. It is not a false identification: the tuple theorems do not mention `196` or `10`. Do not repair the gap by folding either inequality into `numSum`.

4. **The fifth object is missing from the formalization.** The five objects in the pass inventory are the Q2 row, the constant-loss isotropic score, the §19.11 row, the two integer comparisons taken as one object, and the Wigner row. The Lean file separates three rows. It does not mention `fromLoss (fun _ _ => 3/20)` or `score isotropic = 14/5` at `RationalChshGluing.lean` lines 178 and 293. Three pairwise inequalities do not by themselves name five objects. The attack lands on a prose sentence that says the file identified all five, if that sentence appears. It does not land on the three inequalities that were actually proved. The isotropic induced correlators `(7/10, 7/10, 7/10, -7/10)`, read from `fromLoss` as in the G27 opposition, are a sixth row with the same sum, so "three rows exhaust the combinations that equal `14/5`" would also be false.

5. **Tsirelson attainment.** `numSum = 14` cleared by denominator `5` is the rational `14/5`. It is not `2√2`. The header does not claim the squared comparison `196 < 200` is attainment, and that comparison is not a theorem here. Monograph lines 7885–7886 refuse the quantum-set reading. The audit row at monograph lines 7833–7834 lists the Tsirelson bound as not derived from the primitive calculus, with `S^2 ≤ 8` only under separately supplied hypotheses, and with selection of those hypotheses still open. A packet that answers G28 by "therefore one of the rows attains `2√2`" has changed the question. Equal sums of three different rows make that reading worse: there is not even one row picked out by the numeral.

6. **Born uniqueness.** Three different rows with one sum are a countermodel to uniqueness of the table, let alone uniqueness of a readout rule. `born_rule_nonselection_gen_wdp_65` at `C:\Users\a343o\source\repos\omega_codex_1\fm\lean\WitnessedDifference\WdpBatch3.lean` lines 595–604 separates a one-parameter family on a dimension-two frame (`3 ≠ 4` in the cleared integers) and is constant on a dimension-one frame. That is nonselection on the stated frames. It is not a theorem that the quadratic trace rule is the only readout, and G28 does not cite it. Using G28's common sum `14` as if it were that uniqueness theorem inverts both files.

## What still stands

The three numerator tuples are pairwise unequal, and each signed numerator sum is `14`. Equal sums do not identify those three rows. The Python rational sums match.

## Readings that fall

- "One CHSH sum, one model." Three explicit counter-rows share the sum.
- "Componentwise separation." Several coordinates agree across the pairs above.
- "`14/5` attains Tsirelson or is the Born rule." The numeral does not even pick a unique row inside this packet.
- "The two integer comparisons are these tuple theorems." They do not occur as theorems in the filed Lean.
