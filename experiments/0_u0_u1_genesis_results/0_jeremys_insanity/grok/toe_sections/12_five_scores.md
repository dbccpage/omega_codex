# 12. Five scores

AuthorityEffect: None. This section restates the KEEP packets G24, G25, G26, G27, and G28. It does not discharge a DAG row, a register row, or a frozen archive sentence. It is not `TOE.md`. Woland and Jesus have not sat. Kernel axioms are not Terms. `decide` and `omega` are not Terms.

The arbiter's close is `team_3_bell/TEAM_VERDICT.md`, lines 13–17 and 22. G24 is the Q2 sum `3/5 + 3/5 + 4/5 - (-4/5) = 14/5`, row kept distinct. G25 is the Wigner sum `14/5`, and the Wigner tuple differs from the Q2 tuple. G26 is the section 19.11 numerator sum `14` and the tuple inequality with Q2. G27 is the constant loss `(3/20)` four times, different from the Q2 pairs. G28 is three numerator tuples, pairwise unequal, each signed sum `14`, with the two integer comparisons named and unmerged. No proof was added by the arbiter. `lake` and `cargo` were not run. Each `example.py` was run with the system Python and exited 0. No filed packet identifies two different `14/5` objects, claims Tsirelson attainment, claims Born uniqueness, or uses `sorry` or `Classical.choice`.

Four objects stay different: the Q2 correlator tuple, the section 19.11 correlator tuple, the Wigner correlator tuple, and the constant loss. A shared numeral `14/5` does not identify them. An arithmetic sum is not a Pauli product. This section forms none.

## G24. Q2 sum

Source: `team_3_bell/proposals/G24/`, `prose.md` lines 5–30, `math.md` lines 5–34, `Witness.lean` lines 7–14, `example.py` lines 1–6, `opposition.md` lines 7–35, `arbiter.md` line 1.

The parties share four rationals in setting order `(E00, E01, E10, E11)`, taken as data, and the combination `E00 + E01 + E10 - E11`. The four rationals are `3/5`, `3/5`, `4/5`, and `-4/5`. The check adds them. It does not build them.

The parties can check `3/5 + 3/5 + 4/5 - (-4/5) = 14/5`. Clearing the positive denominator, `3 + 3 + 4 - (-4) = 14`. The filed script is `theorem g24` on `Rat`, by `decide +kernel`, and `theorem g24_cleared : (3 + 3 + 4 + 4 : Int) = 14`, by `omega`. The Python assertions are that rational sum and the cleared numerator, and the arbiter records exit 0.

The ordered row is `(3/5, 3/5, 4/5, -4/5)`. The stronger reading "any four rationals that combine to `14/5` are the Q2 row" fails on the section 19.11 row and on the Wigner row. Both of those combinations are `14/5` in the packet's countermodel, and the rows differ: section 19.11 at the first component `4/5 ≠ 3/5`, Wigner at the second component `4/5 ≠ 3/5`. This section does not treat those two countermodel lines as a second proof. G25 and G26 file their own sums.

The sum is not an operator product. No matrix, vector, or trace is a hypothesis. A direction string stored beside the four numbers is a label. Opposition says the sum can be checked with no product, and that treating the arithmetic line as a trace would change the claim (`opposition.md`, line 17). This section does not multiply Pauli matrices.

`14/5` is not `4`. The sum is not `14 * 14 < 8 * (5 * 5)` and not `14 > 2 * 5`. Those two comparisons are section 11. They are not this row. The packet points at a stored slack as a gap, not as attainment of `2√2`, and it does not select the Born rule. The sixteen stored cells are a different object from the four correlators. This sheet does not claim those cells.

## G25. Wigner sum, not the Q2 tuple

Source: `team_3_bell/proposals/G25/`, `prose.md` lines 5–32, `math.md` lines 5–34, `Witness.lean` lines 7–23, `example.py` lines 1–10, `arbiter.md` line 1.

The parties share two ordered 4-tuples and the same combination. Q2 data: `(3/5, 3/5, 4/5, -4/5)`. Wigner data: `(3/5, 4/5, 4/5, -3/5)`. The check adds the second row and compares the rows. It does not build either row from operators.

The parties can check `3/5 + 4/5 + 4/5 - (-3/5) = 14/5`. Clearing the positive denominator, `3 + 4 + 4 - (-3) = 14`. The filed script is `theorem g25` on `Rat`, by `decide +kernel`, and `theorem g25_cleared : (3 + 4 + 4 + 3 : Int) = 14`, by `omega`. Python asserts that sum, the same sum read off the stored tuple, the cleared numerator, and `q2 != wigner`. The arbiter records exit 0.

The tuples differ because the second components differ: `3/5 ≠ 4/5`. They agree at the first component, both `3/5`. Agreement of one coordinate is not equality of the tuples. Difference of the tuples is not difference of every coordinate. The filed script `theorem g25_tuples_differ` is inequality of the two `Rat` 4-tuples, by `decide +kernel`.

Both combinations equal `14/5`. Equal sums do not identify the two rows. One shared coordinate and one shared sum still leave two rows. The stronger reading that this sum was obtained by multiplying an operator fails because this sheet never forms that product. No square root is in the statement, so neither row is attainment of `2√2`. The packet does not read a squared-gap flag as that attainment, and it does not select the Born rule.

This packet does not identify either tuple with section 19.11, with the constant loss `3/20`, or with the two integer comparisons. Those separations are G26, G27, and G28.

## G26. Section 19.11 numerator sum, not the Q2 tuple

Source: `team_3_bell/proposals/G26/`, `prose.md` lines 5–29, `math.md` lines 5–49, `Witness.lean` lines 1–22, `example.py` lines 1–9, `arbiter.md` line 1.

The parties share the combination `e00 + e01 + e10 - e11` and three recorded lists:

- Q2 `(3/5, 3/5, 4/5, -4/5)`.
- Section 19.11 `(4/5, 4/5, 4/5, -2/5)`.
- Wigner `(3/5, 4/5, 4/5, -3/5)`.

The check in this packet is the section 19.11 line, together with the distinction from Q2. The third list is named so that "the other tuple with the same sum" is not left as a single rival. Prose states `4/5 + 4/5 + 4/5 - (-2/5) = 14/5`, and states the same sum for the other two lists. Pairwise, the first components `4/5` and `3/5` separate section 19.11 from Q2 and from Wigner. The second components `4/5` and `3/5` separate Wigner from Q2. Section 19.11 and Q2 also differ in the fourth place and agree in the third. Agreement in one place is not equality of the tuples.

The filed Lean stores numerators `(4, 4, 4, -2)` and `(3, 3, 4, -4)`. `theorem g26_section1911_sum` is `((4 : Int) + 4 + 4 - (-2)) * 5 = 14 * 5`, by `decide`. That is the cleared multiple. It is not itself the rational equality. The arbiter records that the rational equality is the prose and the Python assertion, and that `4 + 4 + 4 - (-2) = 14` is not broken. `theorem g26_section1911_ne_q2` is inequality of those two integer 4-tuples, by `decide`. Python asserts the rational signed sum `14/5` and `section_1911 != q2`, and the arbiter records exit 0. The three pairwise inequalities as Lean theorems are G28, not this file.

The four entries are rationals, and the displayed sum is all this packet uses to obtain `14/5`. The monograph's mixture sentence, `3/5` of the PR box plus `1/5` of the shared-bit model `a = b` plus `1/5` of uniform noise, is part of the same recorded paragraph. It is not a hypothesis this packet needs in order to add four rationals. It is not optional for a reading of the sum as a quantum representation. This packet does not adopt that reading. A value below `2√2` does not place the section 19.11 fixture in the quantum set. The packet says the monograph says so. This section does not attain `2√2` and does not select the Born rule.

No Pauli product is formed. Storing an operator label beside a receipt is not this sum. Sharing `14/5` does not identify the three tuples with each other, with the constant-loss score, or with `14 * 14 < 8 * 25` and `14 > 2 * 5`. The integer comparison is not a density matrix.

## G27. Constant loss, not the Q2 tuple

Source: `team_3_bell/proposals/G27/`, `prose.md` lines 5–33, `math.md` lines 5–45, `Witness.lean` lines 1–20, `example.py` lines 1–8, `opposition.md` lines 7–24, `arbiter.md` line 1.

The constant loss is the argument of `fromLoss`, written once per setting:

`(3/20, 3/20, 3/20, 3/20)`.

The archived score of the table built from that constant is the scalar `score isotropic = 14/5`. The loss list is not that scalar. The scalar is not a 4-tuple of correlators. Calling `3/20` itself the isotropic correlator row is a false name. Opposition records that false name and does not break the filed sequence comparison (`opposition.md`, lines 17–24). This section does not compute a further correlator row from that note.

Q2 is `(3/5, 3/5, 4/5, -4/5)`. The parties can check that the sequences differ. Already `3/20 ≠ 3/5`, since `3 * 5 ≠ 20 * 3`. The fourth Q2 entry `-4/5` is negative, and `3/20` is not. The filed Lean stores four pairs `(3, 20)` against `(3, 5), (3, 5), (4, 5), (-4, 5)`. `theorem g27_constant_loss_ne_q2` is inequality of those 4-tuples of pairs, by `decide`. `theorem g27_first_components_differ` is `(3 : Int) * 5 ≠ 3 * 20`, by `decide`, so the first components differ as rationals and not only as unreduced pairs. Python asserts the `Fraction` sequences differ, and the arbiter records exit 0. An assertion that the scores differ would be `14/5 ≠ 14/5` and would fail. The kept check compares sequences.

The same constant fails section 19.11 and Wigner at the first place: `3/20 ≠ 4/5` and `3/20 ≠ 3/5`. Prose and math state those two further inequalities. The filed Lean and Python state the comparison with Q2. This section does not add Lean for the other two.

`score isotropic = 14/5` can sit beside `S(Q2) = S(section 19.11) = S(Wigner) = 14/5`. A shared number is not sequence equality. The score does not make the loss list equal to Q2, to section 19.11, or to Wigner. It does not make `14 * 14 < 8 * 25` a density matrix, and it does not make `chsh(1, 1, 1, -1) = 4` a quantum bound. The score is not Tsirelson attainment. This packet does not claim that `fromLoss` produces the Q2 probability cells. It does not multiply Pauli matrices, and it does not reinterpret `3/20` as an expectation value.

## G28. Equal sums do not identify them

Source: `team_3_bell/proposals/G28/`, `prose.md` lines 5–29, `math.md` lines 5–61, `Witness.lean` lines 1–33, `example.py` lines 1–20, `opposition.md` lines 7–32, `arbiter.md` line 1.

The five objects named in the prose are:

1. Q2 `(3/5, 3/5, 4/5, -4/5)`.
2. The constant-loss isotropic score: loss `3/20` on every setting, table score `14/5`.
3. Section 19.11 `(4/5, 4/5, 4/5, -2/5)`.
4. The two integer inequalities `14 * 14 < 8 * 25` and `14 > 2 * 5`, kept as two statements.
5. Wigner `(3/5, 4/5, 4/5, -3/5)`.

Objects 1, 3, and 5 are the three correlator tuples. Prose and math state that they are pairwise unequal and that each CHSH sum is `14/5`. One witness coordinate is enough for each pair, and it is not the claim that every coordinate differs. Q2 and section 19.11 differ at the first coordinate `3/5 ≠ 4/5`. Q2 and Wigner differ at the second coordinate `3/5 ≠ 4/5`. Section 19.11 and Wigner differ at the fourth coordinate `-2/5 ≠ -3/5`. Q2 and Wigner share the first coordinate. Q2 and section 19.11 share the third. Opposition records the same limit: a gloss that every coordinate differs is false (`opposition.md`, lines 23–27).

The filed Lean stores numerators `(3, 3, 4, -4)`, `(4, 4, 4, -2)`, and `(3, 4, 4, -3)`. `numSum` adds the first three components and subtracts the fourth. Three theorems, each by `decide`, state the three pairwise inequalities of those integer 4-tuples. `theorem g28_sums_agree` states that each numerator sum equals `14`. The comment says that is why each signed sum is `14/5`. The theorem itself is the integer conjunction. Python asserts the three rational sums equal `14/5` and asserts the three row inequalities. The arbiter records exit 0. Equal numerator sums are the obstruction to "different tuples cannot share a CHSH sum." They are not a proof that the tuples coincide.

Object 2 is a score, not a tuple. The rational `score isotropic = 14/5` equals `S(Q2)` and is not the tuple Q2, because a rational is not a 4-tuple. The loss list differs from all three correlator tuples. The Lean file does not mention `fromLoss` or that score. Three pairwise inequalities do not by themselves name five objects. The naming is the prose. This section does not pretend the Lean file identified all five.

Object 4 is two statements, not one tuple. The header names `(14 : Int) * 14 < 8 * 25` and `(14 : Int) > 2 * 5` and says they are not these tuple comparisons. They are not theorems in this file. Python does not assert them. Section 11 states them as G22 and G23 and leaves them unmerged. A comparison of `196` with `200` does not display `(14, 10)`. A comparison of `14` with `10` does not display `(196, 200)`. Neither comparison displays four correlators. Folding them into one conjunction would still not make a 4-tuple, a table score, or a density matrix. This section does not prove them again and does not fold them into `numSum`.

A proposition is not a tuple. A score is not a tuple. A loss list is not a score. Terms for this distinction are the shared arithmetic, the CHSH combination, coordinatewise equality of 4-tuples, and the two integer comparisons as separate propositions. They are not a quantum representation.

## What the shared numeral does not do

The three correlator tuples can share the CHSH sum `14/5`. The constant-loss table can carry the archived score `14/5`. Those are equal numerals on different objects. Equal sums do not identify Q2, section 19.11, Wigner, and the constant loss. The loss list is the constant `3/20`, not a fourth copy of a correlator tuple, and not the score. The two integer comparisons are a further pair of sentences. They are not any of those four objects.

No Pauli product is formed in G24, G25, G26, G27, or G28. This section does not form one. It does not attain `2√2`. It does not select the Born rule. It does not place section 19.11 in a quantum set because a value sits below `2√2`. It does not turn `chsh(1, 1, 1, -1) = 4` into a quantum bound. G29 and G30 stay outside this section. They are refusals, not supports for these sums.

## No new theorem

The filed scripts are `g24`, `g24_cleared`, `g25`, `g25_cleared`, `g25_tuples_differ`, `g26_section1911_sum`, `g26_section1911_ne_q2`, `g27_constant_loss_ne_q2`, `g27_first_components_differ`, `g28_q2_ne_section1911`, `g28_q2_ne_wigner`, `g28_section1911_ne_wigner`, and `g28_sums_agree`. This section adds no theorem, no proof script, and no identification of the four objects. `lake` was not run on them here. The Python exits are the arbiter's record, not a kernel receipt.

This section does not discharge GEN-WDP-O01 through O05, OWE-4264, DER-9304, Tsirelson attainment, Born uniqueness, institutional standing, or a cosmological handover. G06 stays `KILL` and is not a source here.
