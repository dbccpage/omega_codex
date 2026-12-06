# 11. Integer Bell

AuthorityEffect: None. This section restates the KEEP packets G21, G22, and G23. It does not discharge a DAG row, a register row, or a frozen archive sentence. It is not `TOE.md`. Woland and Jesus have not sat. Kernel axioms are not Terms.

The arbiter's close is `team_3_bell/TEAM_VERDICT.md`, lines 9–13 and 22. G21 is `chsh(1, 1, 1, -1) = 4` as integer arithmetic, not a quantum bound. G22 is `14 * 14 < 8 * (5 * 5)`, not a tuple and not `14 > 2 * 5`. G23 is `14 > 2 * 5`, not the squared gap and not a chosen correlator row. No proof was added by the arbiter. `lake` and `cargo` were not run. Each `example.py` was run with the system Python and exited 0. No filed packet identifies two different `14/5` objects, claims Tsirelson attainment, claims Born uniqueness, or uses `sorry` or `Classical.choice`.

## G21. `chsh(1, 1, 1, -1) = 4`

Source: `team_3_bell/proposals/G21/`, `prose.md` lines 7–30, `math.md` lines 5–31, `Witness.lean` lines 5–11, `example.py` lines 4–8, `opposition.md` lines 7–29, `arbiter.md` line 1.

The parties share one functional on four integers, in setting order `(E00, E01, E10, E11)`:

`chsh(E00, E01, E10, E11) = E00 + E01 + E10 - E11`.

The only inputs on this sheet are `1, 1, 1, -1`. No state, operator, probability weight, or hidden-variable table is supplied. The check has force only for that functional and those four inputs.

The parties can check `1 + 1 + 1 - (-1) = 4`. The filed definition is `chsh (a b c d : Int) := a + b + c - d`. The filed script is `theorem g21 : chsh 1 1 1 (-1) = 4`, by `unfold` and `omega`. The Python assertion is the same sum on `Fraction` and exited 0. That arithmetic is the whole check. This section does not replay the archived weight functional and does not import it.

The value `4` is not a quantum bound. The kept opposition says the conditional statement opened as `WDP-CH19-O02` is `S^2 ≤ 8` under hypotheses this identity does not state, and that `(4 : Int) * 4 > 8` is a different archived comparison. A number whose square that comparison places strictly above `8` is not the upper bound that says squares are at most `8`. The neighboring sentence that runs a classical violation, Tsirelson's `2√2`, and an algebraic `4` together is not a source for this sheet. Attainment of `2√2` is not a theorem here. This section does not prove `4 * 4 > 8` and does not adopt `S^2 ≤ 8`.

The numeral `4` is not the classical bound on weights. The packet points at a conclusion `chsh weight ≤ 2` for a nonnegative global section on the CHSH cover. That quantifier is over weights. It is not this substitution.

The same four inputs are not a local deterministic strategy on outcomes in `{-1, +1}`. The filed countermodel rewrites the combination as `a0*b0 + a0*b1 + a1*b0 - a1*b1`. If `b0 = b1`, the combination is in `{-2, 2}`. If `b0 = -b1`, it is again in `{-2, 2}`. The value `4` is in neither set. That case split obstructs reading G21 as such a strategy. It is not a Hilbert calculation. The further countermodel `chsh(1, 1, 1, 1) = 2` obstructs reading every 4-tuple with entries in `{-1, +1}` as the value `4`. One sign pattern is not every sign pattern: `1 + 1 + (-1) - 1` is `0`, not `4`.

The sum is not an operator product. `def chsh` does not multiply Pauli matrices. `(1, 1, 1, -1)` is not a `14/5` row, and `4` is not `14/5`. Sharing the functional does not identify the input rows.

## G22. `14 * 14 < 8 * (5 * 5)`

Source: `team_3_bell/proposals/G22/`, `prose.md` lines 5–28, `math.md` lines 5–28, `Witness.lean` lines 5–7, `example.py` line 3, `opposition.md` lines 5–23, `arbiter.md` line 1.

The parties share the integers `14`, `8`, and `5` and the comparison `14 * 14 < 8 * (5 * 5)`. No correlator row, state, or square root is an input. The check has force only for this comparison.

The parties can check `14 * 14 = 196` and `8 * (5 * 5) = 200`, so `196 < 200`. The denominator `25` is positive, so clearing it is the same comparison: `(14/5)^2 < 8` if and only if `196 < 200`. The filed script is `theorem g22 : (14 : Int) * 14 < 8 * (5 * 5)`, by `omega`. The Python assertion is that comparison on `Fraction` and exited 0. The packet points at `rational_quantum_witness_bound` as the archived integer statement of this shape, and at a comment that names a second comparison which the theorem itself does not state. This sheet is only the squared comparison. It does not import that file. The same packet's header note is that the general rational positivity and Tsirelson operator theorem is not mechanized there.

`196 < 200` is not a density matrix, not a correlator tuple, and not a quantum bound. It has no matrix entries, no trace, and no positivity predicate. It does not record four coordinates, so it does not select a row. The numeral `8` is not `2√2` unless a square root is added. This sheet does not add one. A strict integer gap under `8` is not attainment of `2√2` and is not membership in a quantum set. The packet records the monograph's refusal to place a model in the quantum set merely because a value sits below `2√2`.

The value `4` is not this bound either. The kept opposition says the PR identity satisfies `4 * 4 > 8`, so `4` lies outside the square comparison G22 clears. Calling `4` the quantum bound contradicts that archived gap. Calling G22's inequality the quantum bound fails because the inequality does not name a correlation.

## G23. `14 > 2 * 5`

Source: `team_3_bell/proposals/G23/`, `prose.md` lines 5–28, `math.md` lines 5–28, `Witness.lean` lines 5–7, `example.py` line 3, `opposition.md` lines 5–21, `arbiter.md` line 1.

The parties share `14 > 2 * 5`. The numerals are `14`, `2`, and `5`. No correlator, table of sixteen cells, or density operator is supplied.

The parties can check `2 * 5 = 10` and `14 > 10`. The denominator `5` is positive, so clearing it is the same comparison: `14/5 > 2`. The filed script is `theorem g23 : (14 : Int) > 2 * 5`, by `omega`. The Python assertion is that comparison on `Fraction` and exited 0. The packet points at `rational_quantum_witness_nonclassical` as the archived integer statement of this shape, and at the squared comparison as a different line. This sheet is only `14 > 10`.

An excess over `2` is not an upper bound. The value `4` is not a quantum bound, and G23 is not a quantum bound. The kept opposition says `4 > 2` and `4 * 4 > 8`, so "greater than `2`" holds for the PR value, which the square comparison excludes. If this inequality were the quantum bound, that PR value would sit inside it. It does not. The conditional upper bound `S^2 ≤ 8` remains under hypotheses this inequality does not state. This section does not adopt that bound.

`14 > 10` does not select a correlator row. The filed countermodel says `(4/5, 4/5, 4/5, -2/5)` is a different row whose own combination is also `14/5`, hence also greater than `2`. One gap above `2` does not identify the row. The kept opposition says the same of the three tuples that share a sum of `14/5`: they are pairwise unequal, and a comparison of `14` with `10` does not say which list produced `14`. The constant-loss score is a further object with the numeral `14/5` and is not a correlator tuple. This section does not compute those sums and does not identify the objects.

The comparison quantifies over nothing. It is not the classical-bound statement for nonnegative global sections, which quantifies over weights. The numeral `14` is not a weight. Nothing is multiplied except `2` and `5`.

## The two inequalities stay unmerged

G22 and G23 are two declarations. One contains the factor `8 * (5 * 5)`. The other does not. Clearing a positive denominator stays inside the sentence that was cleared. It does not make `(14/5)^2 < 8` the same sentence as `14/5 > 2`, and it does not identify two different `14/5` objects.

The filed countermodels already separate the shapes. Numerator `0` and denominator `5` satisfy `0 * 0 < 8 * (5 * 5)` and fail `0 > 2 * 5`. Numerator `15` and denominator `5` satisfy `15 > 2 * 5` and fail `15 * 15 < 8 * (5 * 5)`, since `225` is not strictly below `200`. Each shape can hold while the other fails. That obstructs reading either comparison as the other, and it obstructs reading the pair as one statement.

Both comparisons are true of the numerals `14` and `5`. That is two checks on one sheet of numerals. It is not a biconditional, not a single bound, and not an interval that places `14/5` between `2` and `2√2`. This section does not write that chain. The value `4` is not a point on it, and `4` is not a quantum bound.

## No new theorem

The filed scripts are `g21`, `g22`, and `g23`. This section adds no theorem, no proof script, and no identification of the three sentences. `lake` was not run on them here. The Python exits are the arbiter's record, not a kernel receipt.

This section does not discharge GEN-WDP-O01 through O05, OWE-4264, DER-9304, Tsirelson attainment, Born uniqueness, institutional standing, or a cosmological handover. G24 through G30 are outside this section.
