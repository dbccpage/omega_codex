# DER-16225: Cycle calibration by a shortest unit-edit clock

- **Statement** Starting with an empty occurrence inventory, the minimum number of single-coordinate edits is the sum of the target counts. This independent clock prices the two separating cycles at two and three and fixes each positive orbit weight at one in these units. The Rust census checks the thirteen profiles of length 0, 1, or 2 with entries in {0, 1, 2}, where the increment path from the zero list has one edit per added occurrence, ends at the profile, and has length equal to the sum, a same-length search with entries in {0, 1, 2, 3} through depth equal to the sum first meets the profile at that depth, every one-step edit changes the sum by +1 or by -1, one add from [0,0] followed by the matching remove returns in 2 steps and is longer than the zero-length stay, and a = 3 - 2 = 1 with b = 2 - a = 1, together with a path of length 2 from [0,0] to [1,1] and a path of length 3 from [0,0] to [2,1], while a length of 3 is not a row, an entry of 3 is not a target row, an entry of 4 is not a search state, an entry of 2 is a count rather than a second price, and the census does not claim every profile or every integer price outside this arithmetic.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** The Lean module is the shortest unit-edit clock on its stated carrier. This note records the finite census. It does not replace `shortest` or `two_cycle_calibration`. It does not replace `elapsed_bound`. It does not reopen `calibrated_scale`. It does not close DER-16223.
- **Counterexamples / Excluded Scope** countermodel: a profile of length 3, including [0,0,0]. It is not a row. obstructs: reading the census as `shortest` for every profile. countermodel: an entry of 3, including [3] and [2,3]. It is not a target row. obstructs: reading every natural count as a target row. countermodel: an entry of 4. It is not a search state. obstructs: reading the box search as every edit path, including paths that leave the box. countermodel: the entry 2 in [2,1]. It is a count. obstructs: reading that coordinate as the cycle price. countermodel: an integer price other than the two sums 2 and 3 solved by a = 3 - 2 and b = 2 - a. obstructs: reading a = 1 and b = 1 as every integer price. countermodel: `elapsed_bound`. It stays in Lean. obstructs: reading the finite search as a bound on every path. countermodel: `calibrated_scale`. It stays in `OrbitCalibration`. obstructs: reading this census as that identity. countermodel: DER-16223. It is not a row. obstructs: reading this census as the sequencing cost model.
- **Lean / Rust / Receipt Pointers** [Lean](../../../lean4/WitnessedDifference/OrbitEditClock.lean) · [Rust census](../../../code/rust/src/spine/succession/orbit_edit_clock.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/OrbitEditClock.json) · [readout note](obligation_derivations/readout.md)

## Source, assumptions, result, checks, unresolved

The source is `lean4/WitnessedDifference/OrbitEditClock.lean`. The module imports `WitnessedDifference.OrbitCalibration` and this census does not redo it. The receipt allows only `propext` and `Quot.sound`. The census assumes an edit changes one coordinate by \(+1\), or by \(-1\) when the coordinate is at least 1, and it assumes exact integer arithmetic. The intended result is the finite census in the statement, not a proof of `elapsed_bound` and not a price for every integer profile. The check is the Rust test target above. Unresolved here, and left in Lean: every profile outside the 13, every integer price outside this arithmetic, the universal elapsed bound, `calibrated_scale`, and DER-16223. The edit count is the cost on these rows. It is not a minimum over a larger comparison class.

## Census

The comparison class is the profiles of length 0, 1, or 2 with entries in \(\{0,1,2\}\). The cost is the edit count.

\[
\sum_{n=0}^{2} 3^{n}=1+3+9=13.
\]

The increment path from the zero list adds the first coordinate, then the second, one edit per added occurrence. Its length is the sum. The search states of the same length have entries in \(\{0,1,2,3\}\). The search runs from the zero list through depth equal to the sum, and the target first appears at that depth. An entry of 4 is not a state in that search. An entry of 3 is not one of the 13 rows.

One-step edits from the 13 profiles number 35. Length 0 contributes 0, length 1 contributes \(1+2+2=5\), and length 2 contributes \(2+12+16=30\). Each changes the sum by \(+1\) or by \(-1\).

The stay at \([0,0]\) has length 0. The return

\[
[0,0]\to[1,0]\to[0,0]
\]

has length 2, so it is longer than the stay. The other coordinate has the same length.

The two equations are \(a+b=2\) and \(2a+b=3\). The coefficient 2 is the first entry of \([2,1]\), a count. Then \(a=3-2=1\) and \(b=2-a=1\). The paths

\[
[0,0]\to[1,0]\to[1,1],\qquad [0,0]\to[1,0]\to[2,0]\to[2,1]
\]

have lengths 2 and 3. Those are the two prices. The receipt `OrbitEditClock.json` records the Lean check. It allows `propext` and `Quot.sound`. This note does not add a theorem.
