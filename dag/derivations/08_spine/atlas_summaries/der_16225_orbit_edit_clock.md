# DER-16225: Rust census of the shortest unit-edit clock on thirteen profiles

The Lean module `WitnessedDifference.OrbitEditClock` is unchanged. It imports `WitnessedDifference.OrbitCalibration`. This census does not redo that census. `calibrated_scale` stays in Lean. The receipt allows only `propext` and `Quot.sound`. `elapsed_bound`, for every path, stays in Lean. DER-16223 is not a row. Counts, edit lengths, and the two prices are integers. No floating value is formed.

The Rust census is `code/rust/math/information_theory/succession/orbit_edit_clock.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`.

- Task: for every profile of length 0, 1, or 2 with entries in \(\{0,1,2\}\), check the head-first increment path from the zero list of that length. It has one edit per added occurrence, ends at the profile, and has length equal to the sum. Search profiles of the same length with entries in \(\{0,1,2,3\}\), from zero, through depth equal to the sum, and check that the target first appears at that depth. Check that every one-step edit from these profiles changes the sum by \(+1\) or by \(-1\). From \([0,0]\), one add followed by the matching remove returns in 2 steps, which is longer than the zero-length stay. Check \(a=3-2=1\) and \(b=2-a=1\), with a path of length 2 from \([0,0]\) to \([1,1]\) and a path of length 3 from \([0,0]\) to \([2,1]\). Comparison class: those 13 profiles. A length of 3 is not a row. An entry of 3 is not a target row. An entry of 4 is not a search state. Cost: the edit count. On each of these profiles it equals the sum. The prices of the two cycles are the integers 2 and 3. The entry 2 in \([2,1]\) is a count, not a second price. The census does not claim every profile or every integer price outside this arithmetic.

An edit changes one coordinate by \(+1\), or by \(-1\) when that coordinate is at least 1. The increment path raises the first coordinate from 0 to its count, then the second coordinate. The search is only the box of entries at most 3. It is not `elapsed_bound`. A path that would use an entry of 4 is not a search state.

The dossier is `dag/derivations/08_spine/der_16225_orbit_edit_clock.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/OrbitEditClock.json`.

## Census

The comparison class is every profile of length \(n\in\{0,1,2\}\) with each entry in \(\{0,1,2\}\):

\[
\sum_{n=0}^{2} 3^{n}=1+3+9=13.
\]

For a profile \(x\), the cost on this row is the edit count of the increment path, and that count equals \(\sum_i x_i\). The largest sum in the class is \(2+2=4\), the profile \([2,2]\).

The same-length search states have entries in \(\{0,1,2,3\}\). There is 1 state of length 0, \(4\) of length 1, and \(4^2=16\) of length 2. An entry of 3 is one of those states. It is not a target row. An entry of 4 is not generated as a state. The search starts at the zero list and stops at depth equal to the sum. On each of the 13 rows the target is first present at that depth.

A coordinate always admits an add. It admits a remove when its entry is at least 1. Length 0 contributes 0 edits. Length 1 contributes \(1+2+2=5\). Length 2 contributes one profile with two zeros (\(2\) edits), four profiles with one positive entry (\(4\cdot 3=12\)), and four profiles with two positive entries (\(4\cdot 4=16\)). The total is \(5+30=35\). Each of those edits changes the sum by \(+1\) or by \(-1\).

The stay at \([0,0]\) has length 0. Adding on the first coordinate and removing it is

\[
[0,0]\to[1,0]\to[0,0],
\]

which has length 2. The second coordinate has the same length. Both are longer than the stay. This is one return inside the class, not a bound on every closed walk.

The two cycle equations use the sums as prices and the entries as counts:

\[
a+b=2,\qquad 2a+b=3.
\]

The coefficient \(2\) is the first entry of \([2,1]\). It is not a price. Subtracting gives

\[
a=3-2=1,\qquad b=2-a=1.
\]

The same increment construction is

\[
[0,0]\to[1,0]\to[1,1]
\]

of length 2, and

\[
[0,0]\to[1,0]\to[2,0]\to[2,1]
\]

of length 3. Those two integers are the prices checked here. `elapsed_bound`, `calibrated_scale`, and DER-16223 stay outside this census.
