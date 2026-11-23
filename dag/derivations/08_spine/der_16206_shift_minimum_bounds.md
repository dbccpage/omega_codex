# DER-16206: Two-sided bounds for the least integer shift

- **Statement** The least integer shift sum lies between the loop cost plus the pair disagreement and that same lower bound plus twice the oriented complete-graph objective at any comparison potential. The Rust census checks the 81 ordered atom lists with term count 0 through 2 and length 0 through 2 whose endpoints lie below that count, against the potentials in {-1, 0, 1} on those terms (679 pairs): each pair meets the reverse residual bound and the loop-plus-disagreement floor, and on each list the least shift sum inside that box meets the upper bound at every potential in the box; that census does not claim the box contains the global integer minimizer and does not claim every state.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-9301 is the historical obligation extended on its stated terms by the Lean module. This note records the finite census. It does not replace `reverse_cost_le` or `minimum_bounds`.
- **Counterexamples / Excluded Scope** countermodel: term count 3 or greater. obstructs: reading the census as every state. countermodel: an atom list of length 3 or greater. obstructs: reading the census as every finite atom list. countermodel: an endpoint that is not strictly below the term count. obstructs: reading a missing term as a row. countermodel: a potential value outside {-1, 0, 1}, including 2 and -2. obstructs: reading the box as every integer potential, and reading the least shift sum inside the box as the least integer shift sum. countermodel: the two-term list `r(0,1)`, `r(1,0)`. obstructs: reading the least shift sum as the loop sum plus twice a least oriented objective. On that list the loop sum is 0, the box contains a potential whose oriented objective is 0, and the least shift sum inside the box is 2.
- **Lean / Rust / Receipt Pointers** [Lean](../../../lean4/WitnessedDifference/ShiftMinimumBounds.lean) · [Rust census](../../../code/rust/src/spine/succession/shift_minimum_bounds.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [existing excess and shift sum](../../../code/rust/src/spine/information/change_cost.rs) · [receipt](obligation_derivations/evidence/ShiftMinimumBounds.json)

## Census

Let `e(x,y)` be the excess of a state: the number of assertions `x r y` minus the number of assertions `x s y`. For a potential `g` on the `n` present terms, the Lean sums are

\[
\mathrm{shiftSum}(G,g)=\sum_{x,y<n}\lvert e(x,y)+g(x)-g(y)\rvert,
\]

\[
\mathrm{loopSum}(G)=\sum_{x<n}\lvert e(x,x)\rvert,
\qquad
\mathrm{twoWaySum}(G)=\sum_{x<y<n}\lvert e(x,y)+e(y,x)\rvert,
\]

\[
\phi_1(n,H,g)=\sum_{x<y<n}\lvert H(x,y)-(g(y)-g(x))\rvert.
\]

`reverse_cost_le` is the comparison of the reversed cochain with the forward cochain plus the two-way sum:

\[
\phi_1(n,(x,y)\mapsto -e(y,x),g)\le\phi_1(n,e,g)+\mathrm{twoWaySum}(G).
\]

The floor at the same potential is \(\mathrm{loopSum}(G)+\mathrm{twoWaySum}(G)\le\mathrm{shiftSum}(G,g)\).

Let \(B_n=\{-1,0,1\}^n\). The box check is

\[
\min_{g\in B_n}\mathrm{shiftSum}(G,g)\le\mathrm{loopSum}(G)+\mathrm{twoWaySum}(G)+2\phi_1(n,e,h)
\quad\text{for every }h\in B_n.
\]

The minimum is only over \(B_n\). A coordinate outside \(\{-1,0,1\}\) is not searched.

There are \(2n^2\) atoms with both endpoints below \(n\). The ordered lists of length at most 2 are

\[
n=0:\ 1,\qquad n=1:\ 1+2+2^2=7,\qquad n=2:\ 1+8+8^2=73.
\]

The total is \(1+7+73=81\). The pairs with a potential in the box are

\[
1\cdot 1+7\cdot 3+73\cdot 9=679.
\]

On the list `r(0,1)`, `r(1,0)` the excess is \(e(0,1)=e(1,0)=1\) and the loops are zero. Then \(\mathrm{twoWaySum}=2\), the potential \((0,1)\) has \(\phi_1=0\), and every shift sum in the box is at least \(2\). The upper bound at that potential is \(0+2+2\cdot 0=2\), so the box least meets it and is not the loop sum plus twice the oriented objective.

The receipt `ShiftMinimumBounds.json` records Lean 4.33.0 and allows `propext` and `Quot.sound` on `reverse_cost_le` and `minimum_bounds`. This note does not add a theorem. The claim on every state, and the existence of a least integer potential, remain the Lean proof.
