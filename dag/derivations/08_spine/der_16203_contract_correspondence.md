# DER-16203: BCNF implication, deterministic replay and square-readout curvature

- **Statement** On lists of nontrivial dependencies, the superkey test implies the superkey-or-prime test. Equal event lists replay identically from each common state. For the named axis energy the quadratic trapezoid curvature budget 2 works on every grid and 1 fails. The Rust census checks grids 1 through 8, nontrivial dependency lists of length 0 through 3 whose sides are the subsets of {0,1}, and equal event lists of length 0 through 4 on one 14-event alphabet from genesisP: the two square-trapezoid comparisons hold on those grids, every such list whose determinants are superkeys is accepted by the superkey-or-prime checker, and the two copies of each event list replay to the same state; that census does not decide the claim for every grid, every attribute type, or every event list.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-4378, OWE-7115, and OWE-50 are the historical obligations discharged on their stated terms by the Lean module. This note records the finite census. It does not replace `equal_history_replay`, `bcnf_implies_3nf`, or `axis_energy_quadrature`.
- **Counterexamples / Excluded Scope** countermodel: grid 0, where the strict comparison is not stated, and any grid of size 9 or greater. obstructs: reading the census as every grid. countermodel: an attribute other than 0 or 1, a side that repeats an attribute or uses another order, and a dependency list of length 4 or greater. obstructs: reading the census as every attribute type. countermodel: a right side contained in its left side. obstructs: feeding the checkers an input the stated nontrivial lists exclude. countermodel: a determinant that fails the supplied superkey test. obstructs: reading the rows as acceptance of every dependency list. countermodel: an event outside the 14-event alphabet, a list of length 5 or greater, and a start state other than `genesisP`. obstructs: reading the census as every event list.
- **Lean / Rust / Receipt Pointers** [Lean](../../../lean4/WitnessedDifference/ContractCorrespondence.lean) · [Rust census](../../../code/rust/math/information_theory/succession/contract_correspondence.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](obligation_derivations/evidence/ContractCorrespondence.json)

## Census

`E(i, 0) = i^2`. `sq(i) = i^2`. With `N` panels,

\[
\mathrm{trapScaled}(\mathrm{sq}, N) = N^2 + 2 \sum_{i=1}^{N-1} i^2.
\]

Clearing the trapezoid error `1/(6 N^2)` by `6 N^3` is the equality `3 * trapScaled(sq, N) = 2 N^3 + N`. Clearing the miss of the understated constant by `12 N^3` is the strict comparison `6 * trapScaled(sq, N) - N > 4 N^3`. The eight grids give

\[
1,\ 6,\ 19,\ 44,\ 85,\ 146,\ 231,\ 344.
\]

Both comparisons hold on each of those values. Marks `i` from 0 through 8 are the only places `E` and `sq` are compared. The subtraction in the census is exact; on `sq` the interior sum does not pass below `sq(0)`.

The attribute set has two elements. The sides in the census are the subsets, written in increasing order, so there are four sides. A dependency is nontrivial when some attribute of the right side is absent from the left side. There are `16 - 9 = 7` such dependencies: three from the empty side, and two from each singleton. Lists of length 0 through 3 number

\[
\sum_{k=0}^{3} 7^k = 400.
\]

A superkey table is one of the `2^4 = 16` functions on those sides. A prime table is one of the `2^2 = 4` functions on `{0, 1}`. The product is 25600 triples. The triples whose every determinant is a superkey number 6944. On each of them the superkey-or-prime checker accepts, because the superkey disjunct is already true. The empty list is one of the 400: every determinant test holds vacuously, and the checker accepts it.

The named start is `genesisP`: empty stores, budget 0, licensed, not halted, and no observation. The alphabet is the 14 events `AdmitOcc(0)`, `AdmitOcc(1)`, `AssertWit(0, 1)`, `AssertWit(0, 0)`, `AdmitWit(0, 1)`, `Protect(0, 1)`, `DeclareObs`, `AddCol([0])`, `AddCol([1])`, `RefineCol([0], 1)`, `Refuse(0, 1)`, `SetBudget(1)`, `SetLicense(false)`, and `Halt`. Lists of length 0 through 4 number

\[
\sum_{k=0}^{4} 14^k = 41371.
\]

Each list is copied. The copies are equal, and `replayP` from `genesisP` agrees on them. The empty list replays to `genesisP`.

The receipt `ContractCorrespondence.json` records Lean 4.33.0 and allows `propext` and `Quot.sound` on `equal_history_replay`, `bcnf_implies_3nf`, and `axis_energy_quadrature`. This note does not add a theorem. The claim on every positive grid, every attribute type, and every event list remains the Lean proof.

## Atlas summary

Source: [der_16203_contract_correspondence.md](atlas_summaries/der_16203_contract_correspondence.md).

The Lean module `WitnessedDifference.ContractCorrespondence` is unchanged. `equal_history_replay` rewrites either event list by the given equality, so the same `replayP` result holds at every common state. `bcnf_implies_3nf` says that a list on which every determinant passes the supplied superkey test also passes the supplied superkey-or-prime test. `axis_energy_quadrature` identifies `E(i, 0)` with `sq` and, for every positive grid, checks `3 * trapScaled(sq, n) = 2 n^3 + n` and `6 * trapScaled(sq, n) - n > 4 n^3`. The receipt allows only `propext` and `Quot.sound`.

The Rust census is `code/rust/math/information_theory/succession/contract_correspondence.rs`, compiled by the existing test target `code/rust/tests/spine/succession.rs`. It calls `replay` from the passage mirror and evaluates `trapScaled` and `sq` as integer recursions. No second stepper and no floating quotient are built.

- Task: check the named axis square on a finite grid range. Comparison class: `n` from 1 through 8, and the marks `i` from 0 through 8 that those grids read. Cost: nine comparisons of `E(i, 0) = i^2 + 0^2` with `sq(i) = i^2`, then eight values of `trapScaled(sq, n) = n^2 + 2 \sum_{i=1}^{n-1} i^2`. On these grids that value is 1, 6, 19, 44, 85, 146, 231, 344, the cleared equality holds, and the cleared strict comparison holds. Grid 0 is not a row. Grid 9 is not a row.
- Task: check the superkey test against the superkey-or-prime test. Comparison class: the attribute set `{0, 1}`, sides the four subsets written in increasing order, and the 7 dependencies whose right side is not contained in the left side. Lists of those dependencies of length 0 through 3: 400 lists. Superkey tables on the four sides: 16. Prime tables on the two attributes: 4. Cost: 25600 scans, of which 6944 meet the superkey hypothesis, and those 6944 are accepted by the superkey-or-prime checker. A repeated attribute, another order, an attribute outside `{0, 1}`, and a list of length 4 are not rows. A determinant that fails the superkey test is not a hypothesis row.
- Task: check equal event lists at one named start. Comparison class: the 14 events listed for the passage carrier, and lists of length 0 through 4. There are 41371 such lists. The start is `genesisP`. Cost: two replays of equal copies per list. The copies agree, and both replays agree, including the empty list, which stays at `genesisP`. Length 5 is not a row. `AdmitOcc(2)` is not a row. Another start state is not a row.

The dossier is `dag/derivations/08_spine/der_16203_contract_correspondence.md`. The Lean receipt is `dag/derivations/08_spine/obligation_derivations/evidence/ContractCorrespondence.json`. The claim for every grid, every attribute type, and every event list remains the Lean proof.
