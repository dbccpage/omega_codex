# Checked reduction

Revision `e26692eb1f2cf2e2d9f5996686f19f965c7f944d`. Frozen `grh-compact` sources were not edited. The scorer was not run.

## Strongest result

Symmetry of `F(s) = (4s-1)(4s-3)` does not force a zero of `F` on `Re(s) = 1/2`. `F(1/4) = 0`, `F(3/4) = 0`, and `F(1/2) = -1`. On that line, `F(1/2+it) = -(1+16t^2)` is never zero. The certificate is the root list `1/4` and `3/4`, not the single sample at `t = 1`. Status of the three rational values: CHECKED FINITE. Status of that forcing claim: REFUTED. `H(s) = (2s-1)^2` is symmetric and `H(1/2) = 0`, so one nonzero sample is not a certificate against every symmetric polynomial, and `F` is not placed in a kernel. Source and dependency compression of that kernel sentence: NOT ACHIEVED.

The budget identity that survives is scalar. Shares `[3, 1]` sum to `4` and the head `3` is not the equal share `2`. Shares `[5, 1]` sum to `6`, which is not at most `4`. A scalar `1` added after `4` is not `4`. Status of these instances: CHECKED FINITE. The general rational iff is the existing `UnequalLiftProduct` text. Status of that text as rational arithmetic: PROVED there. Status of a `HeightLe` transport: OPEN.

`6 = 2+2+2 = 3+3`. In `2x+3y` with `x, y ≤ 6`, `2` and `3` have no nontrivial split, and `6` has the splits `(2, 4)`, `(3, 3)`, and `(4, 2)`. Status of that search: CHECKED FINITE. Status of "irreducibility implies unique factorization" on this monoid: REFUTED. The two writings alone are not that refutation. The search is part of it.

`G(s) = s(s-4)` satisfies `G(s) = G(4-s)` for every rational `s`. The model values are `G(0) = 0`, `G(4) = 0`, `G(2) = -4`, and `G(1/2) = -7/4`. The fixed line of `s ↔ 4-s` is `Re = 2`. Status of the identity and of those four values: PROVED in `lean4/FiveControls.lean` (`G_sym`, `G_model`). Status of "symmetry of `G` forces a zero of `G` at `1/2`": REFUTED. The integers `240` and `3` name the factor in the note. They are not a value of zeta.

`B(s) = 240 · 2^{-s} · ζ(s) · ζ(s-3)` does not satisfy `B(s) = B(4-s)`. Status: REFUTED. The exchange witness is `B(6) - B(-2) = π^6 ζ(3) / 252 ≠ 0`. `Φ(s) = (2π)^{-s} Γ(s) ζ(s) ζ(s-3)` satisfies `Φ(s) = Φ(4-s)` only CONDITIONAL on `Λ_0(s) = Λ_0(1-s)`. One scalar, including `ζ(3)/504` at the removable point `s = 6`, is not that identity for every `s`. `FiveControls.lean` does not define zeta, and the Python checks do not evaluate it.

Squared displacement of `{1/4, 3/4}` about `1/2` is `1/8`. Status: CHECKED FINITE. Exact recovery of the pair is not a smaller exponent. Status of that improvement claim: REFUTED.

`report(0) = report(1) = 0` obstructs `need(0) = 0`, `need(1) = 1`, and does not obstruct `need(0) = need(1) = 0`. Status: CHECKED FINITE.

The opening that `N` copies of one witness, or E8 because it is 8-dimensional, changes `star_inequality` had no numerical example. That proposal was return-to-start. It was not retired. Status of `star_inequality`: OPEN. The archimedean factor in the returned proposal is not the dependency of the frozen inequality.

## Pinned target

`Statements.lean` defines, and does not prove:

- `RiemannZetaZerosOnLine`. OPEN.
- `DirichletLNonvanishingRightOfHalf`. OPEN.
- `DirichletLZerosOnLine`. OPEN.
- `PrimitiveDirichletLZerosOnLine`, for primitive Dirichlet characters of every modulus `N ≠ 0` and zeros in `0 < Re < 1`. OPEN.

`star_inequality` is `D.m * D.remainder ≤ D.logB^2 * D.budget`. Its frozen proof cancels a positive row dimension and still uses the crude estimate. Official score: OPEN.

The coefficient bound at `2/3` is OPEN. A root strictly between `2/3` and `4/5` is a weaker gap: its radius about `2` lies strictly between `5/4` and `3/2`.

## Compression

Source compression: NOT ACHIEVED. No contest score was computed.

Dependency compression: NOT ACHIEVED. The new file is `import Init`. It is not a smaller cone for the four propositions, and it does not remove the Mathlib import of `Statements.lean`.

Mathematical compression: NOT ACHIEVED for the four propositions. The organizing fact that was checked is the separation of symmetry, unique writing, recovery, and report collision. That separation does not imply the propositions.

## Receipt

Toolchain: Lean 4.33.0, `import Init`. Command: `lean experiments/0_u0_u1_genesis_results/lean4/FiveControls.lean`. Exit code 0. Printed axioms are `propext`, `Classical.choice`, and `Quot.sound`, or no axioms. No `sorryAx`.

Python: `experiments/0_u0_u1_genesis_results/code/five_controls.py` and `test_five_controls.py`. The unit test calls `evaluate()`.

## Frontier

Eight items stay OPEN: the four propositions, `star_inequality`, the official score, the `2/3` coefficient bound, and the `HeightLe` transport. Status of the identification that the notes in `experiments/riemann_hypo/docs/mssn_tower_arithmetic_research` are the argument for those four propositions: REFUTED. The four propositions stay OPEN. The finite checks do not close them, and that non-closure is only non-closure by these checks. The reading is `0_jeremys_insanity/gemini/mssn_reading.md`.
