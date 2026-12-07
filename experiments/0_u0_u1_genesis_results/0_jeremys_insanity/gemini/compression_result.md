# Checked reduction

**AuthorityEffect:** None.

Revision `e26692eb1f2cf2e2d9f5996686f19f965c7f944d`. Frozen `grh-compact` sources were not edited. The scorer was not run.

## Strongest result

Symmetry of `F(s) = (4s-1)(4s-3)` does not force a zero of `F` on `Re(s) = 1/2`. `F(1/4) = 0`, `F(3/4) = 0`, and `F(1/2) = -1`. On that line, `F(1/2+it) = -(1+16t^2)` is never zero. The certificate is the root list `1/4` and `3/4`, not the single sample at `t = 1`. Status of the three rational values: CHECKED FINITE. Status of that forcing claim: REFUTED. `H(s) = (2s-1)^2` is symmetric and `H(1/2) = 0`, so one nonzero sample is not a certificate against every symmetric polynomial, and `F` is not placed in a kernel. Source and dependency compression of that kernel sentence: NOT ACHIEVED.

The budget identity that survives is scalar. Shares `[3, 1]` sum to `4` and the head `3` is not the equal share `2`. Shares `[5, 1]` sum to `6`, which is not at most `4`. A scalar `1` added after `4` is not `4`. Status of these instances: CHECKED FINITE. The general rational iff is the existing `UnequalLiftProduct` text. Status of that text as rational arithmetic: PROVED there. Status of a `HeightLe` transport: OPEN.

`6 = 2+2+2 = 3+3`. In `2x+3y` with `x, y ≤ 6`, `2` and `3` have no nontrivial split, and `6` has the splits `(2, 4)`, `(3, 3)`, and `(4, 2)`. Status of that search: CHECKED FINITE. Status of "irreducibility implies unique factorization" on this monoid: REFUTED. The two writings alone are not that refutation. The search is part of it.

`G(s) = s(s-4)` satisfies `G(s) = G(4-s)` for every rational `s`. The model values are `G(0) = 0`, `G(4) = 0`, `G(2) = -4`, and `G(1/2) = -7/4`. Status of the rational identity and values is PROVED in [FiveControls.lean](../../lean4/FiveControls.lean) (`G_sym`, `G_model`). Over the complex numbers, `s ↦ 4-s` fixes only `2` and preserves `Re(s) = 2`, acting on that line by `t ↦ -t` for `s = 2+it`. The factorization gives the only zeros `0` and `4`, both off that line. Equivalently, `G(2+it) = -(4+t²)` for every real `t`. This refutes the inference from this reflection symmetry to a zero on its invariant line. The rational value at `1/2` is a separate control.

`B(s) = 240 · 2^{-s} · ζ(s) · ζ(s-3)` fails `B(s) = B(4-s)`. The classical values `ζ(-2) = 0` and `ζ(6) = π⁶/945` give `B(-2) = 0` and `B(6) = π⁶ζ(3)/252 > 0`. Here `ζ(-5)` is finite and `ζ(3) > 0` by the converging Dirichlet series. [NIST DLMF §25.4](https://dlmf.nist.gov/25.4) and [§25.6](https://dlmf.nist.gov/25.6).

For the completed factor `Φ(s) = (2π)^{-s} Γ(s) ζ(s) ζ(s-3)`, put `Λ₀(s) = π^{-s/2} Γ(s/2) ζ(s)` and `R(s) = (s-1)(s-3)/(8π²)`. Gamma recurrence and duplication give `Φ(s) = R(s)Λ₀(s)Λ₀(s-3)` as a meromorphic identity. The classical equation `Λ₀(s) = Λ₀(1-s)` interchanges the two factors under `s ↦ 4-s`, and `R(4-s) = R(s)`. It follows that `Φ(s) = Φ(4-s)`. In particular, `Φ(6) = ζ(3)/504` and the removable value `Φ(-2)` is the same. These are analytic calculations using classical identities. The shipped Lean and Python controls use finite arithmetic. [NIST DLMF §5.5](https://dlmf.nist.gov/5.5) and [§25.4](https://dlmf.nist.gov/25.4).

Squared displacement of `{1/4, 3/4}` about `1/2` is `1/8`. Status: CHECKED FINITE. Exact recovery of the pair is not a smaller exponent. Status of that improvement claim: REFUTED.

`report(0) = report(1) = 0` obstructs `need(0) = 0`, `need(1) = 1`, and does not obstruct `need(0) = need(1) = 0`. Status: CHECKED FINITE.

The proposal to improve `star_inequality` by taking `N` copies of one witness or using E8's dimension returned to the start of deliberation. It supplied no quantitative improvement. The completed-factor identity concerns a different expression from the budget estimate in the frozen proof.

## Pinned target

The frozen source gives the target types in [Statements.lean](https://github.com/dbccpage/omega_codex/blob/e26692eb1f2cf2e2d9f5996686f19f965c7f944d/experiments/riemann_hypo/lean4/grh-compact/src/Statements.lean) and their theorem declarations in [Main.lean](https://github.com/dbccpage/omega_codex/blob/e26692eb1f2cf2e2d9f5996686f19f965c7f944d/experiments/riemann_hypo/lean4/grh-compact/src/Main.lean). The status here is relative to the Genesis approach.

- `RiemannZetaZerosOnLine`. OPEN.
- `DirichletLNonvanishingRightOfHalf`. OPEN.
- `DirichletLZerosOnLine`. OPEN.
- `PrimitiveDirichletLZerosOnLine`, for primitive Dirichlet characters of every modulus `N ≠ 0` and zeros in `0 < Re < 1`. OPEN.

`star_inequality` is proved in frozen [New/Main.lean](https://github.com/dbccpage/omega_codex/blob/e26692eb1f2cf2e2d9f5996686f19f965c7f944d/experiments/riemann_hypo/lean4/grh-compact/src/New/Main.lean#L3-L24) as `D.m * D.remainder ≤ D.logB^2 * D.budget`. That proof uses the crude estimate and cancels a positive row dimension. A replacement for that step stays OPEN here. The [frozen README](https://github.com/dbccpage/omega_codex/blob/e26692eb1f2cf2e2d9f5996686f19f965c7f944d/experiments/riemann_hypo/lean4/grh-compact/README.md) reports a score of 49,372 for its submission. This experiment produced no new score.

The coefficient bound at `2/3` is OPEN. A root strictly between `2/3` and `4/5` is a weaker gap: its radius about `2` lies strictly between `5/4` and `3/2`.

## Compression

| Measurement axis | Frozen baseline (`grh-compact`) | Genesis candidate (`gemini/`) | Status |
| --- | --- | --- | --- |
| Official source score | `49,372` ([frozen README](https://github.com/dbccpage/omega_codex/blob/e26692eb1f2cf2e2d9f5996686f19f965c7f944d/experiments/riemann_hypo/lean4/grh-compact/README.md)) | None produced (no candidate scored) | `NOT ACHIEVED` |
| Dependency closure | Imports `Mathlib` via `Statements.lean` / `Main.lean` | `FiveControls.lean` / `jeremys_insanity.lean` (`import Init` / core Lean, not a reduction of the 4 targets) | `NOT ACHIEVED` |
| Target / assumption equivalence | Declares `RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, `PrimitiveDirichletLZerosOnLine` | Finite controls separate symmetry, unique writing, recovery, and report collision; no realization map onto the 4 target types | `NOT ACHIEVED` |

Source compression: NOT ACHIEVED. No contest score was computed for Genesis (`49,372` belongs solely to the frozen `grh-compact` submission).

Dependency compression: NOT ACHIEVED. The new file is `import Init`. It is not a smaller cone for the four propositions, and it does not remove the Mathlib import of `Statements.lean`.

Mathematical compression: NOT ACHIEVED for the four propositions. The organizing fact that was checked is the separation of symmetry, unique writing, recovery, and report collision. That separation does not imply the propositions.

## Receipt

Author's receipt for Lean 4.33.0, `import Init`: `lean experiments/0_u0_u1_genesis_results/lean4/FiveControls.lean` (exit code `0`, axioms `propext`, `Classical.choice`, `Quot.sound` or none, no `sorryAx`). Note: `FiveControls.lean` was not recompiled in this `gemini/` pass (`O063` tracks `gemini/jeremys_insanity.lean`, which is separately verified in [verification_receipt.json](verification_receipt.json)).

Python: `experiments/0_u0_u1_genesis_results/code/five_controls.py` and `test_five_controls.py`. The unit test calls `evaluate()` and passed under `py -3.12 -B -m unittest -v test_five_controls.py` (see [verification_receipt.json](verification_receipt.json)).

## Frontier

The Genesis approach leaves open a derivation of the four targets, an improvement to `star_inequality`, the `2/3` coefficient bound (`limsup |a_n|^{1/n} ≤ 2/3` remains a distinct quantitative obligation with no proved typed derivation), and a typed functorial transport from the rational `UnequalLiftProduct` charge identity onto `HeightLe` of `chainDeterminant`. No score was computed for this approach. The identification of the supplied MSS-N notes with a derivation of the four targets is REFUTED on the evidence reviewed in [the MSS-N reading](mssn_reading.md).
