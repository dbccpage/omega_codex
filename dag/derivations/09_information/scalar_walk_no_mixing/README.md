# DER-12602 · A one-component nearest-neighbour walk cannot mix

Milestone 6 (special relativity: maps that keep the cone), sub-derivation 4. Plan:
[top_ten_milestones.md](../../08_spine/milestones/top_ten_milestones.md#milestone-6-special-relativity-maps-that-keep-the-cone).

## Declared architecture (terms, OWE-10601)

- Carrier: one complex amplitude per site, amplitudes in the Gaussian rationals `ℚ(i)`.
- Sites: `ℤ`, read modulo `p` through `p`-periodic data (the cycle `ℤ/p`).
- Update: `(U f)(x) = a f(x − 1) + b f(x) + c f(x + 1)`, translation invariant, nearest
  neighbour; adjoint `(U† g)(y) = ā g(y + 1) + b̄ g(y) + c̄ g(y − 1)`.
- Norm: `|z|² = re² + im²`. Graph distance: `|j|` on `ℤ`, wrapping round on `ℤ/p`.

## Statement

1. **Finite propagation, any coefficients.** `Uⁿ f` at `x` reads `f` only at `x + j`,
   `|j| ≤ n` (`light_cone`). `U` keeps `p`-periodic data periodic (`walk_periodic`,
   `iter_periodic`), so on `ℤ/p` the same cone wraps round the cycle.
2. **Unitarity reads off two identities.** If `U†U` fixes the point mass at residue `0` and
   `p ≥ 5`, then `c̄ a = 0` and `b̄ a + c̄ b = 0` (`unitary_coefficients`). Only this one
   test vector is used.
3. **No mixing.** Those identities leave at most one of `a, b, c` nonzero
   (`at_most_one_term`, `no_mixing`), and the survivor has `|·|² = 1` (`surviving_norm`). So
   `U` is a phase times the shift, the stay map, or the shift back.
4. **One speed.** For the shift, `Uⁿ f (x) = aⁿ f (x − n)` (`pure_shift_iter`): every
   amplitude moves at the same speed and nothing spreads.

## Where it fails, and the positive control (Rust)

- `p = 3`: `S⁻¹ = S²`, so the three taps are not independent; `(2/3, −1/3, 2/3)` is a real
  orthogonal circulant with three nonzero taps.
- `p = 4`: `a S⁻¹ + c S = S⁻¹(a + c S²)` and `S²` has eigenvalues `±1`, so
  `a = (1+i)/2, c = (1−i)/2` is unitary with two taps (and is not unitary on `ℤ/5`).
- `p = 5, 7`: over a census set of 17 Gaussian rationals (`0`, 8 unit phases and 8 non-units,
  so 4 913 triples), exactly 24 walks are unitary and all 24 are single-term.
- Two components: the coined walk with rational coin `[[3/5, 4/5], [−4/5, 3/5]]` on `ℤ/11`
  keeps mass exactly and spreads a point mass over several sites, inside radius `n`.

So nontrivial mixing on this carrier needs extra internal components or a different
declared architecture; the one-component class is closed off.

## Terms

`S0_lean_core_host` and `declared_scalar_walk_terms` (OWE-10601): the carrier, update, norm
and distance above are chosen, not derived.

## Checks

- Lean: [ScalarWalkNoMixing.lean](../../../../lean4/WitnessedDifference/ScalarWalkNoMixing.lean),
  receipt [lean.json](evidence/lean.json): 22 theorems, axioms `propext` and `Quot.sound` only.
- Rust: [scalar_walk_no_mixing.rs](../../../../code/rust/checks/checks_g02/src/scalar_walk_no_mixing.rs)
  and [test_scalar_walk_no_mixing.rs](../../../../code/rust/checks/checks_g02/tests/test_scalar_walk_no_mixing.rs)
  (6 tests, exact arithmetic): the `p = 5, 7` census, the `p = 3` and `p = 4` mixers, single-term
  walks moving a point mass at speed `1, 0, −1` for ten steps, the coined-walk control, and
  the radius-`n` light cone of a non-unitary walk on `ℤ/31`.
- Mutations: [test_scalar_walk_no_mixing_mutations.rs](../../../../code/rust/checks/checks_g09/tests/test_scalar_walk_no_mixing_mutations.rs),
  seven statement mutations that must fail to compile.

## Not claimed

Nothing here links the cone `|j| ≤ n` to the Lorentzian interval of OWE-10600, or picks a
scale (DER-12601). The two-component walk is a Rust control, not a Lean theorem, and says
nothing about a continuum limit.
