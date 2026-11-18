# Phase kernels on Z/p (Milestone 5.1 and 5.2: DER-11500 to DER-11505)

Milestone 5 of [the ten milestones](../../08_spine/milestones/top_ten_milestones.md) asks how
far the finite chain gets toward the Schrödinger step ([write-up](../schrodinger_from_terms.md)).
This folder registers its finite core: the five phase-kernel results of the swarm and review
of PR #293 (5.1), and the Gauss-sum norm (5.2), as DAG nodes. The Lean moved from
`phase_kernels_swarm/` to [`lean4/PhaseKernels/`](../../../../lean4/PhaseKernels/) (names and
statements unchanged; two files gained a namespace and one fixture namespace was renamed so
the six modules build together). The Rust moved into the kernels crate,
[`code/rust/src/spine/information/phase_kernels/`](../../../../code/rust/src/spine/information/phase_kernels/),
with the checks in `checks_g07/tests/test_<module>.rs` and the statement mutations in
`checks_g09/tests/test_<module>_mutations.rs`. Each subfolder holds the Lean receipt.

Setting for all six: a kernel `K(x, y) = z^(c(y − x))` on `Z/N` (or a place-dependent table
`z^(W(x, y))`), `z` of exact order `M`, and **mass keeping** `K K* = N·I`, read in `Z[z]` in
characteristic zero: a count vector `n_j` is zero exactly when `Φ_M` divides `Σ n_j x^j`
(for `M = p` prime: all `n_j` equal).

## Terms (what must hold for the results to count)

- Lean 4.33 core is the host (`S0_lean_core_host`, OWE-01); axioms within propext and
  Quot.sound; no Mathlib, no `Classical`, no `native_decide`.
- `S` is a commutative ring with one and no zero divisors; `z` has exact order `p`.
- `p` is an odd prime, given as Euclid's property over `Int` and `¬ p ∣ 2`.
- Reading `K K*` with `conj z = z⁻¹` (the conjugate pairing) is a further term, not proved;
  the pairing is IMG-03.
- Every census reads zero in characteristic zero. In `F_11`, `z = 3` has order 5 and
  `2 z³ + 3 z⁴ = 0` with the uneven counts `(0, 0, 0, 2, 3)`, so a finite field breaks it.

## Results

| Node | Lean module (theorems) | Statement | Rust check (tests) | Mutants |
|---|---|---|---|---|
| DER-11500 | `QuadraticMassKeeping` (31) | `c(d) = αd² + βd + γ`, `p ∤ α`: rows pair to 0 (`row_orth`), diagonal `p` (`row_diag`); plane-wave law `Σ_x z^(a(x−y)² + kx) = G(a) z^(ky − wk²)` when `4aw ≡ 1` (`plane_wave`) | `test_quadratic_mass_keeping` (9) | 5 |
| DER-11501 | `GaussNorm` (6) | `G · G⁻ = p` with `G = Σ_x z^(c x)`, `G⁻ = Σ_x z^(−c x)` (`gauss_norm`) | `test_gauss_norm` (7) | 4 |
| DER-11502 | `QuadraticCycle` (22) | `K^t` scalar iff `p ∣ t` (`all_modes_period`, `least_period`); waves are the shift eigenvectors | `test_quadratic_cycle` (5) | 4 |
| DER-11503 | `RootOrderForced` (7) | bounded censuses: which `M` admit keepers on `N = 2, 3, 4, 5` sites | `test_root_order_forced` (6) | 4 |
| DER-11504 | `HbarTurnQuantum` (9) | reduced denominator of `A/M` is `D(N)` (`N` odd: `N`; even: `2N`); numerator free | `test_hbar_turn_quantum` (5) | 4 |
| DER-11505 | `PlaceCostP5` (12) | `W = x σ(y)` keeps mass outside the fixed-coordinate quadratic family | `test_place_cost_p5` (12) | 5 |

87 theorems, 44 Rust tests, 25 statement mutations; every mutant was run and fails for the
stated reason (a hypothesis the proof uses, a constant changed, or a decided value changed).
A mutant that drops a hypothesis shows that the proof uses the term; the Rust controls below
show that the statement fails without it.

### Gauss-sum norm (DER-11501, new)

Route, all in core Lean: expand `G · G⁻` into `Σ_y Σ_x z^(c x − c y)`, shift the inner sum by
`y` (`shift_invariant`), exchange the sums (`sum_comm`), then `row_orth` kills every nonzero
shift and `row_diag` leaves `p` ones at shift 0 (`sum_first`).

Example (the Lean fixture): `Z/7`, `z = 2` of order 3, `c(d) = d² + d`:
`G = 2⁰ + 2² + 2⁰ = 1 + 4 + 1 = 6` (exponents mod 3), `G⁻ = 1 + 2 + 1 = 4`, `G · G⁻ = 24 = 3 (mod 7)`.

Controls (Rust, one per term):

| Term dropped | Instance | `G · G⁻` |
|---|---|---|
| `p ∤ α` | `α = 0, β = 0` | `p²` |
| `p ∤ α` | `α = 0, β = 1` | `0` |
| `p` odd | `p = 2`, `G = 1 + z = 0` | `0` |
| `p` prime | `N = 9, α = 3`, `G = 3 + 6 z³` | `27` |

Checked in Rust for every odd prime to 31, every `α ≢ 0`, every `β`. The sign law
`g_p² = (−1)^((p−1)/2) p` (`g_p = Σ_x z^(x²)`) is checked to 31 only and is not in Lean.

### Evidence scope

- **Lean, for all sizes on the terms:** `row_orth`, `row_diag`, `plane_wave`, `gauss_norm`,
  `realign_iff`, `mode_period`, `all_modes_period`, `least_period`, the wave theorems,
  `forced_denominator`, `least_units`, `attained`, the relabelling theorems, `rep_mixed`,
  `not_rep`, `conjugated_not_rep`.
- **Lean, decided on finite instances:** the cycle patterns (`p = 3, 5, 7`), the root-order
  censuses (`N = 2` to `M = 16`, `N = 3` to 12, `N = 5` to 6, `N = 4` to 8), the `p = 5`
  histograms.
- **Rust only, at stated sizes:** the converse census (`p = 3, 5, 7`: 18, 100, 294 keepers,
  all quadratic), the plane-wave law as count vectors (to `p = 11`), the norm to 31, the root
  order to `M = 30`, `N = 7`, the ħ census (`N ≤ 8`, `M ≤ 24`), the complete `p = 5`
  place-dependent census (144 dephased tables, 90,000 profiles, 480 accepted), the `p = 7`
  repeated-squaring control.
- **Cited, not checked:** mass keeping forces a quadratic cost at every odd prime (planar
  functions: Gluck 1990, Rónyai and Szőnyi 1989, Hiramine 1989; Theorem 2.2 of Minami and
  Nakagawa 2008).

## What stays owed

- **OWE-9500**: the converse of DER-11500 for every odd prime (the cited planar-function theorem).
- **OWE-9501**: the root order for every modulus `M`, not only the tested bounds.
- **OWE-9502** (milestone 5.3): place-dependent kernels that keep mass and self-compose beyond
  `p = 5`, with the equivalence fixed and the class of all iterates stated.
- **OWE-3123** stays open: DER-11501 covers its prime-field norm; the prime-power fields and
  the sign law for every `p` remain.
- IMG-03 (the conjugate pairing), OWE-118 (amplitudes add), OWE-120 (the limit).

No novelty is claimed: these are known results recovered on our terms.
