# DER-15033 · Exact Finite Positive — Random 2D Order on Uniform `S_N × S_N` (Boost Rank Invariance, Relabelling Invariance, Exact Mean `N(N - 1)/4`, and Exact Variance `N(N - 1)(2 N + 5) / 72`)

Test 2 (`H_lorentz`, part 4 — exact finite positive) of the Hypothesis `H` reconstruction on `S0_lean_core_host` (zero new `terms_catalog` keys).

## 1. Record

- **Lean 4.33.0 core module:** [`fm/lean/Math/WitnessedDifference/LorentzSprinklingObstruction.lean`](../../../fm/lean/Math/WitnessedDifference/LorentzSprinklingObstruction.lean) (`WitnessedDifference.LorentzSprinklingObstruction`).
- **Primary theorems:**
  - `boost_preserves_rank_pairs` (explicit `(t, x)` coordinates) & `nullRescale_preserves_rank_pairs` (explicit `(u, v)` coordinates)
  - `relabel_bijection_preserves_relCount_and_dist`
  - `perm_pair_comparability_half`
  - `random2d_expected_relCount_and_frac`
  - `random2d_exact_variance`
- **Lean `#print axioms` scope:** `{propext, Quot.sound}` only (zero Mathlib, zero `sorry`, zero `Classical.choice`, zero `native_decide`).
- **Executable finite replay:** [`code/rust/math/information_theory/information/lorentz_sprinkling_obstruction.rs`](../../../code/rust/math/information_theory/information/lorentz_sprinkling_obstruction.rs) (`enumerate_random_2d_order`, `rank_pair_of_events`, `audit_no_tie_grid_to_rank_fibres`) and [`code/rust/checks/checks_g07/tests/test_lorentz_sprinkling_obstruction.rs`](../../../code/rust/checks/checks_g07/tests/test_lorentz_sprinkling_obstruction.rs) (`der15033_random_2d_order_exhaustive_sn_enumeration_n2_to_n5`, `killed_semantic_mutations_and_typed_refusals`).
- **Statement mutations:** `M07_der15033_expected_mean_claims_biased` and `M08_der15033_variance_drops_overlap_term` in [`code/rust/checks/checks_g09/tests/test_lorentz_sprinkling_obstruction_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_lorentz_sprinkling_obstruction_mutations.rs) (2 mutated source files rejected by the compiler under `OMEGA_TEST_LEAN_MUTATIONS=1`).
- **Executable finite no-tie grid-to-rank check:** `audit_no_tie_grid_to_rank_fibres` checks on `(A, B, N) in {(2,2,2), (3,3,2), (3,4,2), (3,3,3), (4,4,3)}` that restricting `(Fin A x Fin B)^N` to tuples with no repeated first or second coordinate partitions into equal fibres of exact size `C(A, N) * C(B, N)` over `S_N x S_N`, with discarded tie fraction `<= min(1, C(N, 2) * (1/A + 1/B))`; a general Lean proof remains proposed downstream development.
- **Terms (`holds_on`):** `S0_lean_core_host` (`OWE-01`), over the finite carrier `S_N × S_N` (`(N!)^2` equal-weight permutation pairs `(σ, τ)`).
- **Claim version:** `v1` (`E[C_N] = N(N - 1) / 4`, `E[R_N] = 1/2`, `Var(C_N) = N(N - 1)(2 N + 5) / 72`, and `Var(R_N) = (2 N + 5) / (18 N (N - 1))` certified identically in Lean core and exhaustive Rust `N = 2, 3, 4, 5`).
- **Layer:** exact finite combinatorial identities on `S_N × S_N` (pure integers and bijections on `Fin N`, zero floats), strictly separated from the stated continuum-diamond physical reading below.

## 2. Explicit Continuum-Reading Separation

The finite counting theorems certified in `LorentzSprinklingObstruction.lean` and `lorentz_sprinkling_obstruction.rs` operate strictly over the finite permutation-pair space `S_N × S_N` of cardinality `(N!)^2` with equal weights `(N!)^(-2)`.

Identifying uniform sprinkling of `N` events in a continuous null-aligned `(1+1)` causal diamond `[0, L] × [0, L]` with two independent uniform permutations `(σ, τ) ∈ S_N × S_N` requires a **continuous product measure** under which coordinate ties (`u_i = u_j` or `v_i = v_j` for `i ≠ j`) occur with measure zero. That continuum-measure identification is **NOT derived in Lean core**; it is explicitly registered here as a **stated physical reading on its declared terms**, kept strictly distinct from the finite counting theorems below.

## 3. Verified Finite Theorems (`N ≥ 2`) and Exhaustive `S_N × S_N` Enumeration (`N = 2..5`)

1. **Order-preserving boost invariance on rank pairs (`boost_preserves_rank_pairs`, `nullRescale_preserves_rank_pairs`):**
   - In explicit `(t, x)` coordinates, every normalized orthochronous boost `(a, b)` (`0 < doppler a b`) leaves `(rankU, rankV)` identically invariant on every configuration `pts : Fin N → Event`.
   - In explicit `(u, v)` coordinates, every positive rescaling `(u, v) ↦ (k u, v / k)` (`0 < k`) leaves `(nullRankFirst, nullRankSecond)` identically invariant.
2. **Point-relabelling invariance (`relabel_bijection_preserves_relCount_and_dist`):**
   - For every `π ∈ S_N`, `(σ, τ) ↦ (σ ∘ π, τ ∘ π)` is a bijection on `S_N × S_N` preserving `permRelCount` identically (`C_N(σ ∘ π, τ ∘ π) = C_N(σ, τ)`) and preserving the exact histogram count for every `c : Nat`.
3. **Exact pair comparability `1/2`, expected count `N(N - 1) / 4`, and zero grid bias (`perm_pair_comparability_half`, `random2d_expected_relCount_and_frac`):**
   - Via the swap involution `(σ, τ) ↦ (σ, τ ∘ swap_{ij})`, every distinct unordered pair `{i, j}` is comparable on exact `(N!)^2 / 2` pairs in `S_N × S_N`.
   - Summing over `pairsLt N` yields `E[C_N] = N(N - 1) / 4` and `E[R_N] = 1/2` identically for every `N ≥ 2` (zero finite-grid bias).
4. **Exact variance `Var(C_N) = N(N - 1)(2 N + 5) / 72` (`random2d_exact_variance`):**
   - Disjoint pairs `{i, j} ∩ {k, l} = ∅` are jointly comparable on exact `1/4` of `S_N × S_N`; single-overlap triples `{s, a}, {s, b}` are jointly comparable on exact `5/18` of `S_N × S_N` (via the 6 equal-size `S_3` relative-order buckets, giving single-overlap covariance `5/18 - 1/4 = 1/36`).
   - Summing diagonal (`N(N-1)/2`), single-overlap (`N(N-1)(N-2)`), and disjoint (`N(N-1)(N-2)(N-3)/4`) pair terms certifies:
     `Var(C_N) = N(N - 1)(2 N + 5) / 72` and `Var(R_N) = (2 N + 5) / (18 N (N - 1))`,
     matching the `M → ∞` continuum-grid limit of `DER-15032`.

| `N` | `N!` | `|S_N × S_N|` | Exhaustive `E[C_N]` | Exhaustive `E[R_N]` | Exhaustive `Var(C_N)` | Exhaustive `Var(R_N)` | All pairs exact `1/2` | Relabelling invariant |
|---:|---:|---:|---:|---:|---:|---:|:---:|:---:|
| `2` | `2` | `4` | `1/2` | `1/2` | `1/4` | `1/4` | yes | yes (`2/2` perms) |
| `3` | `6` | `36` | `3/2` | `1/2` | `11/12` | `11/108` | yes | yes (`6/6` perms) |
| `4` | `24` | `576` | `3` | `1/2` | `13/6` | `13/216` | yes | yes (`24/24` perms) |
| `5` | `120` | `14,400` | `5` | `1/2` | `25/6` | `1/24` | yes | yes (`6` checked perms) |

## 4. Claim Hygiene Summary

1. **What it supports:** inside Lean 4.33.0 core (`S0_lean_core_host`) and exhaustive Rust checks for `N = 2, 3, 4, 5`, positive boost rescalings preserve `(rankU, rankV)` identically, point relabellings act as distribution-preserving bijections on `S_N × S_N`, every distinct pair is comparable with exact weight `1/2` (`E[C_N] = N(N - 1)/4`, `E[R_N] = 1/2`), and the exact relation-count variance is `Var(C_N) = N(N - 1)(2 N + 5) / 72` (`Var(R_N) = (2 N + 5) / (18 N (N - 1))`).
2. **What it does not support:** constructing a continuous product measure or Poisson process on a continuous Lorentzian diamond inside Lean core (which remains a stated physical reading on its declared zero-tie continuous-measure terms), or extending 1+1D random 2D orders to higher spacetime dimensions `d ≥ 3` without separate higher-dimensional order models.
3. **The narrowest defensible claim:** on equal-weight finite permutation pairs `S_N × S_N` (`N ≥ 2`), boost rescaling preserves rank pairs identically, simultaneous relabelling preserves `C_N` and its distribution, `E[C_N] = N(N - 1) / 4`, `E[R_N] = 1/2`, and `Var(C_N) = N(N - 1)(2 N + 5) / 72`; linking `S_N × S_N` to continuous causal-diamond sprinkling is a separate stated physical reading on its declared terms.
4. **The next test needed:** integrate `DER-15030..15033` into the Wave-1 ledger commit alongside Gate 0, Test 1a, and Test 1b, and score `H_lorentz` cleanly distinguishing finite point-set boost closure (negative, `DER-15030..15031`), discrete grid sprinkling refinement (`DER-15032`), and exact finite permutation-pair invariance (`DER-15033`).
