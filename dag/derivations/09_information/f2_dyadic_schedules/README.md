> Moved: `DyadicSchedules.lean` now lives at [fm/lean/Math/WitnessedDifference/F2/DyadicSchedules.lean](../../../../fm/lean/Math/WitnessedDifference/F2/DyadicSchedules.lean) (module `WitnessedDifference.F2.DyadicSchedules`, a `WitnessedDifference` Lake root).

# F2: cofinal dyadic schedules and quantitative rational convergence

This slice constructs explicit dyadic partition schedules on `[0,1]`, proves
their cut-point, cell-count, refinement, and mesh identities, establishes
generic cofinality under an explicit `Archimedean R` hypothesis without
completeness or `Classical.choice`, constructs a concrete `ArchimedeanSelector Q`
and `MeshFamily Q` on the repository's rational carrier, and derives quantitative
dyadic error bounds and rational sequence convergence without claiming or
constructing Cauchy completion of `Q`.

## Source and reconstruction

- Base `main` commit: `6897e1c890f20d57ab2577ff92bbebae36cea1b4`.
- Archived F2 upstream source: LGGR Volume I section 7.1, revision
  `5a132051a6ca5f44eed0d3e72c964d524b04208f`.
- Formal imports:
  - [FundamentalCalculus.lean](../../../../fm/lean/Math/WitnessedDifference/F2/FundamentalCalculus.lean)
    for `Partition`, `Refines`, `Schedule`, `MeshFamily`, `Modulus`,
    `LinearControl`, `SeqLimit`, and `Completion`.
  - [DyadicPresentation.lean](../../../../lean4/WitnessedDifference/DyadicPresentation.lean)
    (`DER-362`) for `order` (`2^n`) and `order_positive`.

No pre-existing Lean, Rust, receipt, or manifest file is edited. The archived
LGGR I integer identities did not define dyadic partitions, cofinal schedules,
or Archimedean convergence; this module is a supporting FTC reconstruction.

## Assumptions, definitions, and Prop vs Type distinction

The carrier `R` carries the existing F2 interface
`[Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]`,
with unit-interval subtype `UnitPoint R = {x : R // 0 <= x ∧ x <= 1}`.

- `dyadicGrid a b n k = a + k * ((b - a) / order n)` gives the explicit grid
  values for `0 <= k <= 2^n`.
- `dyadicPartition a b hle n` iterates midpoint bisection (`bisect`) from the
  empty partition `.nil a` when `a.val = b.val` and from the single cell
  `.cons hab (.nil b)` when `a.val < b.val`.
- `orientedDyadicSum g x y n` evaluates the forward dyadic sum when `x <= y`
  and the negated reversed dyadic sum when `y < x`.
- `Archimedean R : Prop := ∀ x : R, ∃ n : Nat, x < (n : R)` is stated as an
  explicit `Prop` hypothesis whenever cofinality is proved generically. It is
  never smuggled into field instances.
- `ArchimedeanSelector R : Type u` packages a `Type`-valued witness selector
  `(x : R) → {n : Nat // x < (n : R)}`. `selector_archimedean` projects `Type`
  selector data to `Prop` existence while keeping the two levels distinct.
- On `Q`, `raw_ediv_invariant` proves that Euclidean integer division
  `a.num / a.den` is invariant across `RawRat.equiv`, yielding a direct,
  choice-free `ratArchimedeanSelector : ArchimedeanSelector Q`,
  `rat_archimedean : Archimedean Q`, and `ratMeshFamily : MeshFamily Q`.

## Proved results

Exact theorem signatures and axiom footprints for all 92 theorems are recorded
in [theorem_types.txt](theorem_types.txt) and [axioms.txt](axioms.txt) (using
only `propext` and `Quot.sound`, or no axioms; zero `Classical.choice` and zero
`sorryAx`):

1. **Grid & partition structure:** `dyadicGrid_zero`, `dyadicGrid_end`,
   `dyadicGrid_step`, `dyadicGrid_strictMono`, `dyadicGrid_inUnit`,
   `dyadicGrid_even`, `dyadicGrid_odd`, `dyadicPartition_self`,
   `dyadicPartition_size_eq` (`0` cells when `a = b`), `dyadicPartition_size_lt`
   (`2^n` cells when `a < b`), `dyadicPartition_cuts_lt` (exact match with the
   `2^n + 1` grid values), `dyadic_refines` (level `n + 1` refines level `n`),
   and `dyadic_mesh` (`mesh = (b - a) / 2^n` for all `a <= b`).
2. **Signed reversed-endpoint sums:** `orientedDyadicSum_self`,
   `orientedDyadicSum_forward`, `orientedDyadicSum_reverse`,
   `oriented_dyadic_error_bound`, and `oriented_dyadic_affine_exact`.
3. **Generic cofinality & sharpness:** `lt_order` (`n < 2^n`), `dyadic_step_lt`,
   `dyadic_cofinal`, `dyadicSchedule`, `dyadicMeshFamily`, and
   `fixed_partition_not_cofinal` (no fixed positive-length partition can form a
   cofinal schedule).
4. **Quantitative bounds & specializations:** `dyadic_error_bound`
   (`|F(b) - F(a) - S_g(P_n)| <= L * ω(L / 2^n)` where `L = b - a`),
   `dyadic_affine_exact`, `oriented_dyadic_affine_exact`, exact remainder
   identities `dyadic_square_remainder`, `dyadic_bowl_remainder`,
   `dyadic_peak_remainder` (`±L^2 / 2^n`), and their error bounds
   `dyadic_square_error_bound`, `dyadic_bowl_error_bound`, and
   `dyadic_peak_error_bound`.
5. **Rational schedule & convergence without completion:**
   `ratArchimedeanSelector`, `rat_archimedean`, `ratDyadicSchedule`,
   `ratDyadicSchedule_cofinal`, `ratMeshFamily`, `ratMeshFamily_cofinal`,
   `dyadic_converges_to_increment`, `oriented_dyadic_converges`,
   `rat_dyadic_converges`, `rat_oriented_dyadic_converges`, and
   `rat_peak_dyadic_converges` (`SeqLimit` to `F(b) - F(a)` over `Q` without
   assuming or constructing `Completion Q`).

## Independent executable checks

The Rust target
[test_f2_dyadic_schedules.rs](../../../../code/rust/checks/checks_g09/tests/test_f2_dyadic_schedules.rs)
verifies:

- Exact transitive source-closure membership and SHA-256 hashes across all 22
  entries in [sources.json](sources.json).
- Compilation, theorem-type census, and axiom audit of all 92 theorems.
- Rejection of 18 semantic one-edit Lean source mutations (including fixed-grid
  falsely called cofinal, wrong `a = b` cell count, wrong `a < b` cell count,
  bad midpoint, wrong denominator, dropped reversed-endpoint sign, missing or
  weakened Archimedean hypothesis, wrong oriented-affine sign, wrong rational
  schedule mesh bound, and off-by-one rational selector).
- Exact agreement across 741 rows in [comparison.tsv](comparison.tsv) against
  [OracleSuffix.lean](../../../../lean4/DerivationSources/N09Information/F2DyadicSchedules/OracleSuffix.lean) across dyadic levels `0..=6` (`1..64`
  cells), zero-length intervals, proper subintervals, signed endpoint reversals,
  nonuniform comparison partitions, and scaled rational Archimedean selector
  inputs, plus rejection of 22 table corruptions.

```bash
OMEGA_TEST_LEAN_MUTATIONS=1 cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_f2_dyadic_schedules -- --test-threads=1
```

## Remaining boundaries

- Constructing `ratMeshFamily : MeshFamily Q` discharges the cofinal schedule
  input on `Q`; this module neither assumes nor constructs `Completion Q` (background
  context: `Q` does not admit Cauchy completion for arbitrary rational Cauchy
  sequences, though this slice does not formalize an impossibility theorem for
  `Completion Q`), and does not identify a real-number host for F2.
- Closure of `LinearControl` for general activation-score curves `C(1 - D)` and
  arbitrary Horner polynomials is handled in the next slice (`f2_score_bounds`).
- `complete_f2_import` and `lggr_deletion_eligible` remain `false`.
