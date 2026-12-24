> Moved: `FundamentalCalculus.lean` now lives at [fm/lean/Math/WitnessedDifference/F2/FundamentalCalculus.lean](../../../../fm/lean/Math/WitnessedDifference/F2/FundamentalCalculus.lean) (module `WitnessedDifference.F2.FundamentalCalculus`, a `WitnessedDifference` Lake root).

# F2: a conditional fundamental theorem of calculus

This slice connects the existing interval derivative to accumulation of local
linear predictions. It proves both FTC directions under explicit quantitative
regularity and supplied completion/partition data. It also proves the finite
identities and error estimates without completeness. It does not construct a
real host or complete the original real-valued F2 import.

## Source and reconstruction

Construction base: `bc63c8707b54d93cf05c54ca6444547be3dc56e3` (merged PR #184).
Integrated base: `763ced20af01ada5e7c3a9604e3a8d52e731e46f` (through PR #175).
All pre-existing inputs in the FTC source manifest are byte-identical across
these bases. The rebase preserves the newly merged F2/F3 work and its evidence.
The F2 source question remains LGGR I section 7.1, archived upstream revision
`5a132051a6ca5f44eed0d3e72c964d524b04208f`. That source concerns capability and
defect curves, their score `C(x)(1-D(x))`, and a necessary interior optimum
condition. FTC is a new supporting reconstruction, not a claim that the archive
already contained these proofs.

The formal import is the unchanged [interval-domain module](../../../../fm/lean/Math/WitnessedDifference/F2/IntervalDomain.lean)
(DER-9127), using DER-9125/9126 and the existing ordered-field interface.
The finite path sums in
[PathAction](../../../../fm/lean/Math/WitnessedDifference/PathAction.lean) (DER-343)
and exact-coboundary identity in
[DiscreteGaussBonnet](../../../../fm/lean/Math/WitnessedDifference/DiscreteGaussBonnet.lean)
(DER-53) inform the construction. They are comparison sources, not formal
imports: this slice derives the required scalar identities directly in the
existing field interface. No legacy files or evidence are changed.

[sources.json](sources.json) binds the raw bytes of the proofs, oracle, Rust
checker, recorded outputs, transitive repository Lean imports, pinned toolchain and
comparison sources. No new DER node or default Lake root is registered. The
registered census was 594 nodes, 376 modules and 10,107 theorems at the
recorded integration base. The 70 scoped theorems below are additional and
are explicitly checked by their own target. That run observed 777 Rust
source files, including its one new test target, alongside the earlier
776-file tripartite audit snapshot. The scoped replay leaves that snapshot
and its regression expectations in place.

## Assumptions and symbols

The carrier `R` has the same supplied coherent `Lean.Grind.Field`, order,
`Std.IsLinearOrder`, `Std.LawfulOrderLT`, `Lean.Grind.OrderedRing`, and
`DecidableLE` instances as the previous F2 slices. Curves have domain
`UnitPoint R = {x : R // 0 <= x and x <= 1}`. Magnitude is the existing `mag`.

For endpoints `x,y` and a proposed slope `g`, write

```text
ΔF(x,y) = F(y) - F(x)                  increment
ℓg(x,y) = g(x)(y-x)                    frozen local linear prediction
r(x,y)  = ΔF(x,y) - ℓg(x,y)            remainder
dA(x,y,z) = A(x,y)+A(y,z)-A(x,z)       defect of additivity
Sg(P) = Σ ℓg(x_i,x_{i+1})             left-endpoint sum
mesh(P) = max_i (x_{i+1}-x_i)          zero for an empty partition
```

A `Partition a b` is a finite strictly increasing path, including the empty
path when `a=b`. A `Modulus` supplies a nonnegative, monotone function `ω` on
nonnegative arguments, with an explicit epsilon/delta smallness proposition at
zero. No rate or Lipschitz constant is silently assumed.

- `Variation g ω`: `|g(y)-g(x)| <= ω(|y-x|)` for every pair of interval points.
- `LinearControl F g ω`: `|r(x,y)| <= |y-x| ω(|y-x|)` for every such pair,
  including reversed endpoints. This uniform hypothesis is stronger than
  merely supplying a pointwise derivative. The reverse FTC in this slice is
  stated with this hypothesis, not with arbitrary differentiability alone.
- `Completion R`: a supplied operation that returns a limit **with a proof of
  convergence** for every supplied Cauchy sequence. The operation and its law
  are inputs; they are not postulated as a new Lean axiom or constructed here.
- `Schedule a b`: a supplied sequence of finite partitions eventually fine at
  every positive radius. `MeshFamily R` supplies one for every ordered pair.
  No Archimedean assumption or construction of these schedules is hidden.

The finite theorems do not need `Completion`, `Schedule` or `MeshFamily`.
Limit construction uses completion and a schedule; the primitive on the whole
interval uses a mesh family. Decidable total order is inherited from F2 and
remains an obligation for any proposed constructive-real host.

## Proved result

The exact statements are in [theorem_types.txt](theorem_types.txt).

1. `increment_flat` proves `d(ΔF)=0` for **every** function, including a
   quadratic. `linear_defect` proves
   `dℓg(x,y,z)=(g(y)-g(x))(z-y)`, and the remainder defect cancels it.
   Changing slope belongs to the local linear model's defect; it is not
   nonzero curvature of an exact coboundary. This defect is not itself a
   geometric or physical curvature claim.
2. `finite_ftc` proves `F(b)-F(a)=Sg(P)+Σr`. `finite_mesh_error` proves
   `|F(b)-F(a)-Sg(P)| <= (b-a) ω(mesh(P))` from `LinearControl`.
   These include empty paths and nonuniform partitions.
3. `common_refinement` proves existence by recursively splitting the two
   finite paths; it does not assume an abstract refinement oracle.
   `refinement_error` and `partition_comparison` prove, from `Variation`,
   the bounds `(b-a)ω(d)` for a refinement of a `d`-fine partition and
   `(b-a)(ω(d)+ω(e))` between two fine partitions.
4. `sums_cauchy` proves convergence readiness from those bounds.
   `accumulation` actually calls the supplied completion on these sums.
   `accumulation_limit` quantifies over **all** sufficiently fine partitions,
   not just the chosen schedule. `accumulation_independent` proves equality
   for different schedules, moduli and certified completion operations.
   `accumulation_additive` derives interval additivity from the limit proof.
5. `differentiate_accumulation` proves that the primitive
   `A(x)=I_g(0,x)` has interval derivative `g(x)` under `Variation`.
   `interior_extension_derivative` connects it to the existing full-field
   derivative at interior points. At endpoints only the interval-relative
   derivative is claimed. `primitive_difference` gives signed accumulation
   for either endpoint order.
6. `integrate_derivative` proves `I_g(a,b)=F(b)-F(a)` under the stated controls.
   `controlled_variation` derives variation with modulus `2ω` from the
   two-sided `LinearControl`; `ftc_local_linear` therefore proves both
   `F'=g` and endpoint recovery from that control without a separate
   variation premise.

All 70 theorem dependency reports are in [axioms.txt](axioms.txt), replayed
against the compiled source. Only `propext` and `Quot.sound`, or fewer, are
allowed. There is no `Classical.choice`, `sorryAx`, new axiom or external Lean
package. Hypotheses such as completion remain visible in theorem types;
an axiom audit does not discharge them.

## Examples and checks

Affine functions have zero remainder. For `F=x²` and the centered bowl,
`r=(y-x)²`; for the F2 score `F=x(1-x)`, `r=-(y-x)²`. All three have uniform
control `ω(t)=t`. The peak and bowl both have zero slope at the midpoint,
but their remainders have opposite signs. Stationarity alone still does not
imply a maximum.

The jump density is `+1` left of `1/2` and `-1` at and right of it. Its cusp
primitive is `-|x-1/2|`. An aligned finite partition gives the exact endpoint
sum, while a coarse partition does not. The one-sided secants are `+1` and
`-1`; `jump_no_derivative` and `jump_no_vanishing_control` prove failure at
the midpoint. A positive constant error allowance is not a vanishing modulus.
Neither a passing finite sum nor a bounded first-order remainder supplies the
missing regularity. We do not claim the jump density is nonintegrable.

The [Rust target](../../../../code/rust/checks/checks_g09/tests/test_f2_fundamental_calculus.rs)
has five tests, three explicitly ignored by default because they execute Lean.
The required command enables them. It builds ActivationScore, freshly compiles
the scoped interval dependency, and uses the pinned Lean 4.33.0 toolchain.

The independent checked-i128 rational implementation checks 787 rows against
the actual Lean definitions via [OracleSuffix.lean](../../../../lean4/DerivationSources/N09Information/F2FundamentalCalculus/OracleSuffix.lean):
340 partition/function cases, 125 signed endpoint cases, 50 defect cases,
and 272 shared-refinement cases. The 68 partitions include every subset of six
interior seventh-grid cuts, two nonuniform grids, a proper subinterval and an
empty path. The four smooth families satisfy vanishing bounds. The jump rows
use only the separately labeled bound `2(b-a)`, not a vanishing bound.
The finite oracle constructs and validates merged cuts; the general
`common_refinement` proof is checked by Lean, not extracted as an executable.

All 20 arithmetic/identity/order/coverage/fraction corruptions must be rejected.
Fifteen altered definitions, hypotheses and conclusions must fail elaboration
after the original compiles. A timeout or missing exit status fails the test
as inconclusive. These are specified rejected edits, not exhaustive adversarial
coverage; the actual counterexample theorems establish the mathematical limits.

```powershell
cargo build --offline --locked --manifest-path code/rust/Cargo.toml --workspace
lake build
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_f2_fundamental_calculus -- --include-ignored --test-threads=1
$env:OMEGA_TEST_LEAN_MUTATIONS='1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_f2_registration --test test_f2_interval_domain --test test_f2_calculus -- --include-ignored --test-threads=1
```

Use the existing shared Cargo target and writable `TEMP`/`TMP` on a constrained
Windows host. Tests set Lean to one worker. `lake build` alone does not check
this scoped module. The shared product-gate catalog remains unchanged; the
FTC command must be run explicitly. Normal tests compare committed receipts.
`OMEGA_F2_FTC_RECORD=1` intentionally records new oracle/type/axiom fixtures
after successful replay; it is not enabled for validation and does not refresh
the source manifest automatically. See [validation.json](validation.json) for
actual results, checked source hashes and limitations.

Recorded on the integrated base: all 17 enabled F2 tests and 247 graph
regressions passed, both registered F2 receipts verified, and the Rust workspace
build, 435-job Lake build, Fisher test compilation, DAG validation and Atlas
check passed. The 787 comparison rows agreed; all 15 source variants and 20
corrupted tables were rejected. This is a local, scoped verification, not a
full workspace test sweep or independent review.

## Remaining gaps and stop boundary

- A real carrier satisfying the existing decidable ordered-field interface,
  its native topology/norm/derivative bridge, a completion operation and a
  cofinal mesh family are still to be supplied or constructed. Rational
  execution validates finite formulas only; no rational completion is claimed.
- The general pointwise-differentiable/integrable FTC, weaker regularity,
  arbitrary tagged Riemann sums, unbounded domains and measure integration
  are outside this uniform local-control slice.
- Optimum existence, sufficiency, uniqueness, F3/single crossing and empirical
  identification of capability/defect curves remain separate. The merged F3
  work is not extended here. The separate numerical-helper gap was closed by
  PR #172 on main at `e3962845e92517c08adb6ddb4b5a05fd5d1d6632` while this
  slice was being checked; it is not counted as an FTC result or remaining gap.
- DAG/default-library registration and independent authored review of these
  new statements are not performed here. Existing historical registration
  audit limits are unchanged. `complete_f2_import` and
  `lggr_deletion_eligible` remain false.

Report this slice and its PR before any next slice. Compiler and hardware
development remain stopped.
