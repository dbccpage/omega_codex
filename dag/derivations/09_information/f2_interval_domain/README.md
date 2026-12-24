> Moved: `IntervalDomain.lean` now lives at [fm/lean/Math/WitnessedDifference/F2/IntervalDomain.lean](../../../../fm/lean/Math/WitnessedDifference/F2/IntervalDomain.lean) (module `WitnessedDifference.F2.IntervalDomain`, a `WitnessedDifference` Lake root).

# F2 interval-domain slice

This slice removes the requirement that the **curves** be supplied on the entire
field: they may now be functions on the closed unit interval. At an interior
point, their derivatives and F2's necessary maximum condition are independent
of every value assigned outside that interval. The **scalar host** is still a
supplied decidably linearly ordered field. No constructed real host is supplied;
`complete_f2_import: false` and `lggr_deletion_eligible: false` remain literal.

## Sources, scope and dependencies

The source question is LGGR I section 7.1 at archived upstream revision
`5a132051a6ca5f44eed0d3e72c964d524b04208f`: capability and defect curves on
`[0,1]`, the product derivative, and a necessary interior optimum equation.
Omega base: `fd8ce2aa37ef211c7d6059a1844ea56b4ba53521` (merged PR #171).
That [host audit](../f2_real_host_audit/README.md) identified interval-domain
compatibility as obligation 5. Its coordinate proof informs the change of
variables below; this module imports `WitnessedDifference.ActivationScore` and
reuses DER-9125/9126, without changing their definitions or historical receipts.

The new [Lean module](../../../../fm/lean/Math/WitnessedDifference/F2/IntervalDomain.lean) is a scoped implementation, not a new
registered DER node or default Lake root. The required slice command below
explicitly compiles it and checks its receipt. The existing DAG's
580 nodes, 372 registered modules and 10,048 registered theorems do not include
these 24 new scoped theorems. Graph promotion remains separate; the checked
statements here must not be silently counted as already registered claims.

[sources.json](sources.json) binds the new Lean/Rust files, exact comparison
fixture, axiom output, existing F2 proof receipts, transitive repository Lean
imports and pinned toolchain. The archive is a read-only source. The
[validation record](validation.json) reports actual results and omissions.

## Assumptions and exact statements

The scalar assumptions are unchanged: `Lean.Grind.Field R`, `LE R`, `LT R`,
`Std.LawfulOrderLT R`, `Std.IsLinearOrder R`, `Lean.Grind.OrderedRing R`, and
`DecidableLE R`, with their coherent operations. No completeness, real topology,
monotonicity or empirical interpretation is assumed.

- `UnitPoint R = {x : R // 0 <= x and x <= 1}`. Curves are genuine functions
  `UnitPoint R -> R`, with no outside inputs in their type.
- `HasUnitDerivAt f a v` means: for every positive epsilon there is a positive
  delta such that every **interval point** `x` unequal to `a`, with
  `|x-a| < delta`, has `|(f(x)-f(a))/(x-a)-v| < epsilon`. At endpoints this is
  relative differentiation, not a two-sided full-field derivative.
- `UnitMax f a` is a local maximum relative to the interval with a positive
  radius, including `a` itself. `Extends g f` means exact agreement at every
  interval point; no property is required of `g` elsewhere.
- `extend f` uses the curve value inside the interval and zero outside.
  Decidable interval membership constructs this extension explicitly; no choice
  axiom or unspecified existence premise is used.

The key proved statements are:

1. `extend_agrees`: the concrete extension agrees everywhere on the interval.
2. `restrict_derivative`: any agreeing full-field derivative restricts to a
   domain derivative, including at endpoints.
3. `derivative_iff_extension`: if `0 < a < 1`, a domain derivative at `a` is
   equivalent to the full-field derivative of **any** agreeing extension.
   The radius is shrunk below both distances to the endpoints.
4. `extension_independent`: at an interior point, any two agreeing extensions
   have equivalent derivative statements for the same derivative value.
5. `max_iff_extension`: interval maxima equal relative `[0,1]` maxima of any
   agreeing extension. This equivalence needs no interiority assumption.
6. `activation_derivative` and `activation_interior_condition`: for interval
   curves `C,D`, supplied domain derivatives `c,d`, and `0<a<1`, the score
   `S(x)=C(x)*(1-D(x))` has domain derivative `c*(1-D(a))-C(a)*d`.
   If `a` is a relative local maximum of `S`, then `c*(1-D(a))=C(a)*d`.

The product-rule theorem in this slice is deliberately scoped to interior
points, because it uses the extension bridge; no endpoint product-rule claim
is needed for F2. All 24 theorem dependencies are in [axioms.txt](axioms.txt):
only `propext` and `Quot.sound`, or fewer. The full axiom output is regenerated
and compared on every enabled proof-receipt test; no `sorryAx`,
`Classical.choice`, new axiom, or external Lean package is introduced.

## Positive and negative controls

The existing rational field `Q` inhabits the interface. `C(x)=D(x)=x` on the
interval has score `x(1-x)`, maximum at `1/2`, derivative zero and the F2 balance
equation, now through the subtype interface.

The domain-restricted stationary quadratic minimum still is not a local maximum;
the cusp still has a local maximum and no domain derivative. At the upper
endpoint, the identity curve has a relative maximum and derivative 1, so the
necessary stationarity conclusion needs interiority.

`boundary_extension_counterexample` proves that the full-field functions `x`
and `|x|` both extend the same identity curve on `[0,1]`, yet `x` has derivative
1 at zero and `|x|` has no two-sided derivative there. The two extensions differ
at `-1`. Thus extending the interior equivalence to endpoints would be false.

## Executable checks

The new Rust test target has five tests. Three execute Lean and are visibly
ignored by default; the required slice command enables all five. It prebuilds the
existing ActivationScore target, compiles this scoped module, and checks all
24 named theorem dependency reports against the source-bound receipt.

Eight definition/statement mutants cover puncture removal, zero-radius
admission, a wrong interval, each admitted boundary, a wrong product sign,
discarded inside curve values and a differentiable cusp. The original must
compile first; a timeout is inconclusive and fails the check. Rejected edits
are evidence that the specified mutants do not elaborate, not a completeness
claim about mutation testing. The explicit counterexample theorems above carry
the mathematical hypothesis boundaries.

An independent checked-integer fraction implementation in Rust supplies 40
ordered rows: five domain points and eight positive/negative nonzero increments.
It compares actual Lean `extend`, subtype score, magnitude, a capability curve
with nonzero values at both endpoints, and difference
quotient evaluations, including steps that cross the endpoints. Within the
interior radius it checks extension agreement; outside it records differences
without pretending a derivative limit has been proved by samples.
The [oracle suffix](../../../../lean4/DerivationSources/N09Information/F2IntervalDomain/OracleSuffix.lean) is appended to the actual module by the
test, so it evaluates these definitions rather than a copy. Fifteen corrupted
fields and four coverage/order corruptions must all be rejected. The 40-row
[fixture](comparison.tsv) is checked, never rewritten by normal tests.

Run from the repository root with the existing offline cache:

```powershell
lake build
cargo build --offline --locked --manifest-path code/rust/Cargo.toml --workspace
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_f2_interval_domain -- --include-ignored --test-threads=1
$env:OMEGA_TEST_LEAN_MUTATIONS='1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_f2_calculus -- --test-threads=1
```

For a proof-only elaboration, use
`lake build WitnessedDifference.F2.IntervalDomain`.
This alone does not check the receipt or execute the Rust oracle. Use writable
`TEMP`/`TMP` under `.lake/` on restricted Windows hosts. The CONTRIBUTING gates
also apply. The new command is explicit, not automatically selected by the shared
`ci/gates.toml` catalog: changing that catalog would require migrating unrelated
product receipts. No physical device is used. Full results are in `validation.json`.

## Remaining gaps and stop boundary

The interval-domain obligation is discharged for the stated ordered-field
interface. F2's real-valued specialization still needs an identified real
carrier, compatible scalar operations/order and native derivative/norm/topology
correspondence. No constructive-real or Mathlib policy choice is made here.
Default-library/DAG registration of this scoped module is not performed.
Optimum existence, sufficiency, uniqueness, F3/single crossing and empirical
identification of C,D remain separate. Compiler/hardware development stays
stopped. The next mathematical slice is not started by this implementation.
