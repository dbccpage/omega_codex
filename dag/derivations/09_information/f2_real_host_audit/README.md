> Moved: `CompatibilityProbe.lean` now lives at [fm/lean/WitnessedDifference/F2/CompatibilityProbe.lean](../../../../lean4/WitnessedDifference/F2/CompatibilityProbe.lean) (module `WitnessedDifference.F2.CompatibilityProbe`, a `WitnessedDifference` Lake root).

# F2 real-host compatibility audit

## Result and scope

**No compatible constructed real host was identified in the audited sources.**
The existing rational host passes the full F2 interface. The current core-only,
choice-free policy supports the ordered-field theorem already proved, but this
audit does not close its literal real-valued specialization.
`complete_f2_import: false`; `lggr_deletion_eligible: false`.

This is the bounded audit authorized after PR #165, based on Omega Codex commit
`e544387c25cf564fef1b05a44a2f4941bca15b88`. It supplies a checked adapter
specification, not a new real-number library. The two Lean files here are scoped
audit fixtures run explicitly, not new DER nodes or default Lake roots.
The registered theorem census and historical evidence remain unchanged.

Before commit, main advanced to `ca22edd199c39ca67c115de2c6784e44e8b9b8ec`
with the OWE-200 choice-separation record. This audit includes that main revision;
F2 sources were unchanged and DAG/Atlas checks passed again. The source manifest
records the integrated DAG hash and unchanged primary source hashes.

## Source and search boundary

- LGGR I section 7.1 and claim F2, archived at source revision
  `5a132051a6ca5f44eed0d3e72c964d524b04208f`: the product derivative for
  `S=C(1-D)` and the necessary interior optimum equation. The archived
  `06_activation_density.lean` supplies an integer algebraic baseline, not a
  real host. See [the prior source comparison](../f2_local_calculus.md).
- Current `lean4/WitnessedDifference/{ConstructiveOrderedField,
  ConstructiveRationalHost,LocalCalculus,ActivationScore}.lean`, with the rational
  carrier in `FiniteHermitianization.lean`.
- Current `lean4/FiniteToContinuum`, particularly `EnclosureAlgebra.lean` and
  `DyadicDualThreads.lean`; pinned Lean 4.33.0 `Init` and `Std` sources; and the
  repository's empty Lake dependency manifest.
- Archived LGGR V `observer_visibility.lean`, `lean-toolchain`,
  `lake-manifest.json`, and `manifest.json`, inspected as references only.
  This archive is pinned here by its bytes at the audit base, not asserted to
  share LGGR I's upstream revision.

Search filename terms `real|rational|enclos|continu|cauchy|dedekind` under `lean4`
and the pinned core source. Search declaration terms
`(def|abbrev|structure|inductive|opaque) (Real|Cauchy|Dedekind)` and `namespace Real`
under `lean4`, `Init`, and `Std`, then inspect the surrounding sources.
The LGGR archive was also searched for real constructions/imports. This is a
bounded audit result, not a proof that no differently named or external
construction can exist. No external dependency was fetched or legacy project built.

The [source hashes](evidence/sources.json) bind the inspected primary files and fixtures;
the [validation record](evidence/validation.json) records actual checks.

Provenance clarification from [PR #171 review](pr171_review.md): the original
validation record's phrase "all other inputs match the initial audit base"
applies to reused source files only. `CompatibilityProbe.lean` and
`../../../../lean4/DerivationSources/N09Information/F2RealHostAudit/RejectedHosts.lean` were newly authored in this audit; their hashes bind the PR
versions, not files present at the initial base. The original record is preserved.

## Candidate assessment

| Candidate | Observed result | Remaining mismatch |
| --- | --- | --- |
| Omega quotient rationals `Q` | All required instances elaborate; coordinate adapter is inhabited | Exact rationals, not a constructed real carrier |
| Pinned Lean rational arithmetic | Core supplies rational arithmetic/field support | No real completion supplied |
| Integer enclosure algebra | Scaled integer bounds and particular error identities | No completed scalar carrier, field instance or real derivative |
| Dyadic threads | Compatible finite-level indices; explicit completion/selection limits in source | No ordered real field; cannot identify threads with reals |
| `Float`, `Int` in F2's imports | `Field` synthesis rejected by checked negative probes | No supplied exact ordered-field implementation on those operations |
| `Real` in F2's imports | Unknown identifier, checked by expected-error probe | No real host in this import closure |
| Archived LGGR V real analysis | `import Mathlib`; Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`, Lean 4.35.0 | Different toolchain/dependency policy; archived axiom report includes `Classical.choice`; F2 compatibility not compiled or audited there |

The archive shows earlier use of an external real-analysis host, not a compatible
host in this checkout. Its axiom report is historical, not a fresh claim about
every possible Mathlib-based F2 proof.

## Exact host obligations

The scalar interface requires `Lean.Grind.Field R`, `LE R`, `LT R`,
`Std.LawfulOrderLT R`, `Std.IsLinearOrder R`, `Lean.Grind.OrderedRing R`, and
`DecidableLE R`, with coherent operations and order.

1. **Carrier identification:** exhibit the intended real carrier and its
   representation/identification theorem. The field interface also admits
   rationals; naming a type `Real` is insufficient. Completeness and
   Archimedeanness are not F2 hypotheses, but identification with the usual
   reals needs its own justification.
2. **Algebra/order:** provide the exact core instances, not merely similarly
   named classes in another library. `Field` includes total inverse with
   `inv_zero`, cancellation for nonzero elements, integer powers and ring laws.
   `OrderedRing` requires order-compatible operations and `0 < 1`.
3. **Decision policy:** `mag` and `meet` branch on `DecidableLE`. A constructive
   real construction cannot simply be assumed to provide this interface.
   A classical decision instance is not an algorithm for comparing arbitrary
   reals; report its axiom dependencies. Removing `DecidableLE` alone does not
   resolve total inverse or nonzero-versus-apartness obligations.
4. **Derivative compatibility:** equate the native derivative with F2's full,
   two-sided, punctured epsilon-delta difference quotient on the same operations.
   For a native norm prove agreement with `mag`; for a filter derivative prove
   filter/epsilon-delta equivalence. Finite rational samples cannot discharge
   these universally quantified obligations.
5. **Maximum/domain compatibility:** native relative local maxima must use
   exactly `[0,1]` and a positive radius. F2 needs `0<a<1`. Functions here are
   field-total; interval-subtype or partial functions need a local extension/
   agreement result and derivative compatibility at interior points. No extension
   is silently assumed.

## Checked minimal adapter

[CompatibilityProbe.lean](../../../../lean4/WitnessedDifference/F2/CompatibilityProbe.lean) checks five statements:

- `point_iff_increment`: the nearby-point derivative over `x != a` is equivalent
  to `HasDerivAt` over nonzero `h`, using `x=a+h` and `h=x-a`. Positive
  epsilon/delta and both signs are preserved.
- `max_iff_increment`: `UnitLocalMax` is equivalent to the increment form with
  `0 <= a+h <= 1`; unlike the derivative, the maximum includes `h=0`.
- `native_product_rule`: given `Adapter ND NM` and native derivatives
  `ND C a c`, `ND D a d`, obtain `ND (score C D) a (slope C D a c d)`.
- `native_interior_condition`: with that adapter, those derivatives, a native
  relative local maximum, and `0<a<1`, obtain `c*(1-D a)=C a*d`.
- `coordinateAdapter`: the coordinate equivalences inhabit the adapter.
  Instance examples instantiate it on the existing `Q`.

`Adapter` explicitly assumes equivalences for the native derivative and relative
maximum on the **same** carrier and operations. These are obligations a future
host must prove, not evidence that a real host has met them. The coordinate
example has no native real topology or real host.

Actual axiom dependencies: `point_iff_increment` and `coordinateAdapter` use
`propext`; `max_iff_increment` uses none; both conditional native results use
`propext, Quot.sound`. No `Classical.choice`, `sorryAx`, or new axiom is admitted.
[RejectedHosts.lean](../../../../lean4/DerivationSources/N09Information/F2RealHostAudit/RejectedHosts.lean) checks three expected elaboration errors.

## Reproduction and validation

From the repository root, using the existing offline cache:

```powershell
lake build
lake build WitnessedDifference.F2.CompatibilityProbe
lake env lean fm/lean/ProofChecks/DerivationSources/N09Information/F2RealHostAudit/RejectedHosts.lean
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.LocalCalculus --verify-receipt
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.ActivationScore --verify-receipt
$env:OMEGA_TEST_LEAN_MUTATIONS='1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_f2_calculus -- --test-threads=1
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin validate_derivation_dag
cargo run --offline --manifest-path tools/atlas_receipts/Cargo.toml -- --root . --check
```

On restricted Windows hosts use writable `TEMP`/`TMP` under `.lake/`, and reuse
the shared warm Cargo target. F2's Lean gate must be enabled: an ordinary Rust
test exit alone is insufficient. Historical receipts are verified, not
regenerated. The scoped probes are not run by `lake build` alone. See
`evidence/validation.json` for counts, mutation controls and omitted checks.

## Remaining decision and stop boundary

Under the current policy this is **no-go for claiming a completed real-valued
F2 import**, and **go for retaining the generic ordered-field result**.
The next substantive choice would be a scoped external real-host audit under a
revised dependency/axiom policy, or a separately planned constructive analysis
interface/construction. Neither is implemented here. This audit supplies no
estimate that either route fits a week or 300 human hours.

OWE-46 defines `real_analysis_host_admission` for the smooth Noether tier, and
OWE-59 reuses it for real entropy. They are related host debts, not constructed
hosts; F2 closure would not automatically discharge either. Optimum existence,
sufficiency, uniqueness, F3/single crossing and empirical identification of C,D
remain separate. No compiler/hardware work is resumed.

## Subsequent interval-domain slice

The separately authorized [interval-domain implementation](../f2_interval_domain/README.md)
addresses obligation 5 over the existing scalar interface: domain derivatives
of subtype curves agree with arbitrary extensions at interior points, and F2
transports to those curves. The real-carrier, order and native-topology obligations
above remain open. The historical audit fixtures and records are unchanged.
