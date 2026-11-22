# F2 original helper: Rust compatibility and exact source values

The derivative and necessary interior condition remain the existing
[DER-9126 proofs](f2_local_calculus.md). This supplement ports the source helper
and its original two-case test. It adds no mathematical theorem and does not
close the literal real-valued host/derivative gap.

## Preserved source contract

The source is LGGR revision 5a132051a6ca5f44eed0d3e72c964d524b04208f,
archived in the Volume I package. The helper is epk_core.py lines 994–1007;
its test is code/tests/test_epk_core.py lines 548–555. The
[custody manifest](der_9126/helper_port/source_custody.json) binds their full
bytes, the preserved Lean leaf, the new Rust and oracle, and the existing proofs.

The [Rust port](../../../code/rust/checks/checks_g09/src/activation_foc.rs)
preserves scalar binary64 argument order: defect, capability derivative,
defect derivative, capability, then optional tolerance. Its default is 1e-4.
It computes the two products separately, subtracts, takes absolute value, and
uses a strict less-than comparison. It is placed in the repository check crate,
leaving the exact mathematical kernel unchanged.

The original calls use D=0.2, C=0.8, Cprime=0.5, and
Dprime=0.5*(1-0.2)/0.8. That gives true; substituting Dprime=10 gives false.
The exact rational counterparts, evaluated through the existing ActivationScore
definitions, give S=16/25, marginal 0, and marginal -38/5.
These are substitutions of supplied scalar values into the score and slope
expressions; the helper does not establish differentiability.

This is a tolerance decision. Nonzero residuals can pass. Equality with either
tolerance boundary fails. Zero or negative tolerance rejects even exact balance;
NaN also compares false. A finite residual can pass an infinite tolerance.
Inputs are not silently restricted to [0,1]. These behaviors are retained from
the source rather than replaced by a new admission policy. The scope is the
declared scalar binary64 call pattern, not arbitrary Python objects or arrays.

## Independent executable comparison

The [729-row table](der_9126/helper_port/comparison.tsv) is generated
reconstruction evidence, not a table published in the paper. Its
[case specification](der_9126/helper_port/case_specification.json) contains:

- 14 named cases: the two original calls, adjacent floating-point values around
  both tolerance boundaries, zero/negative/infinite tolerances, overflow
  cancellation and a case that distinguishes separate rounding from fused
  multiply-add.
- 90 replacements: each of five parameter positions with 18 declared bit
  patterns, including signed zeros, subnormals, extreme finite values,
  infinities, quiet/signaling NaNs and ordinary values.
- 625 grid cases with each of D, Cprime, Dprime and C drawn from
  {-1, 0, 1/2, 1, 2}, at the default tolerance.

The [Lean oracle](../../../lean4/DerivationSources/09_information/der_9126/helper_port/HelperOracle.lean) evaluates the Boolean
decision using Lean core Float.Model software binary64 operations. It does
not use the native Float arithmetic externs. It separately evaluates the
three rational source values through ActivationScore. Exact row identities,
order, input bits, coverage, verdicts and final newline are checked. NaN
payload preservation is not claimed.

The [five Rust tests](../../../code/rust/checks/checks_g09/tests/test_activation_foc.rs)
run the oracle unconditionally. Fifteen corrupted tables are rejected. Eight
semantic alternatives have explicit counterexamples: non-strict comparison,
missing absolute value, wrong cost sign, omitted capability, fused arithmetic,
exact-equality-only behavior, an added finite-input guard and a changed
tolerance. These are bounded execution controls, not universal floating-point
correctness theorems. No archived Python process or legacy test suite is run.

## Replay and boundary

Run the dedicated test target with the pinned Lean toolchain on PATH:

    cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_activation_foc -- --test-threads=1

Normal replay never rewrites the committed fixture. The explicit initial-record
mode refuses to replace an existing fixture. Current results and preserved
failed attempts are in [validation](der_9126/helper_port/validation.json).

The generic epsilon-delta claims continue to rely on the existing Lean proofs
and their supplied ordered-field assumptions. This port closes the original
helper-fixture/check gap for scalar binary64 inputs. It does not provide a
real host, identify empirical C and D, or turn approximate balance into an
optimum certificate. Complete F2 import and LGGR deletion eligibility remain
false. The published paper, old receipts and comparison fixtures are unchanged.

The [integration custody record](der_9126/helper_port/p3_integration_source_custody.json)
binds the active test and its shared module exports alongside the original inputs.
The earlier custody record binds the original helper run.
