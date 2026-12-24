---
id: "DER-216"
code: "WDP-L1-DUAL-WITNESS-FORCED-SIGN-SLACKNESS"
lean_module: "WitnessedDifference.ForcedSignSlackness"
lean_theorems:
  - "term_nonneg"
  - "slack_nonneg"
  - "forced_sign"
  - "dual_mass_at_least_one"
  - "cross_nonneg"
  - "cauchy_gap_nonneg"
  - "trace_gap_identity"
rust_oracle: "code/rust/checks/checks_g09/tests/test_cross_nonneg.rs"
test_tiers:
  unit: "code/rust/checks/checks_g09/tests/test_cross_nonneg.rs"
  integration: "code/rust/checks/checks_g09/tests/test_cross_nonneg.rs"
  e2e: "code/rust/checks/checks_g09/tests/test_cross_nonneg.rs"
  mutation: "code/rust/checks/checks_g09/tests/test_forced_sign_slackness_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-216 · Integer determinant bound and forced-sign slackness

## §1. Mathematical Statement

The selected source is `cross_nonneg` in [archived Xi.lean](../../../atlas/archive/020_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/lean4/Xi.lean). For integers x, y, s, t, d with s ≥ 0, t ≥ 0 and d² ≤ st, the enlarged determinant is nonnegative.

$$ (x^2+s)(y^2+t)-(xy+d)^2 \ge 0. $$

The module also records complementary slackness for integer cochains and a supplied common denominator. The dual bound makes each listed slack term nonnegative. Zero slack forces the witness sign on nonzero residual entries. The mass bound assumes a nonzero listed residual entry. The trace identity assumes equal squared norms.

## §2. Formal Proof Correspondence

Expanding the determinant produces st − d² plus an additional quadratic term. For t > 0, multiplying the latter by t gives (xt − yd)² + y²(st − d²). Both summands are nonnegative, so the additional term is nonnegative. For t = 0 the determinant premise forces d = 0 and the additional term reduces to sy². Applying the determinant step inductively gives `cauchy_gap_nonneg` for cochains on a shared edge list.

The active `cross_nonneg` has the same hypotheses and conclusion as its archived counterpart. The [Codex Lean receipt](../integration/evidence/lean_receipts/wdp_forced_sign_slackness_verification.json) records `propext` and `Quot.sound` for this declaration. The archived report additionally lists `Classical.choice`. [Lean source](../../../fm/lean/Math/WitnessedDifference/ForcedSignSlackness.lean#L370)

## §3. Computational Complexity / Mechanics

The direct Rust check evaluates the stated determinant using exact i64 arithmetic on x, y, d in −4 to 4 and s, t in 0 to 4. It checks 7,209 admitted tuples, including 1,701 with st = d² and 405 with t = 0. The selected ranges keep each intermediate within i64. The execution result describes this grid and the named negative control. [Direct Rust check](../../../code/rust/checks/checks_g09/tests/test_cross_nonneg.rs)

## §4. Falsification Criteria / Negative Controls

An admitted tuple with negative gap would refute the integer statement. Taking x = y = s = t = 0 and d = 1 yields gap −1 when the determinant premise is omitted. The registered Lean mutation harness also tests the surrounding module, including a strict-positivity mutation of its downstream Cauchy-gap theorem. [Mutation suite](../../../code/rust/checks/checks_g09/tests/test_forced_sign_slackness_mutations.rs)
