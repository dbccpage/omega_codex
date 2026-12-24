> Moved: `MinimumPolynomial.lean` now lives at [fm/lean/Math/WitnessedDifference/F2/MinimumPolynomial.lean](../../../../fm/lean/Math/WitnessedDifference/F2/MinimumPolynomial.lean) (module `WitnessedDifference.F2.MinimumPolynomial`, a `WitnessedDifference` Lake root).

# DER-9133 · F2 local minima and Horner derivatives

[PR #167's original head](https://github.com/dbccpage/omega_codex/tree/a48036df15ec7a52f4e973450305e30f0f8d9656) carried an independent 45-theorem calculus under DER-9125. Main now has the canonical [local calculus](../f2_local_calculus.md) and [closed-interval domain calculus](../f2_interval_registration/README.md) under DER-9125 and DER-9127. This addendum keeps the original minimum and list-polynomial claims and adapts the minimum on a closed interval to the existing subtype derivative. The original implementation and its execution receipts remain available at the recorded commit.

## Assumptions and checked statements

The field and its decidable linear order are supplied. At a local minimum of a differentiable total function, the derivative is zero. For a differentiable curve of the closed unit interval, strict interiority makes the conclusion valid at a relative minimum. Both statements transport the established maximum argument through negation. Over the exact rational host, the identity has a relative minimum at zero and derivative one there, so the interiority hypothesis matters.

For any finite coefficient list, the derivative of the Horner polynomial is the recursive derivative computed by the product and sum rules. The theorem quantifies over the entire field and all finite lists. Each of the four [Lean theorems](../../../../fm/lean/Math/WitnessedDifference/F2/MinimumPolynomial.lean) depends on propext and Quot.sound. The [receipt](lean.json) binds the exact proof sources.

## Replay and scope

The independent Rust implementation uses a power sum and differentiated coefficients. The pinned Lean checker reconstructs all 1,440 polynomial, difference-quotient and error rows and 729 affine-product rows in the [original table](comparison.tsv). It rejects thirteen corrupted tables. The proof harness also rejects a weakened left-interior hypothesis and a changed polynomial derivative. The [source custody record](sources.json) binds the current inputs. The [execution receipt](../../integration/verification/evidence/gated_execution_receipts/test_f2_minimum_polynomial.json) binds the replay to the check, proof and proof receipt. The DAG validator checks the receipt against the canonical Lean import closure. Run from the repository root.

    cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g07 --test test_f2_minimum_polynomial -- --test-threads=1
    cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --lib ordered_field_calculus

The replay is finite. The quantified conclusions are the four Lean statements above. The real-carrier and native derivative identification remain open. Full LGGR migration remains incomplete and deletion eligibility is false.
