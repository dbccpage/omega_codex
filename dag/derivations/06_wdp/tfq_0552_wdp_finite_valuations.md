---
id: "TFQ-0552"
code: "PGW-WDP-FINITE-VALUATIONS"
title: "wdp-finite-valuations"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "47087444-272c-50a6-b069-9cca348019d7"
parents:
  - "TFQ-0551"
children:
  - "TFQ-0553"
ledger_rows:
  - "WDP-CH08-P01"
lean_module: "WitnessedDifference.Probability"
lean_theorems:
  - "WitnessedDifference.Probability.normalizedMultiplicity_nonnegative"
  - "WitnessedDifference.Probability.sum_normalizedMultiplicity"
rust_oracle: "code/rust/wdp/chapters/ch08_multiplicity_weight.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/chapters.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0552 · Legacy integer multiplicity quotients under the supplied finite-carrier class

## §1. Mathematical Statement

The Lean module uses Int quotients. Under the supplied Core.Fintype class it establishes nonnegativity of each quotient. Its sum-to-one declaration additionally requires a nonzero total and projects the class field sum_div, which has no instance on carriers with two or more elements. At counts 1 and 1 the integer quotients sum to 0. The Rust bridge returns reduced rational pairs and checks numerator conservation at a common denominator. DER-9142 establishes exact rational list normalization separately.

## §2. Formal Proof Correspondence

`normalizedMultiplicity_nonnegative` uses `count_div_nonneg`. `sum_normalizedMultiplicity` rewrites by `sumUniv_div`, which projects the `sum_div` field, then uses integer `div_self` under a nonzero total. The source receipt binds those two declarations. The corrected rational theorem is `normalize_total` in DER-9142. [Lean source](../../../fm/lean/Math/WitnessedDifference/Probability.lean) · [Verification receipt](evidence/lean_receipts/wdp_probability_verification.json).

## §3. Computational Complexity / Mechanics

The Rust `normalized_multiplicity` comparison sums reduced fractions at a common denominator and handles a zero total by returning `None`. The registered Chapter 8 oracle `evaluate_ch08` separately normalizes rational weights and checks their pushforward by parity. Both use rational arithmetic. The legacy Lean definitions use integer quotients. [Rust comparison](../../../code/rust/math/information_theory/information/local_observation.rs) · [Chapter 8 oracle](../../../code/rust/wdp/chapters/ch08_multiplicity_weight.rs).

## §4. Falsification Criteria / Negative Controls

On a complete duplicate-free list of two or more distinct outcomes, take the function with value 1 at two outcomes and 0 elsewhere. At denominator 2 all individual integer quotients are 0 while the quotient of the sum is 1. Thus the `sum_div` field rules out that finite-carrier model. DER-9142 gives the rational comparison and the exact `1/2, 1/2` fixture.

[DAG](../../derivation_dag.json) · [Atlas claim](../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#tfq-0552).
