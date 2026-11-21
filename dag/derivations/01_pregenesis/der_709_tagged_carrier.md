---
id: "DER-709"
code: "TAGGED-CARRIER"
lean_module: "TaggedCarrier"
lean_theorems:
  - "section_law"
  - "onePerBit_read"
  - "scopes_agree"
  - "carriers_distinct"
  - "iso_is_sb_ra"
  - "iso_preserves"
  - "unique_readout_map"
rust_oracle: "code/rust/checks/checks_g02/src/tagged_carrier.rs"
test_tiers:
  unit: "code/rust/checks/checks_g02/tests/test_tagged_carrier.rs"
  integration: "code/rust/checks/checks_g02/tests/test_tagged_carrier.rs"
  e2e: "code/rust/checks/checks_g02/tests/test_tagged_carrier.rs"
  mutation: "code/rust/checks/checks_g02/tests/test_tagged_carrier.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-709 · Two tagged carriers share a frame and a readout map

## §1. Mathematical Statement

Source: section 1 of `dag/derivations/01_pregenesis/owe_05/evidence/der_9150/route-wave1-sol-adversary.answer.md`. A carrier tagged by `k : Bool` is the pair `(k, b)`. `section_law` says `read k (sect k b) = b`. `onePerBit_read` says each tag has one point for each bit. `scopes_agree` says the frame numeral is 7 on both tags. `carriers_distinct` says the two points with the same bit differ. `iso` is `sect true` composed with `read false`. `iso_is_sb_ra` records that composition. `iso_preserves` says the map keeps the bit. `unique_readout_map` says every other map that keeps the bit agrees with `iso` on every point. Admissions: S0_lean_core_host. This node discharges OWE-3980. The distinction is finite. It is not a minimum: no comparison class and no cost measure are fixed.

## §2. Formal Proof Correspondence

From the receipt `dag/derivations/01_pregenesis/evidence/lean_receipts/tagged_carrier_verification.json`, toolchain leanprover/lean4:v4.33.0. `section_law`, `onePerBit_read`, `scopes_agree`, `carriers_distinct`, `iso_is_sb_ra`, `iso_preserves`, and `unique_readout_map` use no axioms. The module allowlist is empty.

## §3. Computational Complexity / Mechanics

The Rust function `tagged_carrier_census` in `code/rust/checks/checks_g02/src/tagged_carrier.rs` records the shared frame numeral 7, that the two points differ, and that the concrete map keeps the bit. The test `two_tags_share_the_frame_and_the_readout_map` expects `(7, 7, true, true)`. The same file is cited for every test tier. There is no separate mutation suite. The Rust tuple is a finite execution. It is not a kernel check of `unique_readout_map`.

## §4. Falsification Criteria / Negative Controls

Not claimed: a minimum, a comparison class, or a cost measure. A run of `tagged_carrier_census` that returned another tuple would fail the test. A kernel check on which the section law, the one-point property, the shared numeral, the distinct points, or the pointwise agreement of readout-preserving maps failed would fail the Lean module.
