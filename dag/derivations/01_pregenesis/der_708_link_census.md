---
id: "DER-708"
code: "LINK-CENSUS"
lean_module: "LinkCensus"
lean_theorems:
  - "census_k1"
  - "census_k2"
  - "censusFrom_total"
  - "edges_k3"
  - "census_k3_total"
rust_oracle: "code/rust/checks/checks_g02/src/link_census.rs"
test_tiers:
  unit: "code/rust/checks/checks_g02/tests/test_link_census.rs"
  integration: "code/rust/checks/checks_g02/tests/test_link_census.rs"
  e2e: "code/rust/checks/checks_g02/tests/test_link_census.rs"
  mutation: "code/rust/checks/checks_g02/tests/test_link_census.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-708: Link census on incidence poles

- **Statement** Enumerates subsets of unordered pole pairs across `2*k` poles into triples `(total, faithful, two-point)`, obtaining `(2, 1, 1)` for `k = 1` (`census_k1`), `(64, 7, 2)` for `k = 2` (`census_k2`), and `32768` total presentations on `15` pairs for `k = 3` (`edges_k3`, `census_k3_total`; Rust exhaustively computes `(32768, 243, 64)`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` (`OWE-01`) over unordered pole-pair subsets on `0 .. 2*k` with explicit faithfulness (two poles of each incidence stay separated) and 2-class partition rules. Finite count only; no minimum or cost measure is fixed.

- **Discharges / Extends** Discharges `OWE-3979` cleanly alongside `DER-707` end-exchange invariance.

- **Counterexamples / Excluded Scope** Non-faithful pole-pair subsets place both poles of an incidence in the same equivalence class (e.g., 1 of 2 subsets at `k = 1`, 57 of 64 subsets at `k = 2`), and at `k = 3` only the `32768` total count is kernel-reduced in Lean while `(243, 64)` comes from the exact Rust union-find census (`test_link_census.rs`).

- **Lean / Rust / Receipt Pointers** [LinkCensus Lean](../../../fm/lean/Math/Combinatorics/LinkCensus.lean) · [Lean receipt](evidence/lean_receipts/link_census_verification.json) · [Rust link census](../../../code/rust/checks/checks_g02/link_census.rs) · [Rust link census tests](../../../code/rust/checks/checks_g02/tests/test_link_census.rs)

countermodel: Any presentation uniting the two poles of a single incidence violates faithfulness (`57` of `64` subsets at `k = 2`), failing to appear in the `(64, 7, 2)` faithful census.

obstructs: Arbitrary pole-link graphs cannot satisfy two-point separation without restricting to the faithful sub-census (`7/64` at `k = 2`, `243/32768` at `k = 3`).

## §1. Mathematical Statement

Source: section 9 of `dag/derivations/01_pregenesis/owe_05/evidence/der_9150/route-foundation-fable.answer.md`. Poles are `0 .. 2*k`. A presentation is any subset of the unordered pairs. It is faithful when the two poles of each incidence stay in different classes. It is two-point when it is faithful and has exactly two classes. The triple is `(total, faithful, two-point)`.

`census_k1` is `(2, 1, 1)` and `census_k2` is `(64, 7, 2)`. `edges_k3` says three incidences have 15 unordered pairs, and `census_k3_total` says the presentation count is 32768. `censusFrom_total` says the first component of a fuel-bounded walk equals the starting total plus the fuel. Admissions: S0_lean_core_host. This node discharges OWE-3979. The count is of a finite set. It is not a minimum: no comparison class and no cost measure are fixed.

## §2. Formal Proof Correspondence

From the receipt `dag/derivations/01_pregenesis/evidence/lean_receipts/link_census_verification.json`, toolchain leanprover/lean4:v4.33.0. `edges_k3` uses no axioms. `census_k1` and `census_k2` use `propext`. `censusFrom_total` and `census_k3_total` use `propext` and `Quot.sound`.

## §3. Computational Complexity / Mechanics

The Rust function `link_census` in `code/rust/checks/checks_g02/src/link_census.rs` walks every subset with the same find and unite loop. The test `link_census_on_one_two_and_three_incidences` records `(2, 1, 1)`, `(64, 7, 2)` and `(32768, 243, 64)`. The same file is cited for every test tier. There is no separate mutation suite. The second and third components at three incidences are that finite execution. They are not a kernel reduction of `census 3`.

## §4. Falsification Criteria / Negative Controls

Not claimed: a minimum, a comparison class, or a cost measure. A run of `link_census` on one, two or three incidences that returned another triple would fail the test. A kernel check on which `census 1` or `census 2` differed from those triples, or on which the three-incidence presentation count differed from 32768, would fail the Lean module.
