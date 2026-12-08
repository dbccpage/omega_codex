---
id: "DER-707"
code: "LABEL-EXCHANGE-SAT"
lean_module: "IncidenceLabelExchange"
lean_theorems:
  - "push_involutive"
  - "push_separates"
  - "renamed_involutive"
  - "identified_rel"
  - "identified_push"
  - "identified_iff_push"
  - "no_collapse_of_renamed"
  - "no_local_collapse_iff_renamed"
  - "completion_invariant"
rust_oracle: "code/rust/checks/checks_g02/src/label_exchange.rs"
test_tiers:
  unit: "code/rust/checks/checks_g02/tests/test_label_exchange.rs"
  integration: "code/rust/checks/checks_g02/tests/test_label_exchange.rs"
  e2e: "code/rust/checks/checks_g02/tests/test_label_exchange.rs"
  mutation: "code/rust/checks/checks_g02/tests/test_label_exchange.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-707: Satisfiability is invariant under exchange of end labels

- **Statement** Assigning an arbitrary `Bool` involution (`end exchange`) to each incidence pole leaves local non-collapse (`no_local_collapse_iff_renamed`) and global completion satisfiability (`completion_invariant`) invariant across renamed link systems (`push_involutive`, `identified_iff_push`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` (`OWE-01`) and the two-pole incidence model (`DER-9140`). Formal distinction only; no minimum or selected pole orientation is claimed.

- **Discharges / Extends** Discharges `OWE-3978` cleanly and pairs with the incidence pole census in `DER-708`.

- **Counterexamples / Excluded Scope** A three-link unsatisfiable obstruction remains unsatisfiable under all eight end-exchange masks, while the two-link subfamily remains satisfiable (`label_exchange_census`). End-label exchange symmetry alone cannot select a canonical orientation or satisfy a genuinely obstructed link triple.

- **Lean / Rust / Receipt Pointers** [IncidenceLabelExchange Lean](../../../fm/lean/Math/Combinatorics/IncidenceLabelExchange.lean) · [Lean receipt](evidence/lean_receipts/incidence_label_exchange_verification.json) · [Rust label exchange](../../../code/rust/checks/checks_g02/label_exchange.rs) · [Rust label exchange tests](../../../code/rust/checks/checks_g02/tests/test_label_exchange.rs)

countermodel: Across all eight `Bool` end-label exchange masks on three incidences (`three_incidences_keep_sat_under_every_end_exchange`), the obstructed 3-link configuration stays unsatisfiable (`completion_invariant`).

obstructs: Relabeling pole endpoints via per-incidence involutions cannot remove a structural completion obstruction or pick an intrinsic pole orientation.

## §1. Mathematical Statement

Source: section 6 of `dag/derivations/01_pregenesis/owe_05/evidence/codex_extension.md`. The model is the two poles per incidence of DER-9140.

An end exchange assigns to each incidence an involution of `Bool`. Renaming both ends of every link keeps local non-collapse exactly when the original links do (`no_local_collapse_iff_renamed`). A completion exists for one exactly when it exists for the other (`completion_invariant`). The module also records `push_involutive`, `push_separates`, `renamed_involutive`, `identified_rel`, `identified_push`, `identified_iff_push` and `no_collapse_of_renamed`. Admissions: S0_lean_core_host, and the two-pole model of DER-9140. This node discharges OWE-3978.

## §2. Formal Proof Correspondence

From the receipt `dag/derivations/01_pregenesis/evidence/lean_receipts/incidence_label_exchange_verification.json`, toolchain leanprover/lean4:v4.33.0. `push_involutive`, `push_separates`, `renamed_involutive`, `identified_rel`, `identified_push` and `identified_iff_push` use no axioms. `no_collapse_of_renamed` and `no_local_collapse_iff_renamed` use `propext`. `completion_invariant` uses `propext` and `Quot.sound`.

## §3. Computational Complexity / Mechanics

The Rust sample `label_exchange_census` in `code/rust/checks/checks_g02/src/label_exchange.rs` runs the eight exchanges on three incidences. The test `three_incidences_keep_sat_under_every_end_exchange` asserts that census. The same file is cited for every test tier. There is no separate mutation suite. The three-link obstruction stays unsatisfiable and the two-link subfamily stays satisfiable.

## §4. Falsification Criteria / Negative Controls

Not claimed: a selected end, an intrinsic orientation, or a minimum. No comparison class and no cost measure are fixed. The eight-mask sample is not a minimum. A mask on which the three-link family became satisfiable, or the two-link subfamily became unsatisfiable, would fail that sample.
