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

# DER-707 · Satisfiability is invariant under exchange of end labels

## §1. Mathematical Statement

Source: section 6 of `dag/derivations/01_pregenesis/owe_05/evidence/codex_extension.md`. The model is the two poles per incidence of DER-9140.

An end exchange assigns to each incidence an involution of `Bool`. Renaming both ends of every link keeps local non-collapse exactly when the original links do (`no_local_collapse_iff_renamed`). A completion exists for one exactly when it exists for the other (`completion_invariant`). The module also records `push_involutive`, `push_separates`, `renamed_involutive`, `identified_rel`, `identified_push`, `identified_iff_push` and `no_collapse_of_renamed`. Admissions: S0_lean_core_host, and the two-pole model of DER-9140. This node discharges OWE-3978.

## §2. Formal Proof Correspondence

From the receipt `dag/derivations/01_pregenesis/evidence/lean_receipts/incidence_label_exchange_verification.json`, toolchain leanprover/lean4:v4.33.0. `push_involutive`, `push_separates`, `renamed_involutive`, `identified_rel`, `identified_push` and `identified_iff_push` use no axioms. `no_collapse_of_renamed` and `no_local_collapse_iff_renamed` use `propext`. `completion_invariant` uses `propext` and `Quot.sound`.

## §3. Computational Complexity / Mechanics

The Rust sample `label_exchange_census` in `code/rust/checks/checks_g02/src/label_exchange.rs` runs the eight exchanges on three incidences. The test `three_incidences_keep_sat_under_every_end_exchange` asserts that census. The same file is cited for every test tier. There is no separate mutation suite. The three-link obstruction stays unsatisfiable and the two-link subfamily stays satisfiable.

## §4. Falsification Criteria / Negative Controls

Not claimed: a selected end, an intrinsic orientation, or a minimum. No comparison class and no cost measure are fixed. The eight-mask sample is not a minimum. A mask on which the three-link family became satisfiable, or the two-link subfamily became unsatisfiable, would fail that sample.
