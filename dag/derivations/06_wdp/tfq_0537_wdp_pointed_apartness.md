---
id: "TFQ-0537"
code: "PGW-WDP-POINTED-APARTNESS"
title: "wdp-pointed-apartness"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "2048523c-d29b-5a9b-bf70-5fb66f0dcbaa"
parents:
  - "OWE-01"
  - "DER-06"
children:
  - "TFQ-0538"
  - "DER-103"
ledger_rows:
  - "WDP-CH01-P02"
lean_module: "WitnessedDifference.PointedRelation"
lean_theorems:
  - "WitnessedDifference.PointedRelation.pointed_relation_independence_fin"
  - "WitnessedDifference.PointedRelation.irreflexive_related_implies_distinct"
  - "WitnessedDifference.PointedRelation.pointed_relation_independence"
  - "WitnessedDifference.PointedRelation.self_loop_countermodel"
  - "WitnessedDifference.PointedRelation.empty_two_countermodel"
rust_oracle: "code/rust/src/wdp/chapters/ch01_admitted_cut.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/chapters.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0537 · Relatedness and distinctness of a pointed pair

The [Atlas claim](../../../atlas/atlas_claim_ledger.md#tfq-0537) corresponds
to node TFQ-0537 in the [DAG JSON](../../derivation_dag.json). The archived
source is WDP-CH01-P02 in the [claim ledger](../../../atlas/archive/000_finite_obstruction_calculus/006_witnessed_difference_programme/witnessed_difference_programme_claim_ledger.md)
and [Chapter 1, §1.4](../../../atlas/archive/000_finite_obstruction_calculus/006_witnessed_difference_programme/witnessed_difference_programme.md#chapter-01)
at Omega Codex revision `a3bf192c1471f4ac98f5b65a3b144a76bce3c269`.

## §1. Mathematical Statement

1. On `Fin 1`, take the total relation and mark its only point twice.
   Then `R a b` and `a = b`.
2. On `Fin 2`, take the empty relation and mark 0 and 1. Then
   `a ≠ b` and `¬ R a b`.
3. On any `X : Type`, supply `R : X → X → Prop` and irreflexivity
   `∀ x, ¬ R x x`. A proof of `R a b` implies `a ≠ b`, because
   equality would turn the witness into the forbidden loop `R a a`.

## §2. Formal Proof Correspondence

[Lean](../../../lean4/WitnessedDifference/PointedRelation.lean) packages these
three clauses as `pointed_relation_independence_fin`. The same module
establishes the third clause separately as `irreflexive_related_implies_distinct`
on any sort. It gives universe-polymorphic non-implications in
`pointed_relation_independence` using the `PUnit` self-loop and
`ULift Bool` empty-relation countermodels. The
[receipt](../../../dag/derivations/06_wdp/lean_receipts/wdp_pointed_relation_verification.json) records
`propext` for the bundled finite statement and no axioms for the other
six declarations.

## §3. Computational Complexity / Mechanics

[The Rust implementation](../../../code/rust/src/wdp/chapters/ch01_admitted_cut.rs)
runs the self-loop, the empty two-point relation, and an irreflexive related
pair in `evaluate_ch01`. The [census test](../../../code/rust/tests/port/wdp/chapters.rs)
in the `port_wdp` target runs those fixtures and enumerates all 4,674
pointed relations on `Fin 1`, `Fin 2`, and `Fin 3`. It checks the
census counts against the closed forms and finds zero related equal
endpoints under irreflexivity. The counts use the corrected Rust closed form.

## §4. Falsification Criteria / Negative Controls

The loop and empty-relation fixtures test the two non-implications. A related
equal pair under a diagonal-free relation would contradict the third clause.
The census tests for that case over its complete finite domain.

```powershell
cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test port_wdp chapters::ch01_census_matches_enumeration -- --exact
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.PointedRelation --verify-receipt
```
