# TFQ-0537 · Relatedness and distinctness of a pointed pair

A pointed relation supplies a carrier, a binary relation `R`, and two
marked points `a` and `b`.

On `Fin 1` the self-loop gives `R a b` with `a = b`. On `Fin 2` the
empty relation gives `a ≠ b` with `¬ R a b`. If `R` is irreflexive, then
`R a b` implies `a ≠ b`: identifying the endpoints would give the
forbidden loop `R a a`. The two countermodels are finite. The third clause
holds on any type in the bundled theorem and on any sort in the separate
irreflexivity theorem.

- [DAG JSON, node TFQ-0537](../../../dag/derivation_dag.json) and [written derivation](../../../dag/derivations/06_wdp/tfq_0537_wdp_pointed_apartness.md).
- Lean [`WitnessedDifference.PointedRelation.pointed_relation_independence_fin`](../../../lean4/WitnessedDifference/PointedRelation.lean) packages the three clauses, with `propext` in the [receipt](../../../docs/wdp_pointed_relation_verification.json). The same module proves `irreflexive_related_implies_distinct` without axioms.
- Rust [`port_wdp::chapters::ch01_census_matches_enumeration`](../../../code/rust/tests/port/wdp/chapters.rs) runs the two countermodels and an irreflexive related-pair fixture through [`evaluate_ch01`](../../../code/rust/src/wdp/chapters/ch01_admitted_cut.rs). It also checks all 4,674 pointed relations on `Fin 1`, `Fin 2`, and `Fin 3` against the census counts.
- Archived source `WDP-CH01-P02` in the [WDP claim ledger](../../finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme_claim_ledger.md) and [Chapter 1](../../finite_obstruction_calculus/witnessed_difference_programme/witnessed_difference_programme.md#chapter-01).
