# Preexisting atlas prose that states a simplex-normal-forms claim

Searched `atlas/atlas.md` and `atlas/archive` markdown with ripgrep. A heading counts when its own prose states a simplex-normal-forms derivation-DAG claim (here, the `nf.classical.bcnf` v0 superkey criterion, the separate dependency-preservation failure, or the Heath lossless split). `atlas/atlas.md` has no such heading. No counted heading links a derivation-DAG node (`DER-`, `TFQ-`, `OWE-`, `IMG-`, or an id present in `dag/derivation_dag.json`).

## Closure has a certificate and a countermodel

- File: `atlas/archive/000_finite_obstruction_calculus/006_witnessed_difference_programme/docs/01_substantiated/sql_normal_form_presentation.md`
- States: a component is BCNF exactly when every nontrivial projected closure is the whole component, so the determinant is a superkey (`obl.bcnf.functional_dependency_superkey_condition`).
- Node: no node

## Binary lossless recovery is a universal schema property

- File: `atlas/archive/000_finite_obstruction_calculus/006_witnessed_difference_programme/docs/01_substantiated/sql_normal_form_presentation.md`
- States: a binary split of an FD-legal relation is lossless exactly when the closure of the intersection contains one side. That is the criterion the `nf.classical.bcnf` v0 path uses, and it implies the Heath split (`obl.2nf.partial_dependency_elimination`).
- Node: no node

## Dependency preservation is a separate decision

- File: `atlas/archive/000_finite_obstruction_calculus/006_witnessed_difference_programme/docs/01_substantiated/sql_normal_form_presentation.md`
- States: dependency preservation is separate and can fail. The `(S,J,T)` split is lossless and BCNF and loses `SJ→T` (`obl.bcnf.functional_dependency_superkey_condition`).
- Node: no node

## O.6 A checked finite language path

- File: `atlas/archive/000_finite_obstruction_calculus/006_witnessed_difference_programme/witnessed_difference_programme.md`
- States: BCNF and lossless join stay distinct from dependency preservation, the `S,J,T` loss is replayed, and if `X→Y` then `R = R[X∪Y] ⋈ R[X∪Z]`.
- Node: no node. The section names monograph ids `CH16-P02` and `CH14-P02`. Those ids are not in `dag/derivation_dag.json`.

## What is checked

- File: `atlas/archive/000_finite_obstruction_calculus/006_witnessed_difference_programme/code/relational_coincidence/README.md`
- States: if `X→Y` holds in `R`, then `R = R[X∪Y] ⋈ R[X∪Z]`, and the `S,J,T` rejoin violates `SJ→T`.
- Node: no node

## Genesis-to-WDP bridge claims and outstanding obligations

- File: `atlas/archive/000_finite_obstruction_calculus/006_witnessed_difference_programme/docs/04_roadmap_and_gaps/genesis_bridge_register.md`
- States: row `GEN-WDP-27` says the BCNF v0 contract's natural join recovers every legal binary-projected relation under the proved FD criterion, and that component BCNF and dependency preservation remain separate decisions.
- Node: no node. `GEN-WDP-27` is not in `dag/derivation_dag.json`.
