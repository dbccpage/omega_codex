# DER-13001 · Count the same observation once

Milestone 10.2 of [the ten milestone plan](../08_spine/milestones/top_ten_milestones.md).
Open remainder: OWE-11001 (statistical independence). Related: DER-10603 in draft PR #296
counts origins on a who-heard-whom graph; this node binds each report to its observation.

## What is stated

A report carries a tag (a name, digest or model session), a subject, a predicate, an
evidence span and a lineage: the relays, origin last. A report is bound when its span has
start below end and its lineage is not empty. Its observation is the origin. The witness
count for a subject and predicate is the number of distinct origins among the bound
reports about them.

The independence counted is **evidential**: distinct origins for one statement. It is not
logical independence (different statements, kept apart by the subject and predicate
binding) and not statistical independence, which needs a joint error model (OWE-11001).

| Piece | Where |
|---|---|
| Lean, 18 theorems, no imports | `fm/lean/ObservationIdentity.lean` |
| Rust kernel | `code/rust/math/information_theory/information/observation_identity.rs` |
| Rust tests (fixtures, 112,945 lists) | `code/rust/checks/checks_g03/tests/test_observation_identity.rs` |
| Statement mutations (7) | `code/rust/checks/checks_g09/tests/test_observation_identity_mutations.rs` |

## Lean

- `tag_invariant`: renaming tags does not change the count.
- `duplicate_invariant`: a report already present adds nothing.
- `relay_invariant`: relaying a report with a non-empty lineage keeps its origin and the count.
- `relay_unbound_counterexample`: a report with an empty lineage counts 0; relayed once it
  counts 1, with the relay as origin. Lineage binding has to be checked before relaying.
- `count_le_bound`: the count is at most the number of bound reports.
- Fixtures by `decide`: six tags from one origin count once (`six_names_one_witness`,
  `six_names_six_bound`); two origins count twice; another predicate, a missing span, an
  empty span and an empty lineage are not counted; two disjoint spans of one origin count once.

Axioms: `propext` and `Quot.sound` on the laws; none on the fixtures.

## Rust

`bind` gives the typed reason a report is not counted (`REPORT_NO_SPAN`,
`REPORT_EMPTY_SPAN`, `REPORT_NO_LINEAGE`), so an engine can refuse it in the open.
The exhaustive test runs every list of up to three reports from 48 shapes and checks the
count against an oracle written in the test, and the laws above on each list; 2,176 of the
lists meet a two-witness contract, the number the inclusion-exclusion count gives.

## Choices to review

- Two disjoint spans of the same origin count once. One record is one observer here, even
  when two passages are quoted.
- The lineage is taken as reported. Whether it is the lineage as it happened is not
  checked; a relay that drops its source makes itself an origin.

## Commands

```text
lake build Reasoning
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module Reasoning.ObservationIdentity --verify-receipt
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_observation_identity
OMEGA_TEST_LEAN_MUTATIONS=1 cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_observation_identity_mutations
```
