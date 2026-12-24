# DER-13000 · A claim is a node with terms and a receipt

Milestone 10.1 of [the ten milestone plan](../08_spine/milestones/top_ten_milestones.md).
Open remainder: OWE-11000 (the engine port).

## What is stated

An engine claim has the shape of a DAG node: an id, a bucket (`DERIVED`, `OWED`,
`IMAGINED`), the list `holds_on` of the terms it holds on, and, for a derived claim, a
receipt: the path of the Rust check that was run and the SHA-256 of that check's bytes.
The engine checks a claim by splicing it into `dag/derivation_dag.json` with the
`supplies_terms` links its terms require, and running the DAG validator
(`checks_g03::validate::validate_dag_data`) on the result. There is no second rule set.

| Piece | Where |
|---|---|
| `Terms`, `Receipt`, `Claim`, `fragment`, `splice`, `admit`, `local_terms_ok` | `code/rust/checks/checks_g03/src/claim_terms.rs` |
| Tests against the canonical DAG (12) | `code/rust/checks/checks_g03/tests/test_claim_terms.rs` |
| Lean statement of the terms rules and their locality (19 theorems) | `fm/lean/Derivations/Reasoning/ClaimTerms.lean` |
| Statement mutations (7) | `code/rust/checks/checks_g09/tests/test_claim_terms_mutations.rs` |

## Lean

`nodeOk` is the terms part of the validator for one node. It asks for a non-empty
`holds_on`, a receipt on a derived node, every term resolved in the catalog, every
provider a node and, unless the node is imagined, an owed one, and the links that end at
the node to come from exactly its owed providers other than itself.

- `splice_ok_iff`: if the base passes and no new link ends at a base node, the spliced
  book passes exactly when every new claim passes. To admit a claim the engine checks
  the claim, not the whole DAG again.
- `splice_base_preserved`: under the same condition every base node still passes.
- `edge_into_base_breaks`: without that condition a passing base and a passing claim
  splice into a failing book.
- Fixtures by `decide`: one accepted claim; refusals for an unknown term, a missing link,
  an extra link, a derived claim with no receipt, a claim with no terms, an owed claim on
  an imagined provider and a provider that is not a node; an imagined claim on an
  imagined provider passes with no link and fails with one.

Axioms: the seven structural theorems use `propext` and `Quot.sound`; the twelve
fixtures use none.

## Rust

`admit` reads each receipt again before the validator runs: a missing check, a changed
check, or a digest moved from one check to another is refused. The tests run on the
canonical DAG: a derived claim adds one node, one edge and one `supplies_terms` link to
the validator's counts; a batch of a derived, an owed and an imagined claim is
admitted; the refusals above come back with the validator's own messages, together with a
Claim Hygiene word in a statement, a dangling node id, and the same claim counted twice.

`local_terms_check_agrees_with_the_validator` compares `local_terms_ok` (the Rust form of
`nodeOk`) with the full validator on eleven mutations; they agree, and three of the
eleven are admitted.

## What the differential test found

The first Lean model asked for a link from every provider. The validator asks only for
links from owed providers: an imagined provider supplies its term to an imagined node with
no link, and a link from it is refused. The test failed on that case, and the Lean
definition (`required`, through `isOwed`) and the Rust mirror were corrected to the
validator's rule. Mutation M02 restores the first model and does not compile.

## Not claimed

- That a claim's statement is true. The validator checks terms, receipts, hygiene and
  graph shape, not content.
- That `nodeOk` is the whole validator. Lean receipts, theorem coverage, reference
  coverage and acyclicity are checked only by the Rust validator on the spliced DAG.
- That the Omega Engine emits claims this way. The port into anomalon and the run on
  Woland output is OWE-11000.

## Commands

```text
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_claim_terms
lake build Reasoning
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module Reasoning.ClaimTerms --verify-receipt
OMEGA_TEST_LEAN_MUTATIONS=1 cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_claim_terms_mutations
```
