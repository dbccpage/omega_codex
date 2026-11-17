# Proof, evidence, and outstanding obligations

The synthetic state space is \(\{(a,100-a):a\in\mathbb Z,\ 0\le a\le120\}\). The observation \(a+b=100\) is constant on all 121 states. Individual nonnegativity holds exactly for \(a\le100\), so the total-only fibre contains both a positive and a negative witness. A same-snapshot observation \(b=20\) singletonizes the fibre at \((80,20)\). An observation \(b=-20\) singletonizes it at \((120,-20)\). Jointly admitting both observations produces an empty fibre. Support explicitly requires a nonempty fibre.

The Rust CLI compiles only the repository's pinned Lean declaration source, checks the declaration and axiom inventory, independently enumerates the compatible states, emits their witnesses and outstanding obligations, and evaluates a separate simulated release policy. Observation digests cover canonical serialized bodies. Receipts bind the exact request bytes and the deterministic semantic report. Digests assert identity of bytes or records within the replay contract. The synthetic source and the meaning of the observations are supplied by the fixture.

From the repository root:

~~~text
cargo run --locked --manifest-path code/rust/Cargo.toml --bin proof_knowledge_obligations -- dag/derivations/proof_knowledge_obligations/fixtures/total_only.json
cargo test --locked --manifest-path code/rust/Cargo.toml --test proof_obligations
cargo run --locked --manifest-path code/rust/Cargo.toml --bin replay_reserve_obligations -- --check
~~~

## Frozen comparison

All three conditions receive the same synthetic requests. The proof-promotion baseline accepts the reserve claim whenever the pinned total theorem checks. The checklist baseline checks the scope and digest, then resolves the finite constraint in closed form. The executable evaluator uses enumeration and returns witnesses and deterministic receipts. Both the checklist and executable evaluator matched 11 of 11 expected verdict and action pairs. Proof promotion matched 2 of 11 and reported support on 8 of 9 cases where the expected verdict was something else. The executable check detected both integrity mutations and reproduced 11 of 11 receipts. The checklist is a scripted baseline for this fixture. No human-comparison or performance advantage over it was measured.

[Frozen inputs](../../../dag/derivations/proof_knowledge_obligations/fixtures/cases.json) · [Per-case results and raw counts](../../../dag/derivations/proof_knowledge_obligations/fixtures/results.json) · [Sample receipt](../../../dag/derivations/proof_knowledge_obligations/fixtures/sample_receipt.json)

[Specification and implementation note](../../../atlas/archive/004_institutional_knowledge_and_witnessed_difference/sources/proof_knowledge_obligations_mvp_implemented.md) · [Lean reserve proof](../../../lean4/Institution.lean) · [Lean evidence properties](../../../lean4/ProofKnowledgeObligations.lean) · [Rust](../../../code/rust/src/proof_obligations.rs) · [Frozen-case tests](../../../code/rust/tests/proof_obligations.rs)
