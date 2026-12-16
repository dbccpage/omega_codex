# ANA-666-ONE

**AuthorityEffect:** None.

The working manuscript is [paper.md](paper.md), version v0.0.0.9. On the terms stated there, nothing further follows from the saying "There is simply One." The host checks are [lean4/One.lean](lean4/One.lean) and [code/one](code/one). They classify twelve encodings and record that no consequence constructor is entered. They do not give the saying a denotation.

## Carried external statements

The Lift. Forget. notes were copied into `paper.md`, section Carried external statements, and then removed. The copy lists 52 Lean declarations, all written with the keyword `theorem`, the prose headings that restate them, and two citations (Zorn's Lemma, Lambek's lemma). Status `UNCOMPILED_EXTERNAL`. They are not premises of the reading. The ledger is [paper_claim_ledger.md](paper_claim_ledger.md).

A later query, [docs/fugu_one_residue_prompt.md](docs/fugu_one_residue_prompt.md), asked what remains of those seven shapes after every refused clause is deleted. The reply, [docs/fugu_one_residue_reply.md](docs/fugu_one_residue_reply.md), is `EMPTY` for each shape and for the common remainder. Status `MODEL_REPLY`. It is not a host check.

`paper.md` section ONE-EXT-LATER, placed immediately after ONE-EXT-RING, states that on a supplied finite code every binary demand factors through the realized codes exactly when the code is injective. The elaboration is [lean4/LaterDemand.lean](lean4/LaterDemand.lean). It is not a consequence of the saying, and it is not one of the twelve host readings.

`paper.md` section ONE-EXT-RING keeps the prompt's obstruction list, the review's dispute among three formulations, and the open problems. The full [original research transcript](docs/one_ring_to_rule_them_all.md) (prompt, five model responses, and review) is preserved verbatim inside this package, relocated from the former `_ow/` path. Its mathematical claims and Lean sketches remain `UNCOMPILED_EXTERNAL`; the transcript is not a premise or a host receipt. The label Lift. Forget. Refuse. is not the saying.

## Checks

Lean, from `lean4/`, toolchain `leanprover/lean4:v4.33.0`:

```text
lake env lean -DwarningAsError=true One.lean
```

Exit 0. The theorems named in the manuscript's census depend on no axioms.

Rust, from the repository root:

```text
cargo test --offline --manifest-path atlas/papers/000_anomalon_cosmos/ANA-666-ONE/code/one/Cargo.toml
```

Exit 0. Seven library tests and one integration test passed. The crate has no dependencies.

## Claim hygiene

1. **What it supports.** A host boundary: in a declared class of twelve encodings, each encoding uses a refused item; a fieldless carrier does not select the numeral 1, a report, an irreflexive pair, or a continuation to `Unit`; a type with no constructor has no consequence to offer.
2. **What it does not support.** A reading of One as a number, a singleton, a totality, a substance, a state, an object, or a unity of parts. A derivation of `Aleph.Mark` from the saying. The carried Lift. Forget. statements as consequences of the saying, or as host checks.
3. **Narrowest defensible claim.** On these terms the saying is not an encoding, and the checked host statements do not produce one.
4. **Not done.** The Lean table and the Rust table are not checked against each other. Aleph itself was not rebuilt.

## Related experiment

The [consolidated ONE / Aleph / two-rule experiment](../../../../experiments/900_one_aleph/README.md) investigates post-admission repair and normal forms. Its supplied-domain constructions do not add a consequence to the saying or change this paper's claim ledger.
