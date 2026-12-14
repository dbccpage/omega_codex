# ANA-666-ONE

**AuthorityEffect:** None.

The working manuscript is [paper.md](paper.md), version v0.0.0.2. On the terms stated there, nothing further follows from the saying "There is simply One." The host checks are [lean4/One.lean](lean4/One.lean) and [code/one](code/one). They classify twelve encodings and record that no consequence constructor is entered. They do not give the saying a denotation.

## Earlier material, not adopted

- [docs/prior_lift_forget_manuscript.md](docs/prior_lift_forget_manuscript.md) — the previous working manuscript. Its prompt is "Lift. Forget." It uses carriers, monoids, and categories. Those are outside the present terms.
- [docs/one_rule_fugu_ultra_v2.md](docs/one_rule_fugu_ultra_v2.md) — verbatim external note from `fugu-ultra-v2.0` (`2026-12-13`). Unverified as mathematics, and not a premise of `paper.md`.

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
2. **What it does not support.** A reading of One as a number, a singleton, a totality, a substance, a state, an object, or a unity of parts. A derivation of `Aleph.Mark` from the saying. The earlier "Lift. Forget." manuscript.
3. **Narrowest defensible claim.** On these terms the saying is not an encoding, and the checked host statements do not produce one.
4. **Not done.** The Lean table and the Rust table are not checked against each other. Aleph itself was not rebuilt.
