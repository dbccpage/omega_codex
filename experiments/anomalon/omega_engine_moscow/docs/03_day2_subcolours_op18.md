# OP-18 — Day-2 Subcolour Refinement & Lifecycle Facets

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`):** `closed_c10`, `settled_subcolours_8`, `zero_float_exact_rationals`, `offline_replay`, `non_authority_deliberation`.

Implements `OP-18` per the Day-2 spec in [02_roadmap_v0_to_v1rc.md](02_roadmap_v0_to_v1rc.md) and reconciles the row in [../paper_claim_ledger.md](../paper_claim_ledger.md).

## Deliverables

- [../code/pfp_operads/colours.py](../code/pfp_operads/colours.py) — extends `RefusalCode` with `OI2_PORT`, `OI5_REFINES`, `FACET_DUPLICATE`, `FACET_MISSING`, `FACET_UNKNOWN`, and `FACET_INVALID`.
- [../code/pfp_operads/subcolours.py](../code/pfp_operads/subcolours.py) — imports `CANONICAL_COLOURS`, `SETTLED_SUBCOLOURS`, `Colour`, `Ok`, `Refusal`, `RefusalCode`, `Result` without duplication; provides `PortColour`, `parse_port`, `parse_subcolour` (`OI2_PORT`), `erase`, `refines`, `check_port_refines_base`, `check_exact_subcolour`, `check_tree_refines_coarse` (`OI5_REFINES`), the 5-axis enums (`DeclarationFacet`, `SchemaBindingFacet`, `ExecutorBindingFacet`, `ValidationFacet`, `TermsFacet`), `LifecycleFacets`, and `check_facet_names`. Exported in `pfp_operads/__init__.py`.
- [../code/pfp_operads/cli.py](../code/pfp_operads/cli.py) and [../code/tests/parity_vectors.json](../code/tests/parity_vectors.json) — extends `generate_parity_vectors()` with `subcolours_op18` (`17` deterministic cases covering `OI2_PORT`, `OI5_REFINES` swap falsifier `op18-swap-falsifier`, coarse-to-fine leaf-order swap `op18-coarse-to-fine-leaf-swap`, and 5-axis lifecycle facets).
- [../code/tests/test_subcolours_op18.py](../code/tests/test_subcolours_op18.py) — `11` Python unit + parity tests verifying all `8` settled subcolours, `OI2_PORT`, `OI5_REFINES`, swap falsifier, leaf-order swap, and lifecycle facets.
- [../code/rust/src/colours.rs](../code/rust/src/colours.rs), [../code/rust/src/subcolours.rs](../code/rust/src/subcolours.rs), [../code/rust/tests/parity_vectors.rs](../code/rust/tests/parity_vectors.rs) — standalone `std`-only Rust parity implementation and `parity_subcolours_op18_match_python_byte_for_byte` matching Python byte-for-byte on all `17` cases.
- [../lean4/Subcolours.lean](../lean4/Subcolours.lean) — standalone Lean 4.33.0 (`import Init` only) formalization defining `Colour`, `SubColour` (`8` constructors), `PortColour`, parametric `GenOp`/`GenTree`/`WellTyped`/`graftAt`, and `eraseTree : SubPlanarTree → BasePlanarTree`, proving `erase_collapses_swap`, `swap_is_distinct`, `port_swap_is_distinct`, `eraseTree_output`, `eraseTree_leaves`, `eraseTree_preserves_wellTyped`, `eraseTree_preserves_graftAt`, `subGraftAt_seq_assoc`, `subGraftAt_par_assoc`, `eraseTree_preserves_seq_assoc`, `eraseTree_preserves_par_assoc`, and 5-axis `LifecycleFacets` (`40` `#print axioms` audits; zero `sorry` and zero custom axioms; `36/40` within `{}`/`[propext]`/`[propext, Quot.sound]` and the `4` `par_assoc` theorems within `[propext, Classical.choice, Quot.sound]`).

## Verification Commands (from repository root)

```sh
py -3.12 -m unittest discover -s experiments/pfp/operads/code/tests -v
cargo test --offline --manifest-path experiments/pfp/operads/code/rust/Cargo.toml
cargo clippy --offline --manifest-path experiments/pfp/operads/code/rust/Cargo.toml --all-targets -- -D warnings
lean experiments/pfp/operads/lean4/PfpOperads.lean
lean experiments/pfp/operads/lean4/Subcolours.lean
```

## Claim Discipline Summary

1. **What this note supports:** Cross-language implementation and verification of `OP-18` across Python 3.12 (`39/39` tests including `test_subcolours_op18.py` and zero-float AST hygiene), standalone Rust 1.99.0 (`26/26` tests including `parity_subcolours_op18_match_python_byte_for_byte`, clippy clean), and Lean 4.33.0 (`Subcolours.lean` `40/40` audited theorems, zero `sorry`, zero custom axioms).
2. **What it does not support:** Completion of `OP-19`–`OP-21` (`OPEN`), any `NONCLAIM` (`OP-22`–`OP-24`), or execution semantics of external tools/LLMs.
3. **Narrowest defensible claim:** Under the declared `terms`, Python and Rust match on all `17` `subcolours_op18` parity vectors (including subcolour swap and leaf-order swap refusals), and `Subcolours.lean` establishes base erasure preservation of `WellTyped`, `graftAt`, and planar associativity inside Lean `Init`.
4. **Next test needed:** Run the five verification commands above on the final PR head before merging.
