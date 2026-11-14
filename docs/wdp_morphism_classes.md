# Morphism classes and initiality of two-element candidates (19L57G1 S9.2)

Module: `lean4/WitnessedDifference/MorphismClasses.lean`, DAG node DER-335.
Receipt: `dag/derivations/01_pregenesis/lean_receipts/wdp_morphism_classes_verification.json` (34 theorems; 25 use no axiom, 8 use
`propext` and `Quot.sound`, through `decide` on `Fin 3`, `simp_all` on `Bool` cases, and the
statements that depend on them, and 1 uses `Quot.sound` alone, through function
extensionality).
Mutations: `code/rust/checks/checks_g08/tests/test_morphism_classes_mutations.rs` (30 statement mutants that must fail
to compile; each mutated statement is also refuted inside the mutant by a named
counterexample, and a witness that uses a placeholder is rejected).
Finite check: `code/rust/checks/checks_g08/src/bin/check_morphism_classes.rs`, label FINITE_COMPUTATION, with
`code/rust/checks/checks_g08/tests/test_check_morphism_classes.rs`. It enumerates all 32 candidates, all 32 classes and
all objects of carrier size at most 3 in Rust, independently of Lean and of the legacy
sweep.

Source: 19L57G1 at revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`, file
`research/s9_obligations/lean/S9Obligations/MorphismClasses.lean`. The claim registry of
2026-11-09 (`dag/derivations/integration/legacy_2026-11-09/claim_registry.json`, unit
L57-research-18) lists five entries of this file as INTEGRATE_LEAN: the positive cells,
the countermodels, the irreflexive cells, the per-class statements and the classification.
Its bounded table (entry `morphism-table-bounded`) is REFERENCE and is not carried.

## The declared setting (supplied, not derived)

- **Candidates.** Pointed relations on `Bool` with an asserted pair: `(Bool, r0, a0, b0)`
  with `r0 a0 b0`.
- **Objects.** Primary class: any carrier with a relation `r`, two points `a b` and `r a b`;
  no irreflexivity, `a = b` allowed. Secondary class: the same with `Irrefl r`.
- **Menu of conditions** on `f : Bool → α`:

| Flag | Condition |
|---|---|
| P | `f a0 = a ∧ f b0 = b` |
| E | `r0 x y → r (f x) (f y)` |
| NE | `¬ r0 x y → ¬ r (f x) (f y)` |
| I | `f x = f y → x = y` |
| S | `∀ z, ∃ x, f x = z` |

- **Class.** A subset of the menu, 32 in all.
- **Initial for a class.** Exactly one map satisfying the class's conditions into every
  object of the object class, on every carrier.

## What the node says

Layer: formal distinction. The task is "have exactly one map of the class into every
object". The comparison class is the 32 classes of this menu, the two object classes, and
candidates on `Bool`. There is no cost measure and no minimum is claimed.

| Object class | Classes that leave some two-element candidate initial | Statement |
|---|---|---|
| Primary | `{P}`, `{P,E}`, `{P,NE}` | `admits_primary_iff`, `admits_primary_exactly` |
| Secondary (irreflexive) | those three, and `{P,I}`, `{P,E,I}`, `{P,NE,I}` | `admits_secondary_iff`, `admits_secondary_exactly` |

Per class over the primary object class:

| Class | A candidate is initial exactly when | Statement |
|---|---|---|
| `{P}` | `a0 ≠ b0` | `initial_P_iff` |
| `{P,E}` | `a0 ≠ b0` and it asserts only its designated pair (it is `D2` up to the pointing) | `initial_P_E_iff` |
| `{P,NE}` | `a0 ≠ b0` and it asserts every pair (decidable candidate) | `initial_P_NE_iff` |
| `{P,E,NE}` | never | `not_initial_P_E_NE` |

Why the other classes fail, one countermodel object each: I fails at the one-point object
with a loop (`no_injection_into_point`), S at three points (`no_surjection_onto_three`,
`no_surjection_onto_three_irrefl`), a class without P at two disjoint copies of the
candidate (`two_copies_not_unique`, `two_irrefl_copies_not_unique`), and E with NE at `D2`
together with the one-point loop, or over irreflexive objects at `D2` together with `S2`.
Over irreflexive objects I is free, because a point-preserving map out of a candidate
pointed at two distinct points is then injective (`pointed_map_injective_of_irrefl`).

In one sentence: within this menu, a two-element candidate has a universal property only
when the maps keep the pointing, and then either the edges or the non-edges but not both;
the oriented candidate `D2` is the one for edges, the full one (or over irreflexive
objects the symmetric one `S2`) for non-edges.

## Scope and what is not claimed

- "Exactly these classes" is exhaustive over the 32 classes of the declared menu only.
  Other conditions on maps, other object classes and candidates on other carriers are
  outside every statement.
- For `{P}` the choice of candidate is not unique: every candidate pointed at two distinct
  points is initial. The statement does not single one out.
- `initial_P_NE_iff` assumes a decidable candidate relation for its left-to-right
  direction. `not_initial_P_E_NE` and both classification statements do not.
- Nothing here derives the pointing, the pair or two-ness. Candidates on `Bool` are
  supplied. Nothing is an operational specification or a performed witnessing.
- The bounded table of the source (objects of carrier at most 4) is not reproduced. The
  finite check here stops at carrier 3 and is a regression check of the classification at
  that bound, not a proof.

## Overlap with DER-102

`D2_initial_P_E` is `d2_initial` of PointedInitiality in the menu's unbundled form, and
`S2_not_P_E_into_D2` is its `s2_no_hom_to_d2`. They are restated because the
classification quantifies over classes as data (`MClass.Cond`). New relative to DER-102:
the conditions NE, I and S, the secondary object class, the per-class characterisations
and the two classification statements. The candidates `D2`, `S2` and the predicate `Irrefl`
are imported from PointedInitiality, not redefined.

The overlap is tied down by two equivalences of statements, not only by shared
definitions. `d2_initial_iff_P_E_cell`: `Initial d2` of PointedInitiality holds exactly
when the unbundled `{P,E}` cell of `D2` holds. `s2_no_hom_iff_P_E_cell`: its
`s2_no_hom_to_d2` holds exactly when the unbundled negative cell of `S2` against `D2`
holds. The two cells keep their own proofs, which use no axiom; passing from a cell to the
bundled form uses function extensionality (`Quot.sound`) through `hom_ext`. The
classification statements are unchanged and do not depend on the bridge.

## Differences from the source

| Source | Here | Note |
|---|---|---|
| `import Derivation.PrimDiff`, cites `D2_initial_pointed`, `Transpose` | imports PointedInitiality only | the two cited cells are proved directly |
| `two_element_pointed_map_unique r a b h a0 b0 hne` | `two_element_pointed_map_unique a b a0 b0 hne` | the relation and the asserted pair were unused once the proof is direct, so they are dropped |
| `FULL2_initial_P_NE r a b h`, `S2_initial_P_NE_irrefl r hi a b h` | without `h` | same reason; the statements are stronger |
| `by decide` on `D2`, `S2` facts | explicit terms | `D2`, `S2` of PointedInitiality carry no `Decidable` instance |
| `D2_witness`, `D2_irrefl`, `S2_irrefl`, `irrefl_witness_ne` from the legacy library | four local lemmas | one line each |
| docstrings referring to the bounded receipt and its target list | rewritten | the receipt is not carried |

All other statements are the source's, with its proofs.

## Statements and axioms

The axiom column is the checker's output in the receipt.

| Theorem | Axioms |
|---|---|
| `not_both`, `injective_of_ne`, `D2_witness`, `D2_irrefl`, `S2_irrefl`, `irrefl_witness_ne` | none |
| `two_element_pointed_map_unique`, `D2_initial_P_E`, `FULL2_initial_P_NE` | none |
| `no_injection_into_point`, `two_copies_not_unique`, `diagonal_candidate_not_pointed_into_D2`, `non_edge_not_into_point` | none |
| `no_surjection_onto_three`, `extra_edge_not_into_D2`, `no_surjection_onto_three_irrefl` | propext, Quot.sound |
| `pointed_map_injective_of_irrefl`, `two_element_initial_P_I_irrefl`, `D2_initial_P_E_I_irrefl`, `S2_initial_P_NE_irrefl`, `S2_initial_P_NE_I_irrefl` | none |
| `S2_not_P_E_into_D2`, `D2_not_P_NE_into_S2`, `two_irrefl_copies_not_unique` | none |
| `initial_P_iff`, `initial_P_NE_iff`, `not_initial_P_E_NE` | none |
| `initial_P_E_iff` | propext, Quot.sound |
| `admits_primary_iff`, `admits_primary_exactly`, `admits_secondary_iff`, `admits_secondary_exactly` | propext, Quot.sound |
