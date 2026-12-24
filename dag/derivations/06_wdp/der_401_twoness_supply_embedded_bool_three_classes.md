---
id: "DER-401"
code: "TWONESS-SUPPLY-EMBEDDED-BOOL-THREE-CLASSES"
title: "Two-ness Supply: the Floor Supply Is an Embedded Host Bool, and Is Not Created by Maps, by Properties Kept along the Morphisms of DER-102, or by Unit, Empty, Product, Function, Subtype, Quotient and Dependent Formers"
stage: "06_wdp"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
uuid: "55250874-6827-52ae-a9a6-661a6fef7667"
spine_rung: "1"
dag_layer: "1_PRE_SEAL_MARK_AND_TORSOR"
parents:
  - "OWE-01"
  - "OWE-02"
  - "DER-102"
  - "DER-103"
  - "DER-331"
  - "DER-333"
  - "DER-45"
  - "DER-90"
  - "DER-400"
children:
  - "OWE-201"
ledger_rows:
  - "N03"
  - "N05"
lean_module: "WitnessedDifference.TwonessSupply"
lean_file: "fm/lean/Math/WitnessedDifference/TwonessSupply.lean"
receipt: "dag/derivations/06_wdp/evidence/lean_receipts/wdp_twoness_supply_verification.json"
lean_theorems:
  - "not_two_of_atMostOne"
  - "ne_iff_pred_separates"
  - "ne_iff_irrefl_related"
  - "ne_iff_readout"
  - "ne_iff_bool_embeds"
  - "floor_supply_iff_bool_embeds"
  - "two_iff_bool_embeds"
  - "ne_reflected"
  - "atMostOne_image"
  - "atMostOne_of_onto"
  - "two_of_onto"
  - "no_irrefl_related_of_atMostOne"
  - "loop_terminal"
  - "one_point_quotient"
  - "two_reflected_by_hom"
  - "forward_property_holds_of_loop"
  - "two_not_from_forward_property"
  - "interp_atMostOne"
  - "no_floor_on_code"
  - "atMostOne_subtype"
  - "atMostOne_quot"
  - "atMostOne_sigma"
  - "atMostOne_pi"
  - "sum_two"
  - "option_two"
  - "bool_two"
  - "prop_two"
  - "unit_ne_empty"
  - "propSetting_a"
  - "label_ends_irrefl_iff"
  - "label_ends_need_two"
  - "boolSeparation_wlem"
  - "boolSeparation_of_boolComp"
  - "bool_separates_of_decidableEq"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_twoness_supply_mutations.rs"
  - "code/rust/tests/spine/supply.rs"
rust_oracle: "code/rust/math/information_theory/supply.rs"
test_tiers:
  unit: "code/rust/tests/spine/supply.rs"
  integration: "code/rust/tests/spine/supply.rs"
  e2e: "code/rust/tests/spine/supply.rs"
  mutation: "code/rust/checks/checks_g09/tests/test_twoness_supply_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-401: Two-ness Supply: the Floor Supply Is an Embedded Host Bool, and Is Not Created by Maps, by Properties Kept along the Morphisms of DER-102, or by Unit, Empty, Product, Function, Subtype, Quotient and Dependent Formers

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-401` (`TWONESS-SUPPLY-EMBEDDED-BOOL-THREE-CLASSES`), proposed bucket `DERIVED`, proposed status `LEAN4_AND_PYTHON_VERIFIED`, proposed DAG layer `1_PRE_SEAL_MARK_AND_TORSOR`. Proposed place in `../08_spine/codex_spine.md`: rung 1 (Floor). Registered in `dag/derivation_dag.json` on 2026-11-12.

- **Result kind**: NO-GO relative to three stated comparison classes, with supply equivalences.
- **Layer of the claim**: formal distinction. No operational specification and no performed witnessing is stated.
- **Source**: New statements, core only. No legacy Lean is reconstructed. Not to be confused with the node of `WitnessedDifference.TwoNessFloor`, which bounds the number of events of a replay history reaching a regime that holds two; that node counts events under a supplied step rule, and this one is about where two distinct points of a carrier can come from.
- **Owed node addressed**: None. It answers the rung 1 item "a derivation of two-ness or a recorded proof that none exists in this setting" by the second alternative, relative to the three classes of §1.5 only.

### 1.2 Statement proposed for the DAG

Statement as registered in `dag/derivation_dag.json`:

> In fm/lean/Math/WitnessedDifference/TwonessSupply.lean (formal distinction only; every statement that something is not obtained is relative to a stated comparison class): for a pair a, b of one carrier, a != b is one proposition with: a predicate holds of a and not of b; an irreflexive relation relates a to b; a map into some type separates them; an injective map from Bool sends false to a and true to b (ne_iff_pred_separates, ne_iff_irrefl_related, ne_iff_readout, ne_iff_bool_embeds); a carrier has an irreflexive relation with a related pair exactly when Bool embeds in it (floor_supply_iff_bool_embeds). Class 1, maps: inequality is reflected by every map and a carrier with at most one point maps onto carriers with at most one point only (ne_reflected, atMostOne_image, atMostOne_of_onto, two_of_onto). Class 2, properties kept along the morphisms of DER-102: every pointed witnessed relation has exactly one morphism to the one-point reflexive object, onto (loop_terminal, one_point_quotient), so no such property holding of some object implies that the designated points differ (two_not_from_forward_property). Class 3, type formers: over a sort with at most one point, carriers coded by Unit, Empty, product and function space have at most one point (interp_atMostOne, no_floor_on_code), likewise subtypes, quotients, dependent pairs and dependent functions; the closure stops at sum, Prop and two-constructor inductives (sum_two, prop_two, bool_two, option_two). Reading A holds on Prop pointed at False, True with no inductive two-point type (propSetting_a): a supply swap. Unshared ends over a label sort are irreflexive exactly when the labels differ (label_ends_irrefl_iff). A Boolean map separating every distinct pair of every carrier gives WLEM and follows from BoolComp (boolSeparation_wlem, boolSeparation_of_boolComp). NO-GO in the three classes; two-ness is not derived from less; no statement about constructions outside the classes.

### 1.3 What is supplied

Admission named for the node and the owed node that provides it:

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).
- `S1_off_diagonal_pair_witness`, provided by `OWE-02` (Inhabited Off-Diagonal Mark Witness (S1)): the supply whose equivalent forms the node states.

Supplied in the statements themselves, without a catalog key:

- The host inequalities at which the closure stops: disjointness of the injections of a sum, `False ≠ True` in `Prop`, distinct constructors of `Bool` and `Option`.
- `funext`, hence `Quot.sound`, for the function-space cases.
- The class of objects and morphisms of DER-102, and the menu of formers in `Code`; both are chosen comparison classes.

### 1.4 Definitions

- `Two (X : Type) : Prop := ∃ a b : X, a ≠ b`; `AtMostOne (X : Type) : Prop := ∀ a b : X, a = b`.
- `collapse S : Hom S loop`, the constant map to the one-point reflexive object `loop` of DER-102.
- `Code`: `atom | unit | empty | prod c d | arrow c d`, with `Code.interp X` reading `atom` as the supplied sort `X`.
- `propSetting`: carrier `Prop`, `r P Q := ¬ P ∧ Q`, `a := False`, `b := True`.
- `BoolSeparation : Prop := ∀ (X : Type) (a b : X), a ≠ b → ∃ f : X → Bool, f a ≠ f b`.

### 1.5 Results

1. **One supply, five forms.** `ne_iff_pred_separates`, `ne_iff_irrefl_related`, `ne_iff_readout`, `ne_iff_bool_embeds`; at the level of a carrier, `floor_supply_iff_bool_embeds` and `two_iff_bool_embeds`. None of the five is a weaker supply than another.
2. **Class 1: maps.** `ne_reflected`, `atMostOne_image`, `atMostOne_of_onto`, `two_of_onto`, `no_irrefl_related_of_atMostOne`.
3. **Class 2: properties kept along the morphisms of DER-102.** `loop_terminal`, `one_point_quotient`, `two_reflected_by_hom`, `forward_property_holds_of_loop`, `two_not_from_forward_property`.
4. **Class 3: type formers.** `interp_atMostOne`, `no_floor_on_code`, `atMostOne_subtype`, `atMostOne_quot`, `atMostOne_sigma`, `atMostOne_pi`. Where it stops: `sum_two`, `option_two`, `bool_two`, `prop_two`, and `unit_ne_empty` one level up.
5. **A supply swap.** `propSetting_a`: reading A on `Prop` uses `False ≠ True` and no inductive two-point type. `label_ends_irrefl_iff`, `label_ends_need_two`: unshared ends over a label sort need two distinct labels.
6. **Reading into the host Bool.** `boolSeparation_wlem`, `boolSeparation_of_boolComp`, `bool_separates_of_decidableEq`.

### 1.6 What is forced and what is admitted

**Forced, given the admissions.** Given the host: the equivalence of the five forms; in each of the three comparison classes, that a supply with at most one point yields carriers with at most one point, and that no kept property implies distinct designated points.

**Admitted.** The comparison classes themselves (all maps; properties kept along `Hom`; the formers of `Code` with subtype, quotient, Σ and Π). The host facts `sum_two`, `prop_two`, `bool_two`, `option_two` are derived in the host without axioms and are where two-ness is borrowed from.

### 1.7 What this node does not show

- **Two-ness is not derived from less.** `propSetting_a` replaces the host `Bool` by the host's `False ≠ True`; that is a swap of supply.
- **OPEN (proposed OWE-201):** it is not shown that every construction of the host outside the three classes fails to produce two points from a supply with at most one. The three places where the closure stops are host facts; the module does not say there are no others. A host-wide statement would be about the host's syntax or models and is not stated in Lean here.
- Class 2 concerns properties kept in the forward direction along `Hom` only. Properties reflected along `Hom` can imply two-ness (`two_reflected_by_hom` is one).
- `boolSeparation_wlem` is one direction; the converse from `WLEM` is not carried (it would again need a choice of function).
- No minimum or lower bound is claimed. That something occurred is not stated.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `WitnessedDifference.TwonessSupply`, file `fm/lean/Math/WitnessedDifference/TwonessSupply.lean`.
- **Imports**: `WitnessedDifference.LocatedCellPrices`. No Mathlib.
- **Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_twoness_supply_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`. Generated and then checked with `--verify-receipt` on 2026-11-12.
- **Source hash in the receipt**: `512c2c6d699e2440782dc56234a172a615f4ce3adb3a77ec6d8cae3416dbab57` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 34 theorems of the module; all 34 are listed in the front matter.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module by script, up to the `:=` (or the first pattern-matching arm) that begins each proof.

```lean
theorem ne_iff_pred_separates {X : Type} (a b : X) :
    a ≠ b ↔ ∃ p : X → Prop, p a ∧ ¬ p b

theorem ne_iff_irrefl_related {X : Type} (a b : X) :
    a ≠ b ↔ ∃ r : X → X → Prop, Irrefl r ∧ r a b

theorem ne_iff_readout {X : Type} (a b : X) :
    a ≠ b ↔ ∃ (V : Type) (f : X → V), f a ≠ f b

theorem ne_iff_bool_embeds {X : Type} (a b : X) :
    a ≠ b ↔ ∃ e : Bool → X, e false = a ∧ e true = b ∧ ∀ u v, e u = e v → u = v

theorem floor_supply_iff_bool_embeds (X : Type) :
    (∃ r : X → X → Prop, Irrefl r ∧ ∃ a b, r a b) ↔
      ∃ e : Bool → X, ∀ u v, e u = e v → u = v

theorem atMostOne_of_onto {X Y : Type} (h : AtMostOne X) (f : X → Y)
    (hf : ∀ y, ∃ x, f x = y) : AtMostOne Y

theorem two_of_onto {X Y : Type} (f : X → Y) (hf : ∀ y, ∃ x, f x = y) : Two Y → Two X

theorem loop_terminal (S : PtdRel) : ∃ h : Hom S loop, ∀ h' : Hom S loop, h' = h

theorem one_point_quotient (S : PtdRel) :
    ∃ h : Hom S loop, (∀ y : loop.X, ∃ x, h.f x = y) ∧ AtMostOne loop.X ∧ loop.a = loop.b

theorem two_reflected_by_hom {S T : PtdRel} (h : Hom S T) : T.a ≠ T.b → S.a ≠ S.b

theorem forward_property_holds_of_loop (Φ : PtdRel → Prop)
    (hΦ : ∀ S T : PtdRel, Nonempty (Hom S T) → Φ S → Φ T) (S : PtdRel) (h : Φ S) : Φ loop

theorem two_not_from_forward_property :
    ¬ ∃ Φ : PtdRel → Prop, (∀ S T : PtdRel, Nonempty (Hom S T) → Φ S → Φ T) ∧
      (∃ S, Φ S) ∧ ∀ S, Φ S → S.a ≠ S.b

theorem interp_atMostOne (X : Type) (h : AtMostOne X) : ∀ c : Code, AtMostOne (c.interp X)

theorem no_floor_on_code (X : Type) (h : AtMostOne X) (c : Code)
    (r : c.interp X → c.interp X → Prop) (hi : Irrefl r) (a b : c.interp X) : ¬ r a b

theorem atMostOne_subtype {X : Type} (h : AtMostOne X) (p : X → Prop) :
    AtMostOne { x : X // p x }

theorem atMostOne_quot {X : Type} (h : AtMostOne X) (r : X → X → Prop) : AtMostOne (Quot r)

theorem atMostOne_sigma {X : Type} (h : AtMostOne X) (B : X → Type)
    (hB : ∀ x, AtMostOne (B x)) : AtMostOne (Σ x, B x)

theorem atMostOne_pi (X : Type) (B : X → Type) (hB : ∀ x, AtMostOne (B x)) :
    AtMostOne (∀ x, B x)

theorem sum_two : Two (Unit ⊕ Unit)

theorem prop_two : Two Prop

theorem unit_ne_empty : Unit ≠ Empty

theorem propSetting_a : A propSetting

theorem label_ends_irrefl_iff {Oc E : Type} (e0 e1 : E) :
    Irrefl (qRel (fun o : Oc => (o, e0)) (fun o : Oc => (o, e1))) ↔ (Nonempty Oc → e0 ≠ e1)

theorem boolSeparation_wlem : BoolSeparation → WLEM

theorem boolSeparation_of_boolComp : BoolComp → BoolSeparation
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `Quot.sound`, `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem of the module depends on `Classical.choice` or `sorryAx`.

- **No axioms** (29): `not_two_of_atMostOne`, `ne_iff_pred_separates`, `ne_iff_irrefl_related`, `ne_iff_readout`, `ne_iff_bool_embeds`, `floor_supply_iff_bool_embeds`, `two_iff_bool_embeds`, `ne_reflected`, `atMostOne_image`, `atMostOne_of_onto`, `two_of_onto`, `no_irrefl_related_of_atMostOne`, `one_point_quotient`, `two_reflected_by_hom`, `forward_property_holds_of_loop`, `two_not_from_forward_property`, `atMostOne_subtype`, `atMostOne_quot`, `atMostOne_sigma`, `sum_two`, `option_two`, `bool_two`, `prop_two`, `unit_ne_empty`, `propSetting_a`, `label_ends_irrefl_iff`, `label_ends_need_two`, `boolSeparation_of_boolComp`, `bool_separates_of_decidableEq`
- **`Quot.sound`** (4): `loop_terminal`, `interp_atMostOne`, `no_floor_on_code`, `atMostOne_pi`
- **`propext`** (1): `boolSeparation_wlem`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node

- `scripts/check_primitive_difference.py --module WitnessedDifference.TwonessSupply`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `tests/test_twoness_supply_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`. Run on 2026-11-12: the original compiles and every mutant fails.
- Rust, finite instances only: `der_401` in `code/rust/math/information_theory/supply.rs`, tests `der_401_*`: the five forms on every pair of carriers with at most 3 points; `floor_supply_iff_bool_embeds` for 0 to 3 points; maps between carriers of at most 3 points; the collapse of every pointed witnessed relation on at most 3 points; the closure under the coded formers to depth 2 and under subtypes, by cardinality; `label_ends_irrefl_iff` for up to 2 occurrences and 3 labels. Class 2 as a statement over all properties is not mirrored. Run with `cargo test --test spine_supply`. On a finite carrier every relation is decidable, so these checks say nothing about the logical principles over arbitrary types; the Lean module is the derivation.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the Rust computations are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/genesis_and_sn.py` and its tiers). That harness does not compute any statement of this node. The checks that bear on this node are those of 3.1 and the receipt of §2. Until the node is registered in `dag/derivation_dag.json` the audit cannot match this paper's id.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a listed theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `Quot.sound`, `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.7.

### 4.2 Negative controls and countermodels

- `sum_two`, `option_two`, `bool_two`, `prop_two`: the closure of class 3 fails as soon as one of these formers is added, so the list of formers in `interp_atMostOne` cannot be extended by them.
- `two_reflected_by_hom`: inequality of the designated points is reflected, so the direction in class 2 matters.
- `bool_separates_of_decidableEq`: at one carrier with decidable equality the Boolean readout costs nothing.
- Statement mutations: `tests/test_twoness_supply_mutations.py`, 7 mutants (among them: form 3 without irreflexivity, `Unit` coded as `Bool`, a product in place of the sum, label ends without an occurrence); each must fail to compile.

### 4.3 DAG edges (proposed)

Parents (edges into this node):

- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). Lean core host admission S0; the two-point facts at which the closure stops are host facts.
- `OWE-02` (requires_admission; OWED): Inhabited Off-Diagonal Mark Witness (S1). The off-diagonal pair is the supply whose five equivalent forms the node states.
- `DER-102` (derives; DERIVED): Pointed Initiality: Unique Maps from the Oriented Two-Point Witness. Uses `PtdRel`, `Hom`, `loop`, `hom_ext`; comparison class 2 is the class of morphisms of that node.
- `DER-103` (derives; DERIVED): Nine Readings of One Primitive Difference: Implication Matrix with Four OPEN Located Cells. Uses `Setting`, reading `A` and `Irrefl`.
- `DER-331` (derives; DERIVED): The Pointing Floor: the Least Relation on a Supplied Pair, Two Independence Pairs, and Reading A from One Occurrence Token with Unshared Ends. Uses `edge`, `edge_holds`, `edge_irrefl_iff`, `qRel`; generalises the unshared-ends construction to a label sort.
- `DER-333` (derives; DERIVED): The Beginning as One Occurrence with Unglued Ends: Support, Re-Housing, Initiality in the Class of DER-102, and What Its Bill Leaves Open. Related: `not_forced_of_model` and the bill of the one-occurrence object; not restated.
- `DER-45` (derives; DERIVED): Witnessed-Difference Primitive Terms Floor, Non-Empty Token Supply Requirement, and No-Phantom-Reduction Witnesses. Related: `instance_without_law_allows_singleton`, `law_without_instance_allows_singleton`; not restated.
- `DER-90` (derives; DERIVED): Apartness Schema Prices: Cotransitivity is WLEM, Stability is DNE, Locatedness Implies WLEM. Uses the definition `WLEM`.
- `DER-400` (derives; proposed): Proposed node of this slice. Uses `BoolComp` for `boolSeparation_of_boolComp`.

Children (edges out of this node):

- `OWE-201` (motivates_bridge; proposed OWED): Two-ness outside the three comparison classes: a host-wide statement (a syntactic universe with all formers, or a parametricity argument) is not carried.
