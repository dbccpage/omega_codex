---
id: "DER-331"
code: "WIR-POINTING-FLOOR-ONE-TOKEN-READING-A"
title: "The Pointing Floor: the Least Relation on a Supplied Pair, Two Independence Pairs, and Reading A from One Occurrence Token with Unshared Ends"
stage: "01_pregenesis"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
uuid: "f1fd6139-a9a6-5c5d-9555-ec8b4c06a188"
spine_rung: "1"
dag_layer: "1_PRE_SEAL_MARK_AND_TORSOR"
parents:
  - "OWE-01"
  - "DER-103"
  - "DER-102"
children:
  - "DER-333"
ledger_rows:
  - "N03"
  - "N05"
lean_module: "WitnessedDifference.PointingFloor"
lean_file: "fm/lean/Math/WitnessedDifference/PointingFloor.lean"
receipt: "dag/derivations/01_pregenesis/evidence_lean_receipts_wdp_pointing_floor_verification.json"
lean_theorems:
  - "edge_holds"
  - "edge_least"
  - "edge_irrefl_iff"
  - "edge_oneway_iff"
  - "irrefl_iff_no_loop_map"
  - "pointing_of_single_edge"
  - "rebuild_a_iff"
  - "rebuild_oneway_iff"
  - "oLoop_oneway"
  - "oLoop_not_a"
  - "oLoop_d"
  - "d2_no_back"
  - "d2Bare_oneway"
  - "d2Bare_d"
  - "k5_padoa"
  - "k5_padoa_off_diagonal"
  - "path_irrefl"
  - "path_no_edge_from_two"
  - "path_no_edge_into_zero"
  - "k2_padoa"
  - "quiver_token"
  - "quiver_irrefl_iff"
  - "own_ends_noloop"
  - "own_ends_bit_readout"
  - "own_ends_a_o"
  - "quiver_is_glued"
  - "irrefl_iff_glue_separates"
  - "not_ne_self"
  - "deck_invol"
  - "deck_fixed_point_free"
  - "half_symm"
  - "half_never_oneway"
  - "half_irrefl_iff"
  - "half_self_irrefl_iff"
  - "half_a"
  - "half_law_allows_reflexive"
  - "half_of_quiver"
  - "quiver_reverse_iff"
  - "half_reverse_iff"
  - "fwd_rev_quiver_differ"
  - "direction_not_recovered"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g07/bin/check_pointing_floor.rs"
  - "code/rust/checks/checks_g07/tests/test_check_pointing_floor.rs"
  - "code/rust/checks/checks_g08/tests/test_pointing_floor_mutations.rs"
  - "code/rust/tests/spine/floor.rs"
rust_oracle: "code/rust/math/information_theory/floor.rs"
test_tiers:
  unit: "code/rust/tests/spine/floor.rs"
  integration: "code/rust/tests/spine/floor.rs"
  e2e: "code/rust/tests/spine/floor.rs"
  mutation: "code/rust/checks/checks_g08/tests/test_pointing_floor_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-331: The Pointing Floor: the Least Relation on a Supplied Pair, Two Independence Pairs, and Reading A from One Occurrence Token with Unshared Ends

- **Statement** Given a supplied pair `(a, b)`, the least relation generated on those points satisfies irreflexivity iff `a ≠ b` (`edge_irrefl_iff`, `edge_least`), recovers one-way separation (`edge_oneway_iff`), and identifies with the pointing-floor rebuild (`rebuild_a_iff`, `rebuild_oneway_iff`). Padoa independence pairs (`k5_padoa`, `k2_padoa`) separate irreflexivity, symmetry, and orientation; unshared-end tokens (`quiver_token`, `own_ends_noloop`) read `A` directly, whereas symmetric half-quotients (`half_of_quiver`) obey `half_never_oneway` and lose edge direction (`direction_not_recovered`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` (`OWE-01`), extending `DER-102` and `DER-103`. Holds on finite pointed carriers with explicit pair data `(a, b)` or occurrence quiver tokens and declared gluing.

- **Discharges / Extends** Establishes the minimal pointing-floor realization of `A` from a single occurrence token with unshared ends (`own_ends_a_o`), cleanly separates glued vs unglued ends (`irrefl_iff_glue_separates`), and feeds `DER-333`.

- **Counterexamples / Excluded Scope** Passing from a directed quiver to its symmetric half-relation loses direction (`fwd_rev_quiver_differ`, `direction_not_recovered`) and permits reflexive states (`half_law_allows_reflexive`); gluing endpoints creates a self-loop (`quiver_irrefl_iff`) failing `A`.

- **Lean / Rust / Receipt Pointers** [PointingFloor Lean](../../../fm/lean/Math/WitnessedDifference/PointingFloor.lean) · [Lean receipt](evidence_lean_receipts_wdp_pointing_floor_verification.json) · [Rust primitive check](../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs) · [Rust mutation tests](../../../code/rust/checks/checks_g08/tests/test_pointing_floor_mutations.rs) · [Rust spine floor tests](../../../code/rust/tests/spine/floor.rs)

countermodel: Forward and reverse quivers project to the same symmetric `half_of_quiver` relation (`fwd_rev_quiver_differ`, `direction_not_recovered`), and gluing the unshared ends of a token produces a reflexive loop (`quiver_irrefl_iff`, `oLoop_not_a`).

obstructs: Symmetric half-relations cannot recover arrow orientation, and glued endpoints cannot satisfy irreflexive distinction `A`.

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-331` (`WIR-POINTING-FLOOR-ONE-TOKEN-READING-A`), bucket `DERIVED`, status `LEAN4_AND_PYTHON_VERIFIED`, DAG layer `1_PRE_SEAL_MARK_AND_TORSOR`. In `../08_spine/codex_spine.md` it is a derived node of rung 1 (Floor).

- **Layer of the claim**: formal distinctions only; none is an operational specification or a performed witnessing. A token is a term of a supplied sort, and that something occurred is not stated.
- **Source**: Sections C, D and F and the statement `k5_padoa` of `lean4/Handoffs/InvolutionPrimitive/WirPrimitiveChecks.lean`, the check file of the referee answer of 2026-11-11, taken over with their proofs. The module imports `WitnessedDifference.NineReadings` (DER-103) and `WitnessedDifference.PointedInitiality` (DER-102). No legacy repository is reconstructed.

### 1.2 Statement as registered in the DAG

The statement field of the node in `dag/derivation_dag.json`, verbatim:

> In fm/lean/Math/WitnessedDifference/PointingFloor.lean (sections C, D and F and the statement k5_padoa of lean4/Handoffs/InvolutionPrimitive/WirPrimitiveChecks.lean, the check file of the referee answer of 2026-11-11, taken over with their proofs; formal distinctions only, none an operational specification or a performed witnessing; a token is a term of a supplied sort, and that something occurred is not stated). (1) For a carrier and an ordered pair (a, b), the relation edge a b that relates a to b and nothing else is contained in every relation relating a to b (edge_least, edge_holds); its irreflexivity, the absence of the edge back, and a != b are one proposition (edge_irrefl_iff, edge_oneway_iff); so reading A of DER-103 holds of the setting rebuilt from carrier and pair exactly when a != b, and likewise the one-way property (rebuild_a_iff, rebuild_oneway_iff). (2) The pointing is not fixed by carrier, relation and irreflexivity: the path 0 -> 1 -> 2 pointed at its first and at its second edge shares all three and has no morphism of DER-102 in either direction (k2_padoa). (3) Irreflexivity is not recovered from the asserted edge, endpoint inequality and one-way-ness together: two settings on Fin 2 with the same pointing have all three, one with a loop and one without, and their relations differ at one diagonal place only (k5_padoa, k5_padoa_off_diagonal). (4) For a quiver (a sort of occurrences with source and target maps) the relation 'some occurrence runs from x to y' is irreflexive exactly when no occurrence has equal source and target (quiver_irrefl_iff). With unshared ends, vertex sort Oc x Bool, given the S0 host with Bool, an occurrence sort and one token, no additional relation or pointing need be supplied for this constructed setting to have reading A and the one-way property (own_ends_a_o); the inequality used is false != true of the host (own_ends_noloop, own_ends_bit_readout). Every quiver relation is the image of the unshared-ends relation under the gluing of ends, and irreflexivity says the gluing never joins the two ends of one occurrence (quiver_is_glued, irrefl_iff_glue_separates). (5) For half-occurrences with a partner map, the involution law makes the relation symmetric and excludes a one-way pair (half_symm, half_never_oneway); with the halves as vertices irreflexivity is fixed-point-freeness (half_self_irrefl_iff), which gives reading A without the involution law (half_a) and which the involution law alone does not give (half_law_allows_reflexive). The swap of the two unshared ends is a fixed-point-free involution, and its half relation is the symmetric closure of the quiver relation (deck_invol, deck_fixed_point_free, half_of_quiver). The half relation does not determine the direction: a quiver and its reverse have the same half relation (quiver_reverse_iff, half_reverse_iff), and the one-occurrence quiver from false to true on Bool and its reverse have quiver relations that are not equivalent (fwd_rev_quiver_differ, direction_not_recovered). Admissions: S0_lean_core_host, including Bool with two distinct constructors; the carrier, the ordered pair and a != b of items 1 to 3 enter as parameters and hypotheses or as concrete Fin fixtures, and the sort Oc with one term in items 4 and 5 as parameters, with the unshared-ends representation Oc x Bool as a chosen definition; own_ends_a_o is a conditional sufficiency statement and not a construction of two-ness, of an occurrence or of the representation. Not claimed: any minimum (no comparison class or cost measure is fixed under which one token is least); a derivation of two-ness; the pointing of a single-edge relation as data (pointing_of_single_edge is the propositional half); a formulation of irreflexivity without a readout; the Bool-valued relation and its price (OWE-44); the one-way property as a tenth reading of DER-103.

### 1.3 What is supplied

Admissions named on the node and the owed node that provides each (admissions catalog of the DAG):

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).

Supplied in the statements themselves, without a catalog key:

- `Bool` with two distinct constructors, as part of the host. The inequality used for the unshared ends is `false ≠ true` of the host (`own_ends_noloop`, `own_ends_bit_readout`).
- For items 1 to 3: the carrier, the ordered pair `(a, b)` and `a ≠ b`, which enter as parameters and hypotheses or as concrete `Fin` fixtures.
- For items 4 and 5: an occurrence sort `Oc` with one term, as parameters, and the unshared-ends representation `Oc × Bool` as a chosen definition.
- For item 5: a sort of half-occurrences with a partner map; the involution law and fixed-point-freeness enter as hypotheses where named.

### 1.4 Definitions

- `edge a b` is the relation `fun x y => x = a ∧ y = b`.
- `rebuild X a b` is the `Setting` of DER-103 with carrier `X`, relation `edge a b`, points `a`, `b`, and empty retention, protection and operation data. `OneWay S := S.r S.a S.b ∧ ¬ S.r S.b S.a`.
- `qRel s t`, for end maps `s t : Oc → V`, relates `x` to `y` when `∃ o, s o = x ∧ t o = y` (some occurrence runs from `x` to `y`).
- Unshared ends: `endS o := (o, false)` and `endT o := (o, true)` in `Oc × Bool`; `ownEndsSetting Oc o` is the `Setting` on `Oc × Bool` with relation `qRel endS endT`, pointed at the two ends of the token `o`.
- `glue s t p := cond p.2 (t p.1) (s p.1)` sends an unshared end to the vertex it is glued to.
- `deck p := (p.1, !p.2)` swaps the two ends of an occurrence.
- `hRel i v`, for a partner map `i : H → H` and a vertex map `v : H → V`, relates `x` to `y` when `∃ h, v h = x ∧ v (i h) = y`.
- Fixtures: `loopR` and `oLoop` on `Fin 2`, `pathR`, `path01`, `path12` on `Fin 3`, `fwdS`, `fwdT` on `Unit → Bool`.

### 1.5 Results

1. **The least relation on a supplied pair.** `edge a b` relates `a` to `b` (`edge_holds`) and is contained in every relation that relates `a` to `b` (`edge_least`). Its irreflexivity, the absence of the edge back, and `a ≠ b` are one proposition: `Irrefl (edge a b) ↔ a ≠ b` (`edge_irrefl_iff`) and `¬ edge a b b a ↔ a ≠ b` (`edge_oneway_iff`). So reading A of DER-103 holds of the rebuilt setting exactly when `a ≠ b`, and likewise the one-way property (`rebuild_a_iff`, `rebuild_oneway_iff`). `irrefl_iff_no_loop_map` restates irreflexivity as the absence of a relation-respecting map from `Unit`; `pointing_of_single_edge` is the propositional half of recovering the pointing from a single-edge relation.
2. **The pointing is not fixed by carrier, relation and irreflexivity.** The path 0 → 1 → 2 pointed at its first edge and at its second edge has the same carrier, the same relation and irreflexivity, and there is no morphism of DER-102 in either direction (`k2_padoa`, with `path_irrefl`, `path_no_edge_from_two`, `path_no_edge_into_zero`).
3. **Irreflexivity is not recovered from the edge, endpoint inequality and one-way-ness.** `oLoop` and `d2Bare` on `Fin 2` have the same carrier and pointing and both have W, D and the one-way property; `oLoop` has a loop and fails A, `d2Bare` has A (`k5_padoa`, with `oLoop_oneway`, `oLoop_not_a`, `oLoop_d`, `d2_no_back`, `d2Bare_oneway`, `d2Bare_d`). Off the diagonal the two relations agree (`k5_padoa_off_diagonal`).
4. **Quivers and unshared ends.** `Irrefl (qRel s t) ↔ ∀ o, s o ≠ t o` (`quiver_irrefl_iff`, with `quiver_token`). With unshared ends, given the host with `Bool`, an occurrence sort and one token, the constructed setting has reading A and the one-way property: `A (ownEndsSetting Oc o) ∧ OneWay (ownEndsSetting Oc o)` (`own_ends_a_o`). Every quiver relation is the image of the unshared-ends relation under `glue` (`quiver_is_glued`), and irreflexivity says the gluing never joins the two ends of one occurrence (`irrefl_iff_glue_separates`).
5. **Half-occurrences.** Under the involution law `i (i h) = h` the half relation is symmetric and no pair is one-way (`half_symm`, `half_never_oneway`). `Irrefl (hRel i v) ↔ ∀ h, v h ≠ v (i h)` (`half_irrefl_iff`); with the halves as vertices this is fixed-point-freeness (`half_self_irrefl_iff`), which gives reading A without the involution law (`half_a`), and which the involution law alone does not give (`half_law_allows_reflexive`: the identity is an involution and its half relation is reflexive). The swap `deck` is a fixed-point-free involution (`deck_invol`, `deck_fixed_point_free`, `not_ne_self`), and its half relation is the symmetric closure of the quiver relation (`half_of_quiver`). The half relation does not determine the direction: a quiver and its reverse have the same half relation (`quiver_reverse_iff`, `half_reverse_iff`), while the one-occurrence quiver from `false` to `true` and its reverse have quiver relations that are not equivalent (`fwd_rev_quiver_differ`, `direction_not_recovered`).

### 1.6 What is forced and what is admitted

**Forced, given the admissions.** Given the host: item 1 for every carrier and pair; the independence statements of items 2 and 3 on their fixtures; the equivalences of items 4 and 5 for every sort and every pair of end maps or partner map. `own_ends_a_o` is forced once an occurrence sort and one of its terms are supplied: no additional relation or pointing has to be supplied for that constructed setting.

**Admitted.** The carrier, the pair and `a ≠ b` (items 1 to 3); the occurrence sort and its token; the unshared-ends representation `Oc × Bool`, which is a chosen definition; the two constructors of `Bool`. `own_ends_a_o` is a conditional sufficiency statement. It is not a construction of two-ness, of an occurrence, or of the representation.

### 1.7 What this node does not show

As listed in the DAG statement, the node does not claim:

- any minimum: no comparison class and no cost measure is fixed under which one token is least;
- a derivation of two-ness (the inequality used is the host's `false ≠ true`);
- the pointing of a single-edge relation as data (`pointing_of_single_edge` is the propositional half only);
- a formulation of irreflexivity without a readout;
- the Bool-valued relation and its price (OWE-44);
- the one-way property as a tenth reading of DER-103.

"Floor" in the title names the least relation of item 1 (least under containment among relations relating `a` to `b` on a fixed carrier). It is not a lower bound on a cost.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `WitnessedDifference.PointingFloor`, file `fm/lean/Math/WitnessedDifference/PointingFloor.lean`.
- **Imports**: `WitnessedDifference.NineReadings`, `WitnessedDifference.PointedInitiality`. No Mathlib.
- **Receipt**: `dag/derivations/01_pregenesis/evidence_lean_receipts_wdp_pointing_floor_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`.
- **Source hash in the receipt**: `d5951b61764ce8df872c37b3ed29f73bf692c1c8ecaf9079dd8cbedde1207b85` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 41 theorems of the module; 41 are bound to this node in the DAG.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module, up to the `:=` that begins each proof.

```lean
theorem edge_least {X : Type} (r : X → X → Prop) (a b : X) (h : r a b) :
    ∀ x y, edge a b x y → r x y

theorem edge_irrefl_iff {X : Type} (a b : X) : Irrefl (edge a b) ↔ a ≠ b

theorem rebuild_a_iff (X : Type) (a b : X) : A (rebuild X a b) ↔ a ≠ b

theorem k2_padoa :
    path01.X = path12.X ∧ path01.r = path12.r ∧ Irrefl path01.r ∧
    ¬ Nonempty (Hom path01 path12) ∧ ¬ Nonempty (Hom path12 path01)

theorem k5_padoa :
    (W oLoop ∧ D oLoop ∧ OneWay oLoop ∧ ¬ A oLoop) ∧
    (W d2Bare ∧ D d2Bare ∧ OneWay d2Bare ∧ A d2Bare) ∧
    oLoop.X = d2Bare.X ∧ oLoop.a = d2Bare.a ∧ oLoop.b = d2Bare.b

theorem quiver_irrefl_iff {Oc V : Type} (s t : Oc → V) :
    Irrefl (qRel s t) ↔ ∀ o, s o ≠ t o

theorem own_ends_a_o (Oc : Type) (o : Oc) :
    A (ownEndsSetting Oc o) ∧ OneWay (ownEndsSetting Oc o)

theorem quiver_is_glued {Oc V : Type} (s t : Oc → V) (x y : V) :
    qRel s t x y ↔ ∃ u v, qRel endS endT u v ∧ glue s t u = x ∧ glue s t v = y

theorem half_never_oneway {H V : Type} (i : H → H) (v : H → V) (hinv : ∀ h, i (i h) = h) :
    ¬ ∃ a b, hRel i v a b ∧ ¬ hRel i v b a

theorem half_self_irrefl_iff {H : Type} (i : H → H) :
    Irrefl (hRel i (fun h => h)) ↔ ∀ h, i h ≠ h

theorem direction_not_recovered :
    (∀ x y, hRel deck (glue fwdS fwdT) x y ↔ hRel deck (glue fwdT fwdS) x y) ∧
    ¬ (∀ x y, qRel fwdS fwdT x y ↔ qRel fwdT fwdS x y)
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem bound to this node depends on `Classical.choice` or `sorryAx`.

- **No axioms** (29): `edge_holds`, `edge_least`, `edge_irrefl_iff`, `edge_oneway_iff`, `irrefl_iff_no_loop_map`, `pointing_of_single_edge`, `rebuild_a_iff`, `rebuild_oneway_iff`, `quiver_token`, `quiver_irrefl_iff`, `own_ends_noloop`, `own_ends_bit_readout`, `own_ends_a_o`, `quiver_is_glued`, `irrefl_iff_glue_separates`, `not_ne_self`, `deck_invol`, `deck_fixed_point_free`, `half_symm`, `half_never_oneway`, `half_irrefl_iff`, `half_self_irrefl_iff`, `half_a`, `half_law_allows_reflexive`, `half_of_quiver`, `quiver_reverse_iff`, `half_reverse_iff`, `fwd_rev_quiver_differ`, `direction_not_recovered`
- **`propext`** (12): `oLoop_oneway`, `oLoop_not_a`, `oLoop_d`, `d2_no_back`, `d2Bare_oneway`, `d2Bare_d`, `k5_padoa`, `k5_padoa_off_diagonal`, `path_irrefl`, `path_no_edge_from_two`, `path_no_edge_into_zero`, `k2_padoa`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node in the DAG

- `scripts/check_primitive_difference.py`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `scripts/check_pointing_floor.py`: finite computation, standard library only, independent of the Lean module (see §4.2).
- `tests/test_check_pointing_floor.py`: unit tests of the finite-computation script of the same name.
- `tests/test_pointing_floor_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the finite computations, where present, are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/genesis_and_sn.py` and its tiers). That harness does not compute any statement of this node: a search of `code/` for the module name `PointingFloor` finds nothing. The checks that bear on this node are those of 3.1 and the receipt of §2.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a bound theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.7.

### 4.2 Negative controls and countermodels

- `k2_padoa` and `k5_padoa` are independence pairs in the Padoa style: two fixtures agree on the listed data and differ on the datum in question.
- `half_law_allows_reflexive` is the control on `half_a`: the involution law without fixed-point-freeness admits a reflexive half relation.
- `direction_not_recovered` is the control on reading the quiver direction from the half relation.
- Finite computation independent of Lean: `scripts/check_pointing_floor.py` enumerates relations, maps, quivers and partner maps on carriers of size 1 to 3 (tested by `tests/test_check_pointing_floor.py`).
- Statement mutations: `tests/test_pointing_floor_mutations.py`; each mutant must fail to compile.

### 4.3 DAG edges

Parents (edges into this node):

- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). Lean 4.33 core is the host logic (S0_lean_core_host); the two distinct constructors of Bool are the inequality of the unshared ends.
- `DER-103` (derives; DERIVED): Nine Readings of One Primitive Difference: Implication Matrix with Four OPEN Located Cells. imports NineReadings and uses Setting, the readings W, A and D, D_iff_ne and the fixture d2Bare: the rebuilt, unshared-ends and half-occurrence settings are Settings and the statements are about reading A
- `DER-102` (derives; DERIVED): Pointed Initiality: Unique Maps from the Oriented Two-Point Witness. imports PointedInitiality and uses PtdRel and Hom: the independence of the pointing is stated as the absence of a morphism between two pointed relations

Children (edges out of this node):

- `DER-333` (derives; DERIVED): The Beginning as One Occurrence with Unglued Ends: Support, Re-Housing, Initiality in the Class of DER-102, and What Its Bill Leaves Open. imports PointingFloor and uses qRel, endS, endT, glue, quiver_token, quiver_irrefl_iff and own_ends_noloop: support, re-housing and the one-occurrence object are stated for the quiver relation and the unglued-ends representation defined there
