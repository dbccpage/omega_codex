---
id: "DER-102"
code: "L57-POINTED-INITIALITY-UNIQUE-MAPS-FROM-D2"
title: "Pointed Initiality: Unique Maps from the Oriented Two-Point Witness"
stage: "01_pregenesis"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
uuid: "4fdc443f-5aad-580d-a7b5-425ece47d786"
spine_rung: "1"
dag_layer: "1_PRE_SEAL_MARK_AND_TORSOR"
parents:
  - "OWE-01"
  - "DER-02"
children:
  - "DER-331"
  - "DER-335"
  - "DER-333"
ledger_rows:
  - "N03"
  - "N05"
lean_module: "WitnessedDifference.PointedInitiality"
lean_file: "fm/lean/PointedInitiality.lean"
receipt: "dag/derivations/01_pregenesis/evidence_lean_receipts_wdp_pointed_initiality_verification.json"
lean_theorems:
  - "hom_ext"
  - "d2_initial"
  - "initial_unique"
  - "initial_unique_endo"
  - "d2_unique_endo"
  - "d2_map_not_injective_into_loop"
  - "d2_map_injective"
  - "s2_no_hom_to_d2"
  - "s2_not_initial"
  - "wideHomA_ne_wideHomB"
  - "larger_not_initial"
  - "wideObj_succ_two_distinct"
  - "pointed_rigid"
  - "swap_preserves_s2"
  - "swap_not_hom_s2"
  - "initial_carrier_bool"
  - "initial_toBool_unique"
  - "initial_a_ne_b"
  - "initial_edge_iff"
  - "wideObj_zero_initial"
  - "wideObj_zero_morphisms_equal"
  - "wideObj_initial_iff"
  - "wideObj_irrefl"
  - "ptd_on_every_larger_carrier"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_pointed_initiality_mutations.rs"
  - "code/rust/tests/spine/floor.rs"
rust_oracle: "code/rust/math/information_theory/floor.rs"
test_tiers:
  unit: "code/rust/tests/spine/floor.rs"
  integration: "code/rust/tests/spine/floor.rs"
  e2e: "code/rust/tests/spine/floor.rs"
  mutation: "code/rust/checks/checks_g10/tests/test_pointed_initiality_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-102: Pointed Initiality: Unique Maps from the Oriented Two-Point Witness

- **Statement** The oriented Boolean arrow has exactly one point- and relation-preserving map to every pointed witnessed relation. An irreflexive target makes that map injective. S2.2 shows the frozen and maintained definitions of initiality agree on every translated object.
- **Holds On (Terms)** DER-102 holds on `S0_lean_core_host`. Each object supplies a type, relation, two designated points and a related-pair term. Occurrence support, irreflexivity, an involution, an occupied orbit and a third-party licence each enter the statements that use them.
- **Discharges / Extends** The comparison transports maps and their uniqueness in both directions. Its separate orbit result identifies exactly when the archived flip on a carrier supplies the swap of a maintained `Ends` structure. The one-occurrence and triangle results give explicit examples for the support question. Note the legacy-statement correction preserved here: `wideObj 0` on `Fin 2` IS initial (`wideObj_zero_initial`), so `wideObj n` is initial iff `n = 0`.
- **Counterexamples / Excluded Scope** A loop target collapses the unique arrow map. Empty and four-point carriers both admit a fixed-point-free involution. The three-edge triangle covers every vertex and admits no proper Boolean coloring. Furthermore, the legacy claim that every structure produced by `ptd_on_every_larger_carrier` admits two distinct outgoing morphisms fails at `n = 0` (`wideObj 0` on `Fin 2` has a unique morphism to `d2`).
- **Lean / Rust / Receipt Pointers** [PointedInitiality Lean](../../../fm/lean/Aleph/0.0.2.0.0.PointedInitiality.lean) · [Lean receipt](evidence/lean_receipts/wdp_pointed_initiality_verification.json) · [Rust primitive check](../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs) · [Rust spine floor tests](../../../code/rust/tests/spine/floor.rs) · Historical Eschaton references: `lean4/OmegaCodexEschaton/PointedOccurrence.lean`, `lean4/OmegaCodexEschaton/PointedOccurrenceCompat.lean`, `education/004_u1_genesis/primitives/omega_codex_eschaton/Pointed_Occurrence.md`.

countermodel: Flipping the first Boolean coordinate of a pair leaves its second coordinate fixed. It divides the four values into two disjoint two-cycles.

obstructs: Having a fixed-point-free involution and an inhabitant cannot establish that a single pair covers the carrier.

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-102` (`L57-POINTED-INITIALITY-UNIQUE-MAPS-FROM-D2`), bucket `DERIVED`, status `LEAN4_AND_PYTHON_VERIFIED`, DAG layer `1_PRE_SEAL_MARK_AND_TORSOR`. In `../08_spine/codex_spine.md` it is a derived node of rung 1 (Floor).

- **Layer of the claim**: formal distinction. The DAG statement says: not an obstruction, operational specification or performed witnessing.
- **Source**: Core-only reconstruction of `19L57G1@217130a:lean4/Derivation/PrimitiveCats.lean` and `textbook/audit/probes/D/cats_probe.lean`. The module imports nothing; it does not import `TorsorAndOperations`.

### 1.2 Statement as registered in the DAG

The statement field of the node in `dag/derivation_dag.json`, verbatim:

> In fm/lean/PointedInitiality.lean (core-only reconstruction of 19L57G1@217130a:lean4/Derivation/PrimitiveCats.lean and textbook/audit/probes/D/cats_probe.lean; formal distinction, not an obstruction, operational specification or performed witnessing): objects are pointed witnessed relations (carrier, relation, two designated points, one asserted edge between them; named admitted signature) and morphisms preserve both points and the relation. The oriented two-point object d2 has exactly one morphism into every object, existence and uniqueness, with no irreflexivity assumed (d2_initial, d2_unique_endo); with irreflexivity the unique map is injective (d2_map_injective) and without it the one-point reflexive target collapses it (d2_map_not_injective_into_loop). The symmetric two-point object has no morphism to d2 and is not weakly initial (s2_no_hom_to_d2, s2_not_initial); wideObj (n+1) on Fin (n+3) has two distinct morphisms to d2 and is not initial (wideHomA_ne_wideHomB, larger_not_initial, wideObj_succ_two_distinct); the only endomorphism of d2 or of s2 is the identity, and the Bool swap preserves S2 but is not a morphism (pointed_rigid, swap_preserves_s2, swap_not_hom_s2). New relative to the source: the carrier of any initial object is in bijection with Bool by explicit inverse maps taken from the unique morphisms to and from d2, matching the designated points, with no choice (initial_carrier_bool, initial_unique_endo, initial_a_ne_b, initial_edge_iff, initial_toBool_unique). Correction to the legacy paper sentence that every structure from ptd_on_every_larger_carrier admits two distinct morphisms out: wideObj 0 on the two-point carrier Fin 2 is initial, so the sentence fails at n = 0, and wideObj n is initial exactly when n = 0 (wideObj_zero_initial, wideObj_zero_morphisms_equal, wideObj_initial_iff, wideObj_irrefl, ptd_on_every_larger_carrier). Differs from D2_initial_pointed in fm/lean/TorsorAndOperations.lean, which is existence only, on Bool relation tables, and needs R x x = false. Task for the cardinality statement: map uniquely into every object; comparison class: all pointed witnessed relations on Type; no cost measure. Left out: faithful-presentation category of bigObj3, irreflexive and symmetric full subcategories, d2Swap_initial.

### 1.3 What is supplied

Admissions named on the node and the owed node that provides each (admissions catalog of the DAG):

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).

Supplied in the statements themselves, without a catalog key:

- The signature of a pointed witnessed relation: a carrier, a relation, two designated points and one asserted edge between them (`PtdRel`). The DAG statement calls this a named admitted signature. The pointing and the asserted pair are data of every object and are not derived.
- The choice of morphisms: maps that preserve both points and the relation (`Hom`). Other classes of maps are the subject of DER-335.
- The fixtures `d2`, `s2`, `loop` and `wideObj n`.

### 1.4 Definitions

- `PtdRel`: a type `X`, a relation `r : X → X → Prop`, points `a b : X` and a term `w : r a b`. Irreflexivity is not part of the structure, and `a = b` is allowed.
- `Hom P Q`: a map `f : P.X → Q.X` with `f P.a = Q.a`, `f P.b = Q.b` and `P.r x y → Q.r (f x) (f y)`.
- `Initial P := ∀ T : PtdRel, ∃ h : Hom P T, ∀ h' : Hom P T, h' = h`; `WeaklyInitial P := ∀ T, Nonempty (Hom P T)`.
- `D2 x y := x = false ∧ y = true` and `S2 x y := (x = false ∧ y = true) ∨ (x = true ∧ y = false)` on `Bool`; `d2` and `s2` are these relations pointed at `false`, `true`.
- `loop` is the one-point object on `Unit` with the full relation.
- `wideObj n` has carrier `Fin (n + 2)`, the single edge from 0 to 1, pointed at 0, 1.
- `Irrefl r := ∀ x, ¬ r x x`.

### 1.5 Results

1. **Initiality of the oriented two-point object.** `d2` has exactly one morphism into every pointed witnessed relation, existence and uniqueness, with no irreflexivity assumed of the target (`d2_initial`); its only endomorphism is the identity (`d2_unique_endo`). Morphisms out of any initial object agree (`initial_unique`, `initial_unique_endo`); `hom_ext` reduces equality of morphisms to equality of the underlying maps.
2. **Injectivity depends on irreflexivity.** If the target relation is irreflexive, every morphism from `d2` is injective (`d2_map_injective`). Into `loop` the unique morphism identifies `false` and `true` (`d2_map_not_injective_into_loop`).
3. **The symmetric pair.** There is no morphism from `s2` to `d2`, so `s2` is neither weakly initial nor initial (`s2_no_hom_to_d2`, `s2_not_initial`).
4. **Larger carriers.** `wideObj (n + 1)`, on `Fin (n + 3)`, has two distinct morphisms to `d2` and is not initial (`wideHomA_ne_wideHomB`, `larger_not_initial`, `wideObj_succ_two_distinct`).
5. **Rigidity.** The only endomorphism of `d2`, and of `s2`, is the identity; the Bool swap preserves `S2` and is not a morphism of `s2`, because it moves the points (`pointed_rigid`, `swap_preserves_s2`, `swap_not_hom_s2`).
6. **New relative to the source: the carrier of an initial object.** If `P` is initial, there are maps `toBool : P.X → Bool` and `ofBool : Bool → P.X`, inverse to each other, with `toBool P.a = false` and `toBool P.b = true` (`initial_carrier_bool`). They are taken from the unique morphisms to and from `d2`; no choice principle is used. Further, `P.a ≠ P.b` (`initial_a_ne_b`), `P.r x y ↔ x = P.a ∧ y = P.b` (`initial_edge_iff`), and a map to `Bool` that carries the points and the relation into `D2` is unique (`initial_toBool_unique`).
7. **Correction to a legacy sentence.** The legacy paper says every structure from `ptd_on_every_larger_carrier` admits two distinct morphisms out. `wideObj 0`, on the two-point carrier `Fin 2`, is initial (`wideObj_zero_initial`, `wideObj_zero_morphisms_equal`), so the sentence fails at `n = 0`. The exact statement is `Initial (wideObj n) ↔ n = 0` (`wideObj_initial_iff`). `wideObj_irrefl` and `ptd_on_every_larger_carrier` record that an irreflexive pointed relation exists on every `Fin (n + 2)`.

### 1.6 Task, comparison class and cost measure

The cardinality statement of item 6 is stated with its frame, as the DAG statement gives it. **Task**: map uniquely into every object. **Comparison class**: all pointed witnessed relations on `Type`, with the morphisms of this module. **Cost measure**: none. The statement is that an object meeting the task has a carrier in bijection with `Bool`; it is not a statement that two is least under some cost.

### 1.7 What is forced and what is admitted

**Forced, given the admissions.** Given the host and the declared signature and morphisms, items 1 to 7 hold with no further hypothesis. In particular the two-element carrier of an initial object (item 6) is a consequence of initiality in this class, by explicit inverse maps.

**Admitted.** The signature (carrier, relation, pointing, asserted pair), the class of morphisms, and irreflexivity where it appears as a hypothesis (`d2_map_injective`). The two distinct constructors of `Bool` are the host's.

### 1.8 What this node does not show

- A derivation of the pointing, of the asserted pair or of the signature. They are supplied.
- Initiality for any other class of maps (see DER-335) or any other class of objects.
- Left out of the reconstruction, as the DAG statement lists: the faithful-presentation category of `bigObj3`, the irreflexive and symmetric full subcategories, and `d2Swap_initial`.
- This node differs from `D2_initial_pointed` in `fm/lean/TorsorAndOperations.lean` (DER-02), which is existence only, on Bool relation tables, and needs `R x x = false`. Neither statement is derived from the other here.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `WitnessedDifference.PointedInitiality`, file `fm/lean/PointedInitiality.lean`.
- **Imports**: none (Lean core only). No Mathlib.
- **Receipt**: `dag/derivations/01_pregenesis/evidence_lean_receipts_wdp_pointed_initiality_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`.
- **Source hash in the receipt**: `24772d5e1cc4fed36d1f362fe41ae1d0feaea12d451db709f4bb12253d4dfd8a` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 24 theorems of the module; 24 are bound to this node in the DAG.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module, up to the `:=` that begins each proof.

```lean
theorem d2_initial : Initial d2

theorem d2_map_injective {T : PtdRel} (hT : Irrefl T.r) (h : Hom d2 T) :
    ∀ x y : Bool, h.f x = h.f y → x = y

theorem d2_map_not_injective_into_loop :
    ∃ h : Hom d2 loop, (∀ h' : Hom d2 loop, h' = h) ∧ ∃ x y : Bool, h.f x = h.f y ∧ x ≠ y

theorem s2_no_hom_to_d2 : ¬ Nonempty (Hom s2 d2)

theorem larger_not_initial (n : Nat) : ¬ Initial (wideObj (n + 1))

theorem initial_carrier_bool {P : PtdRel} (hP : Initial P) :
    ∃ (toBool : P.X → Bool) (ofBool : Bool → P.X),
      (∀ x, ofBool (toBool x) = x) ∧ (∀ y, toBool (ofBool y) = y) ∧
      toBool P.a = false ∧ toBool P.b = true

theorem initial_edge_iff {P : PtdRel} (hP : Initial P) (x y : P.X) :
    P.r x y ↔ x = P.a ∧ y = P.b

theorem wideObj_initial_iff (n : Nat) : Initial (wideObj n) ↔ n = 0
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `Quot.sound`, `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem bound to this node depends on `Classical.choice` or `sorryAx`.

- **No axioms** (8): `hom_ext`, `initial_unique`, `initial_unique_endo`, `d2_map_injective`, `s2_no_hom_to_d2`, `s2_not_initial`, `swap_not_hom_s2`, `initial_toBool_unique`
- **`Quot.sound`** (7): `d2_initial`, `d2_unique_endo`, `d2_map_not_injective_into_loop`, `pointed_rigid`, `initial_carrier_bool`, `initial_a_ne_b`, `initial_edge_iff`
- **`Quot.sound`, `propext`** (8): `wideHomA_ne_wideHomB`, `larger_not_initial`, `wideObj_succ_two_distinct`, `wideObj_zero_initial`, `wideObj_zero_morphisms_equal`, `wideObj_initial_iff`, `wideObj_irrefl`, `ptd_on_every_larger_carrier`
- **`propext`** (1): `swap_preserves_s2`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node in the DAG

- `scripts/check_primitive_difference.py`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `tests/test_pointed_initiality_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the finite computations, where present, are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/genesis_and_sn.py` and its tiers). That harness does not compute any statement of this node: a search of `code/` for the module name `PointedInitiality` finds nothing. The checks that bear on this node are those of 3.1 and the receipt of §2.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a bound theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `Quot.sound`, `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.8.

### 4.2 Negative controls and countermodels

- `d2_map_not_injective_into_loop` shows the irreflexivity hypothesis of `d2_map_injective` is used.
- `s2_not_initial` and `larger_not_initial` are the negative fixtures for the symmetric pair and for carriers above two points; `wideObj_zero_initial` is the control on the boundary case `n = 0`.
- `swap_not_hom_s2` shows that a relation-preserving map need not be a morphism once the points are part of the data.
- Statement mutations: `tests/test_pointed_initiality_mutations.py` (for example `d2_initial` restated for `s2`, or the direction of `s2_no_hom_to_d2` reversed); each mutant must fail to compile.

### 4.3 DAG edges

Parents (edges into this node):

- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). PointedInitiality requires the Lean core host S0_lean_core_host.
- `DER-02` (derives; DERIVED): Two-Position Relation Census, C2 Torsor Displacement, and Closure/Merger Algebra. DER-02 carries D2_initial_pointed (existence only, Bool tables, irreflexive targets); PointedInitiality restates the oriented two-point initiality as a unique map into all pointed witnessed relations without irreflexivity, standalone and without importing TorsorAndOperations.

Children (edges out of this node):

- `DER-331` (derives; DERIVED): The Pointing Floor: the Least Relation on a Supplied Pair, Two Independence Pairs, and Reading A from One Occurrence Token with Unshared Ends. imports PointedInitiality and uses PtdRel and Hom: the independence of the pointing is stated as the absence of a morphism between two pointed relations
- `DER-335` (derives; DERIVED): Morphism Classes and Initiality: Which of 32 Classes of Maps Leave a Two-Element Pointed Candidate with Exactly One Map into Every Object. imports PointedInitiality and uses its candidates D2 and S2 and its predicate Irrefl; two cells restate d2_initial and s2_no_hom_to_d2 in the unbundled form of the menu, and the conditions NE, I, S, the irreflexive object class and the classification over 32 classes are added; two equivalences tie those cells to the bundled statements of PointedInitiality
- `DER-333` (derives; DERIVED): The Beginning as One Occurrence with Unglued Ends: Support, Re-Housing, Initiality in the Class of DER-102, and What Its Bill Leaves Open. uses, through the import of PointingFloor, PtdRel, Hom, Initial, comp, idH, d2, s2 and wideObj of PointedInitiality and its statements d2_initial, initial_unique, initial_a_ne_b, initial_edge_iff and wideObj_irrefl: the one-occurrence object is stated to be initial in that class and isomorphic to d2
