---
id: "DER-90"
code: "APARTNESS-SCHEMA-PRICES-WLEM-DNE"
title: "Apartness Schema Prices: Cotransitivity is WLEM, Stability is DNE, Locatedness Implies WLEM"
stage: "01_pregenesis"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
uuid: "cc248125-eec5-5c66-a30d-8d08c7b4fea9"
spine_rung: "2"
dag_layer: "2_SEAL_AND_ZERO_EQUIVALENCE"
parents:
  - "DER-05"
  - "DER-01"
  - "OWE-01"
children:
  - "DER-103"
  - "OWE-44"
ledger_rows:
  - "N03"
  - "N04"
lean_module: "WitnessedDifference.ApartnessSchemaPrices"
lean_file: "fm/lean/ApartnessSchemaPrices.lean"
receipt: "dag/derivations/01_pregenesis/evidence_lean_receipts_wdp_apartness_schema_prices_verification.json"
lean_theorems:
  - "cotrans_schema_iff_wlem"
  - "stability_schema_iff_dne"
  - "located_schema_implies_wlem"
  - "located_of_decidable"
  - "obsApart_cotrans_of_decidable"
  - "boolObs_cotrans"
  - "boolObs_located"
  - "oriented_not_cotrans"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_apartness_schema_prices_mutations.rs"
  - "code/rust/tests/spine/distinction.rs"
rust_oracle: "code/rust/math/information_theory/distinction.rs"
test_tiers:
  unit: "code/rust/tests/spine/distinction.rs"
  integration: "code/rust/tests/spine/distinction.rs"
  e2e: "code/rust/tests/spine/distinction.rs"
  mutation: "code/rust/checks/checks_g10/tests/test_apartness_schema_prices_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-90: Apartness Schema Prices: Cotransitivity is WLEM, Stability is DNE, Locatedness Implies WLEM

- **Statement** Quantified over every observer `DiffObs X R` across types, cotransitivity of observer apartness is equivalent to Weak Excluded Middle `WLEM` (`cotrans_schema_iff_wlem`), stability of observer zero-equivalence is equivalent to Double Negation Elimination `DNE` (`stability_schema_iff_dne`), and locatedness of every observer apartness implies `WLEM` (`located_schema_implies_wlem`). Pointwise decidability suffices at individual observers (`located_of_decidable`, `obsApart_cotrans_of_decidable`), while an oriented one-edge relation on three points fails cotransitivity (`oriented_not_cotrans`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` (`OWE-01`), extending `DER-01` and `DER-05`. `WLEM` and `DNE` are characterized as exact logical prices of unrestricted observer schemas, NOT assumed hypotheses.

- **Discharges / Extends** Pins exact constructive vs non-constructive schema boundaries for `DiffObs`, feeds `DER-103`, and keeps the converse `WLEM -> locatedness` explicitly open under `OWE-44`.

- **Counterexamples / Excluded Scope** A directed 3-point one-edge relation (`oriented_not_cotrans`) fails cotransitivity outright; the converse implication from `WLEM` to schema-wide locatedness remains OPEN (`OWE-44`) because function comprehension beyond `WLEM` is not carried and no finite decidable countermodel can distinguish them (`located_of_decidable`).

- **Lean / Rust / Receipt Pointers** [ApartnessSchemaPrices Lean](../../../fm/lean/Aleph/0.0.2.1.2.ApartnessSchemaPrices.lean) · [Lean receipt](evidence_lean_receipts_wdp_apartness_schema_prices_verification.json) · [Rust primitive check](../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs) · [Rust mutation tests](../../../code/rust/checks/checks_g10/tests/test_apartness_schema_prices_mutations.rs) · [Rust spine distinction tests](../../../code/rust/tests/spine/distinction.rs)

countermodel: On a 3-point carrier, an oriented single-edge relation (`0 -> 1`, no edge from `0 -> 2` or `2 -> 1`) fails cotransitivity (`oriented_not_cotrans`), and non-decidable observer relations require `WLEM` (`cotrans_schema_iff_wlem`) or `DNE` (`stability_schema_iff_dne`) at the schema level.

obstructs: Schema-wide apartness cotransitivity or stability cannot be derived constructively inside `S0_lean_core_host` without paying `WLEM` or `DNE` (or restricting to decidable observers).

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-90` (`APARTNESS-SCHEMA-PRICES-WLEM-DNE`), bucket `DERIVED`, status `LEAN4_AND_PYTHON_VERIFIED`, DAG layer `2_SEAL_AND_ZERO_EQUIVALENCE`. In `../08_spine/codex_spine.md` it is a derived node of rung 2 (Distinction).

- **Layer of the claim**: formal distinction: the logical price of three schemas, stated as equivalences and one implication between propositions. No operational specification and no performed witnessing is stated.
- **Source**: New core-only module; a minimal `DiffObs` is reconstructed in the file and nothing is imported (the DAG edge from DER-05 records that the observer zero-equivalence is the one of DER-05, restated without import).

### 1.2 Statement as registered in the DAG

The statement field of the node in `dag/derivation_dag.json`, verbatim:

> In fm/lean/ApartnessSchemaPrices.lean: states the logical price of observer-apartness schemas quantified over every observer DiffObs X R over every Type. Cotransitivity of every observer apartness is equivalent to WLEM (forall P, not P or not not P) (cotrans_schema_iff_wlem); stability of every observer zero relation is equivalent to DNE (stability_schema_iff_dne); locatedness of every observer apartness implies WLEM (located_schema_implies_wlem). WLEM and DNE are the price of the schema, never hypotheses. Pointwise decidability discharges the laws at a single observer (located_of_decidable, obsApart_cotrans_of_decidable); the concrete Bool fixture boolObs is cotransitive and located by decide, and an oriented one-edge relation on three points is not cotransitive (oriented_not_cotrans), so the cost lies in the unrestricted schema. OPEN: the converse of located_schema_implies_wlem (WLEM to the locatedness schema) is not carried; it would need a function-comprehension principle beyond WLEM, and no finite countermodel can settle it because every decidable relation is located. The four legacy Bl cells (A, Bs, Bc, F into Bl) therefore stay OPEN and must not be read as refuted or as independence results.

### 1.3 What is supplied

Admissions named on the node and the owed node that provides each (admissions catalog of the DAG):

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).

Supplied in the statements themselves, without a catalog key:

- The observer signature `DiffObs X R`: a difference map `delta : X → X → R`, a predicate `Zero` on `R`, and the three laws that make `Zero (delta x y)` an equivalence relation on `X`.
- Pointwise decidability, as an instance argument of `located_of_decidable` and `obsApart_cotrans_of_decidable`.
- The fixtures `boolObs`, `viewObs`, `wlemView`, `pairView` and the three-point type `Tri`.

### 1.4 Definitions

- `DiffObs X R` as above; `ZeroRel O x y := O.Zero (O.delta x y)`; `obsApart O x y := ¬ ZeroRel O x y`.
- `Cotrans r := ∀ x y, r x y → ∀ z, r x z ∨ r z y`.
- `Stable O := ∀ x y, ¬ obsApart O x y → ZeroRel O x y`.
- `Located r := ∃ f : X → X → Bool, ∀ x y, r x y ↔ f x y = true`.
- `WLEM := ∀ P : Prop, ¬ P ∨ ¬ ¬ P`; `DNE := ∀ P : Prop, ¬ ¬ P → P`.
- `viewObs v`, for `v : X → Prop`, is the observer whose zero relation is `v x ↔ v y`; it is the device that turns a proposition into an observer.

### 1.5 Results

1. **Cotransitivity.** Cotransitivity of every observer apartness, over every pair of types, is equivalent to WLEM: `(∀ (X R : Type) (O : DiffObs X R), Cotrans (obsApart O)) ↔ WLEM` (`cotrans_schema_iff_wlem`).
2. **Stability.** Stability of every observer zero relation is equivalent to DNE: `(∀ (X R : Type) (O : DiffObs X R), Stable O) ↔ DNE` (`stability_schema_iff_dne`).
3. **Locatedness.** Locatedness of every observer apartness implies WLEM (`located_schema_implies_wlem`). The converse is not carried.
4. **At a single observer the laws are free under decidability.** Every pointwise-decidable relation is located (`located_of_decidable`), and an observer with decidable zero relation has cotransitive apartness (`obsApart_cotrans_of_decidable`). The Bool fixture `boolObs` is cotransitive and located (`boolObs_cotrans`, `boolObs_located`).
5. **Cotransitivity is a condition.** The oriented one-edge relation on three points is not cotransitive (`oriented_not_cotrans`).

### 1.6 What is forced and what is admitted

**Forced, given the admissions.** Items 1 to 3 are equivalences and an implication in core logic. WLEM and DNE are the price of the schema: they appear on one side of an equivalence and are never hypotheses of the module, and the receipt records no axiom for any of the eight theorems. Item 4 is forced once decidability is supplied.

**Admitted.** The observer signature and its three laws; decidability where named; the fixtures. The quantification "every observer over every type" is what carries the price: the cost lies in the unrestricted schema, not in any single decidable observer.

### 1.7 What this node does not show

- **OPEN: the converse of item 3.** WLEM to the locatedness schema is not carried. The DAG statement records that it would need a function-comprehension principle beyond WLEM, and that no finite countermodel can settle it, because every decidable relation is located.
- For that reason the four legacy cells into Bl (A, Bs, Bc, F into Bl, see DER-103 and OWE-44) stay OPEN. They are not to be read as refuted or as independence results.
- The node does not assert WLEM or DNE, and does not deny them.
- No minimum and no cost measure in the sense of a count occurs; "price" names the logical principle a schema is equivalent to.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `WitnessedDifference.ApartnessSchemaPrices`, file `fm/lean/ApartnessSchemaPrices.lean`.
- **Imports**: none (Lean core only). No Mathlib.
- **Receipt**: `dag/derivations/01_pregenesis/evidence_lean_receipts_wdp_apartness_schema_prices_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`.
- **Source hash in the receipt**: `36a38c5c21bf06efb5804295aac45cc572fdbff4932b90ef05b996dfb85526f5` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 8 theorems of the module; 8 are bound to this node in the DAG.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module, up to the `:=` that begins each proof.

```lean
theorem cotrans_schema_iff_wlem :
    (∀ (X R : Type) (O : DiffObs X R), Cotrans (obsApart O)) ↔ WLEM

theorem stability_schema_iff_dne :
    (∀ (X R : Type) (O : DiffObs X R), Stable O) ↔ DNE

theorem located_schema_implies_wlem :
    (∀ (X R : Type) (O : DiffObs X R), Located (obsApart O)) → WLEM

theorem located_of_decidable {X : Type} (r : X → X → Prop)
    [inst : ∀ x y, Decidable (r x y)] : Located r

theorem obsApart_cotrans_of_decidable {X R : Type} (O : DiffObs X R)
    [inst : ∀ x y, Decidable (ZeroRel O x y)] : Cotrans (obsApart O)

theorem oriented_not_cotrans :
    ¬ Cotrans (fun x y : Tri => x = Tri.t0 ∧ y = Tri.t1)
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem bound to this node depends on `Classical.choice` or `sorryAx`.

- **No axioms** (8): `cotrans_schema_iff_wlem`, `stability_schema_iff_dne`, `located_schema_implies_wlem`, `located_of_decidable`, `obsApart_cotrans_of_decidable`, `boolObs_cotrans`, `boolObs_located`, `oriented_not_cotrans`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node in the DAG

- `scripts/check_primitive_difference.py`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `tests/test_apartness_schema_prices_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the finite computations, where present, are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/genesis_and_sn.py` and its tiers). That harness does not compute any statement of this node: a search of `code/` for the module name `ApartnessSchemaPrices` finds nothing. The checks that bear on this node are those of 3.1 and the receipt of §2.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a bound theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.7.

### 4.2 Negative controls and countermodels

- `boolObs_cotrans` and `boolObs_located` show the laws hold at a concrete decidable observer with no logical principle.
- `oriented_not_cotrans` shows cotransitivity fails for a relation that is not an observer apartness, so the law is not vacuous.
- Statement mutations: `tests/test_apartness_schema_prices_mutations.py`; each mutant must fail to compile.

### 4.3 DAG edges

Parents (edges into this node):

- `DER-05` (derives; DERIVED): Kernel Zero-Equivalence, Residual Quotient Factorization, and Boundary Non-Determination. ApartnessSchemaPrices prices the apartness laws of the complement of an observer zero-equivalence (DER-05 zeroRel_equivalence) when asked of every observer; minimal DiffObs reconstructed, no import.
- `DER-01` (derives; DERIVED): Primitive Difference, Soundness Equivalence, and Two-Slot Counterpart Involution. ApartnessSchemaPrices extends the primitive irreflexive difference to observer apartness and its cotransitivity/locatedness/stability laws; no import.
- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). ApartnessSchemaPrices requires the Lean core host S0_lean_core_host.

Children (edges out of this node):

- `DER-103` (derives; DERIVED): Nine Readings of One Primitive Difference: Implication Matrix with Four OPEN Located Cells. NineReadings imports Located, Cotrans and located_of_decidable from ApartnessSchemaPrices to explain why the four Bl cells stay OPEN.
- `OWE-44` (motivates_bridge; OWED): The four implications into the located reading Bl of the nine readings, in core logic. ApartnessSchemaPrices carries located_of_decidable and the schema-to-WLEM direction but not locatedness for the nine-readings cells.
