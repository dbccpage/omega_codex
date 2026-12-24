---
id: "DER-103"
code: "L57-NINE-READINGS-MATRIX"
title: "Nine Readings of One Primitive Difference: Implication Matrix with Four OPEN Located Cells"
stage: "01_pregenesis"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
uuid: "ece32804-9f44-5e5c-9977-aa037918b905"
spine_rung: "2"
dag_layer: "1_PRE_SEAL_MARK_AND_TORSOR"
parents:
  - "OWE-01"
  - "DER-01"
  - "TFQ-0537"
  - "DER-90"
children:
  - "OWE-44"
  - "DER-331"
ledger_rows:
  - "N03"
  - "N04"
lean_module: "WitnessedDifference.NineReadings"
lean_file: "fm/lean/WitnessedDifference/NineReadings.lean"
receipt: "dag/derivations/01_pregenesis/evidence_lean_receipts_wdp_nine_readings_verification.json"
lean_theorems:
  - "factors_through_point_iff"
  - "D_iff_ne"
  - "irrefl_witness_ne"
  - "no_witness_on_subsingleton"
  - "cotrans_auto_on_two"
  - "bl_iff_a_of_decidable"
  - "no_dec_cm_a_bl"
  - "no_dec_cm_bs_bl"
  - "no_dec_cm_bc_bl"
  - "no_dec_cm_f_bl"
  - "not_bs_of_not_a"
  - "not_bc_of_not_a"
  - "not_bl_of_not_a"
  - "not_f_of_not_a"
  - "clos_empty_id"
  - "irred_empty_iff_ne"
  - "merger_erases"
  - "d2_edge"
  - "d2_irrefl"
  - "d2_not_symm"
  - "s2_irrefl"
  - "s2_symm"
  - "triR_edge"
  - "triR_irrefl"
  - "tri_not_cotrans"
  - "triSym_edge"
  - "triSym_irrefl"
  - "triSym_symm"
  - "triSym_not_cotrans"
  - "merger_two"
  - "unitBare_w"
  - "unitBare_not_a"
  - "unitBare_not_c"
  - "unitBare_not_d"
  - "unitBare_not_e"
  - "unitFull_c"
  - "unitFull_not_a"
  - "unitFull_not_d"
  - "unitFull_not_e"
  - "d2Bare_a"
  - "d2Merged_a"
  - "d2Protected_f"
  - "d2ProtectedMerged_f"
  - "d2Bare_not_bs"
  - "d2Protected_not_bs"
  - "d2Bare_bc"
  - "d2Merged_bc"
  - "d2Bare_bl"
  - "d2Merged_bl"
  - "d2Bare_not_c"
  - "d2Bare_not_f"
  - "d2Merged_not_e"
  - "d2ProtectedMerged_not_e"
  - "s2Bare_bs"
  - "s2Merged_bs"
  - "s2Bare_not_c"
  - "s2Bare_not_f"
  - "s2Merged_not_e"
  - "tri_a"
  - "tri_bl"
  - "tri_not_bc"
  - "triProtected_f"
  - "triProtected_not_bc"
  - "triSym_bs"
  - "triSym_not_bc"
  - "boolEmpty_not_w"
  - "boolEmpty_not_a"
  - "boolEmpty_not_c"
  - "boolEmpty_d"
  - "boolEmpty_e"
  - "boolEmptyMerged_d"
  - "boolEmptyMerged_not_e"
  - "bl_nonvacuous"
  - "imp_a_w"
  - "imp_a_d"
  - "imp_bs_w"
  - "imp_bs_a"
  - "imp_bs_d"
  - "imp_bc_w"
  - "imp_bc_a"
  - "imp_bc_d"
  - "imp_bl_w"
  - "imp_bl_a"
  - "imp_bl_d"
  - "imp_c_w"
  - "imp_e_d"
  - "imp_f_w"
  - "imp_f_a"
  - "imp_f_c"
  - "imp_f_d"
  - "nimp_w_a"
  - "nimp_w_bs"
  - "nimp_w_bc"
  - "nimp_w_bl"
  - "nimp_w_c"
  - "nimp_w_d"
  - "nimp_w_e"
  - "nimp_w_f"
  - "nimp_a_bs"
  - "nimp_a_bc"
  - "nimp_a_c"
  - "nimp_a_e"
  - "nimp_a_f"
  - "nimp_bs_bc"
  - "nimp_bs_c"
  - "nimp_bs_e"
  - "nimp_bs_f"
  - "nimp_bc_bs"
  - "nimp_bc_c"
  - "nimp_bc_e"
  - "nimp_bc_f"
  - "nimp_bl_bs"
  - "nimp_bl_bc"
  - "nimp_bl_c"
  - "nimp_bl_e"
  - "nimp_bl_f"
  - "nimp_c_a"
  - "nimp_c_bs"
  - "nimp_c_bc"
  - "nimp_c_bl"
  - "nimp_c_d"
  - "nimp_c_e"
  - "nimp_c_f"
  - "nimp_d_w"
  - "nimp_d_a"
  - "nimp_d_bs"
  - "nimp_d_bc"
  - "nimp_d_bl"
  - "nimp_d_c"
  - "nimp_d_e"
  - "nimp_d_f"
  - "nimp_e_w"
  - "nimp_e_a"
  - "nimp_e_bs"
  - "nimp_e_bc"
  - "nimp_e_bl"
  - "nimp_e_c"
  - "nimp_e_f"
  - "nimp_f_bs"
  - "nimp_f_bc"
  - "nimp_f_e"
  - "e_empty_iff_d"
  - "prot_not_from_witness"
  - "ret_not_from_witness"
  - "cell_sound"
  - "kind_tally"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_nine_readings_mutations.rs"
  - "code/rust/tests/spine/distinction.rs"
rust_oracle: "code/rust/math/information_theory/distinction.rs"
test_tiers:
  unit: "code/rust/tests/spine/distinction.rs"
  integration: "code/rust/tests/spine/distinction.rs"
  e2e: "code/rust/tests/spine/distinction.rs"
  mutation: "code/rust/checks/checks_g10/tests/test_nine_readings_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-103: Nine Readings of One Primitive Difference: Implication Matrix with Four OPEN Located Cells

- **Statement** Maps all pairwise implications and non-implications among the nine readings (`W`, `A`, `Bs`, `Bc`, `Bl`, `C`, `D`, `E`, `F`) of a primitive difference (`D_iff_ne`, `imp_a_w`, `bl_iff_a_of_decidable`, etc.), showing that bare and symmetric 3-point triangle relations satisfy irreflexivity/symmetry while failing cotransitivity (`tri_not_cotrans`, `triSym_not_cotrans`). The four legacy located-cell pairs (`A -> Bl`, `Bs -> Bl`, `Bc -> Bl`, `F -> Bl`) have decidable-only witnesses (`no_dec_cm_*_bl`) and stay OPEN at general schema level (`OWE-44`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` (`OWE-01`), extending `DER-01`, `TFQ-0537`, and `DER-90`. Finite negative separation witnesses use explicit carriers (`Unit`, `Bool`, `Fin 3`, `d2Bare`, `s2Bare`, `tri`, `triSym`, `boolEmpty`), while decidable instances satisfy `bl_iff_a_of_decidable`.

- **Discharges / Extends** Classifies the resolved cells of the 9-reading matrix constructively and preserves the four OPEN located cells cleanly into `OWE-44` and `DER-331`.

- **Counterexamples / Excluded Scope** Both `tri` and `triSym` on 3 points are irreflexive (and `triSym` is symmetric) yet violate cotransitivity (`tri_not_cotrans`, `triSym_not_cotrans`); no decidable countermodel separates `(A, Bs, Bc, F)` from `Bl` (`no_dec_cm_*_bl`), leaving those four general implication cells OPEN (`OWE-44`).

- **Lean / Rust / Receipt Pointers** [NineReadings Lean](../../../fm/lean/AnomalonCosmos/WitnessedDifference/NineReadings.lean) · [Lean receipt](evidence_lean_receipts_wdp_nine_readings_verification.json) · [Rust primitive check](../../../code/rust/checks/checks_g02/bin/check_primitive_difference.rs) · [Rust spine distinction tests](../../../code/rust/tests/spine/distinction.rs)

countermodel: On `Fin 3`, both directed `tri` and symmetric `triSym` satisfy irreflexivity (and symmetry for `triSym`) while failing cotransitivity (`tri_not_cotrans`, `triSym_not_cotrans`); separately, `merger_erases` on two points collapses difference under reflexive/diagonal merger.

obstructs: Three-point irreflexive or symmetric difference readings (`A`, `Bs`) do not force cotransitive apartness (`Bc`), and schema-level implications into `Bl` remain open (`OWE-44`).

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-103` (`L57-NINE-READINGS-MATRIX`), bucket `DERIVED`, status `LEAN4_AND_PYTHON_VERIFIED`, DAG layer `1_PRE_SEAL_MARK_AND_TORSOR`. In `../08_spine/codex_spine.md` it is a derived node of rung 2 (Distinction).

- **Layer of the claim**: formal distinction; the DAG statement says: not an obstruction or a witnessing.
- **Source**: Core-only reconstruction of `19L57G1@217130a:lean4/Derivation/PrimitiveCore.lean` and `PrimDiff.lean`. The module imports `WitnessedDifference.ApartnessSchemaPrices` (DER-90) for `Located`, `Cotrans` and `located_of_decidable`.

### 1.2 Statement as registered in the DAG

The statement field of the node in `dag/derivation_dag.json`, verbatim:

> In fm/lean/WitnessedDifference/NineReadings.lean (core-only reconstruction of 19L57G1@217130a:lean4/Derivation/PrimitiveCore.lean and PrimDiff.lean; formal distinction, not an obstruction or a witnessing): one signature Setting (carrier, asserted relation, endpoints, retention store, protected-demand store, admitted operation family) carries nine readings W, A, Bs, Bc, Bl, C, D, E, F. Reading D is endpoint inequality (D_iff_ne, from factors_through_point_iff: a selection of a, b factors through the one-point carrier iff a = b). All 72 off-diagonal cells are carried and checked by cell_sound over the status table kind, tallied in kind_tally: 17 implications over every Setting (imp_<p>_<q>), 51 countermodels (nimp_<p>_<q>) on carriers Fin 1, Fin 2, Fin 3 with decided relations, and 4 cells OPEN. OPEN, not refuted, not independent, not closed: A to Bl, Bs to Bl, Bc to Bl, F to Bl. The reason is located_of_decidable (reused from ApartnessSchemaPrices): every pointwise-decidable relation is located, so Bl and A coincide on decidable relations (bl_iff_a_of_decidable) and no decidable setting, hence no finite decided countermodel, exists for these cells (no_dec_cm_a_bl, no_dec_cm_bs_bl, no_dec_cm_bc_bl, no_dec_cm_f_bl); the four implications into Bl are not derived here; no countermodel can be exhibited in Lean at all since each implication holds under excluded middle together with unique choice into Bool, and each is equivalent in core to Boolean comprehension (lean4/Handoffs/InvolutionPrimitive/WirPrimitiveChecks.lean: cell_a_bl_iff, cell_bs_bl_iff, cell_bc_bl_iff, cell_f_bl_iff, boolComp_iff; those statements are outside this node's module and receipt); their status in core logic without excluded middle is left OPEN and is not settled by this module. Negative fixtures: d2_not_symm, tri_not_cotrans, triSym_not_cotrans, the merger (merger_erases) for E, and bl_nonvacuous. Differences from the source: carriers Fin 1/2/3 instead of Unit/Bool/Fin 3; the string table matrixCells and string constants open_cell_* are replaced by the checked table (Reading, kind, cell_sound, kind_tally); f_ops_irrelevant (Iff.rfl) and bool_class are not carried; the minimum-carrier-size remarks are carried only at relation level (cotrans_auto_on_two, no_witness_on_subsingleton). Admissions: the Setting signature, chosen finite carriers, locatedness as separate data.

### 1.3 What is supplied

Admissions named on the node and the owed node that provides each (admissions catalog of the DAG):

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).

Supplied in the statements themselves, without a catalog key:

- The `Setting` signature: a carrier, an asserted relation, two endpoints, a retention store, a protected-demand store and an admitted family of operations. All six are data of a setting.
- The chosen finite carriers `Fin 1`, `Fin 2`, `Fin 3` with decided relations, for the countermodels.
- Locatedness as separate data (reading Bl asks for a Bool-valued table of the relation).

### 1.4 Definitions

A `Setting` has `X`, `r : X → X → Prop`, `a b : X`, `ret prot : X → X → Prop` and `Ops : (X → X) → Prop`. The nine readings are predicates on settings:

| Reading | Definition in the module |
|---|---|
| W | `S.r S.a S.b` |
| A | `S.r S.a S.b ∧ Irrefl S.r` |
| Bs | `A S ∧ (∀ x y, S.r x y → S.r y x)` |
| Bc | `A S ∧ Cotrans S.r` |
| Bl | `A S ∧ Located S.r` |
| C | `S.r S.a S.b ∧ S.prot S.a S.b` |
| D | `¬ ∃ p : Unit → S.X, p () = S.a ∧ p () = S.b` |
| E | `Irred S.Ops S.a S.b`: no map in the closure of `Ops` under identity and composition sends `a` and `b` to one element |
| F | `A S ∧ S.ret S.a S.b ∧ S.prot S.a S.b` |

`Imp p q := ∀ S, holds p S → holds q S`; `Nimp p q := ∃ S, holds p S ∧ ¬ holds q S`. The status table is the function `kind : Reading → Reading → Cell` with values `same`, `imp`, `counter`, `open_`, and `CellSpec p q` says what each status asserts; for `open_` it asserts that the target is Bl and that no setting with a pointwise-decidable relation has `p` without Bl.

### 1.5 Results

1. **Reading D is endpoint inequality.** A selection of `a`, `b` factors through the one-point carrier exactly when `a = b` (`factors_through_point_iff`), so `D S ↔ S.a ≠ S.b` (`D_iff_ne`).
2. **The matrix.** All 72 off-diagonal cells are carried, and `cell_sound : ∀ p q, CellSpec p q (kind p q)` checks every cell against the table. The tally is decided: 9 diagonal cells, 17 implications, 51 countermodels and 4 open cells (`kind_tally`).
3. **The 17 implications**, each over every setting (theorems `imp_<p>_<q>`): A to W and D; Bs to W, A and D; Bc to W, A and D; Bl to W, A and D; C to W; E to D; F to W, A, C and D.
4. **The 51 countermodels** (theorems `nimp_<p>_<q>`) are settings on `Fin 1`, `Fin 2` and `Fin 3` with decided relations, built from the fixtures `unitBare`, `unitFull`, `d2Bare`, `d2Merged`, `d2Protected`, `d2ProtectedMerged`, `s2Bare`, `s2Merged`, `tri`, `triProtected`, `triSym`, `boolEmpty`, `boolEmptyMerged`.
5. **The four OPEN cells: A to Bl, Bs to Bl, Bc to Bl, F to Bl.** Every pointwise-decidable relation is located (`located_of_decidable` of DER-90), so Bl and A coincide on decidable relations (`bl_iff_a_of_decidable`), and no decidable setting is a countermodel for these cells (`no_dec_cm_a_bl`, `no_dec_cm_bs_bl`, `no_dec_cm_bc_bl`, `no_dec_cm_f_bl`). The four implications into Bl are not derived in this module.
6. **Supporting statements.** An irreflexive relation relates only distinct points (`irrefl_witness_ne`); on a subsingleton it relates nothing (`no_witness_on_subsingleton`); on `Fin 2` an irreflexive relation is cotransitive (`cotrans_auto_on_two`); with no operations E is D (`e_empty_iff_d`, `irred_empty_iff_ne`, `clos_empty_id`); a constant operation erases E (`merger_erases`, `merger_two`); retention and protection do not follow from A (`ret_not_from_witness`, `prot_not_from_witness`); Bl has a model (`bl_nonvacuous`).

### 1.6 What is forced and what is admitted

**Forced, given the admissions.** Given the `Setting` signature: the 17 implications hold over every setting, and the 51 non-implications are witnessed by explicit decided settings. That the four cells into Bl admit no decidable countermodel is forced as well. Their truth is not settled by this module.

**Admitted.** The signature with its six components, the chosen carriers, and locatedness as separate data. That a setting has an asserted edge, retention, protection or operations is supplied per setting; the matrix says which of these follow from which.

### 1.7 What this node does not show

- **OPEN, not refuted, not independent, not closed:** A to Bl, Bs to Bl, Bc to Bl, F to Bl. The DAG statement adds that no countermodel can be exhibited in Lean at all, since each implication holds under excluded middle together with unique choice into Bool, and that each is equivalent in core to Boolean comprehension (`lean4/Handoffs/InvolutionPrimitive/WirPrimitiveChecks.lean`: `cell_a_bl_iff`, `cell_bs_bl_iff`, `cell_bc_bl_iff`, `cell_f_bl_iff`, `boolComp_iff`). Those statements are outside this node's module and receipt. The status of the four cells in core logic without excluded middle is left OPEN (OWE-44).
- The one-way property is not a tenth reading (see DER-331).
- Differences from the source, as the DAG statement lists: carriers `Fin 1`/`Fin 2`/`Fin 3` in place of `Unit`/`Bool`/`Fin 3`; the string table `matrixCells` and the string constants `open_cell_*` are replaced by the checked table (`Reading`, `kind`, `cell_sound`, `kind_tally`); `f_ops_irrelevant` and `bool_class` are not carried; the minimum-carrier-size remarks are carried only at relation level (`cotrans_auto_on_two`, `no_witness_on_subsingleton`).
- No minimum is claimed. The carrier-size remarks are statements about relations on `Fin 2` and on subsingletons, with no comparison class or cost measure.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `WitnessedDifference.NineReadings`, file `fm/lean/WitnessedDifference/NineReadings.lean`.
- **Imports**: `WitnessedDifference.ApartnessSchemaPrices`. No Mathlib.
- **Receipt**: `dag/derivations/01_pregenesis/evidence_lean_receipts_wdp_nine_readings_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`.
- **Source hash in the receipt**: `55cf3cb997bcf9095bc21cb2d5f010d157ccd7cca64274b232741ab8ee74ae1f` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 146 theorems of the module; 146 are bound to this node in the DAG.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module, up to the `:=` that begins each proof.

```lean
theorem factors_through_point_iff {α : Type} (a b : α) :
    (∃ p : Unit → α, p () = a ∧ p () = b) ↔ a = b

theorem D_iff_ne : ∀ S : Setting, D S ↔ S.a ≠ S.b

theorem bl_iff_a_of_decidable (S : Setting) [∀ x y, Decidable (S.r x y)] :
    Bl S ↔ A S

theorem no_dec_cm_a_bl :
    ¬ ∃ S : Setting, ∃ _ : (∀ x y, Decidable (S.r x y)), A S ∧ ¬ Bl S

theorem cell_sound : ∀ p q : Reading, CellSpec p q (kind p q)

theorem kind_tally :
    tally .same = 9 ∧ tally .imp = 17 ∧ tally .counter = 51 ∧ tally .open_ = 4

theorem merger_erases {α : Type} {F : (α → α) → Prop} {v : α}
    (hF : F (fun _ => v)) (a b : α) : ¬ Irred F a b

theorem cotrans_auto_on_two (r : Fin 2 → Fin 2 → Prop) (hi : Irrefl r) :
    Cotrans r

theorem no_witness_on_subsingleton {α : Type} [Subsingleton α]
    {r : α → α → Prop} (hi : Irrefl r) (a b : α) : ¬ r a b
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem bound to this node depends on `Classical.choice` or `sorryAx`.

- **No axioms** (35): `factors_through_point_iff`, `D_iff_ne`, `irrefl_witness_ne`, `no_witness_on_subsingleton`, `bl_iff_a_of_decidable`, `no_dec_cm_a_bl`, `no_dec_cm_bs_bl`, `no_dec_cm_bc_bl`, `no_dec_cm_f_bl`, `not_bs_of_not_a`, `not_bc_of_not_a`, `not_bl_of_not_a`, `not_f_of_not_a`, `clos_empty_id`, `irred_empty_iff_ne`, `merger_erases`, `imp_a_w`, `imp_a_d`, `imp_bs_w`, `imp_bs_a`, `imp_bs_d`, `imp_bc_w`, `imp_bc_a`, `imp_bc_d`, `imp_bl_w`, `imp_bl_a`, `imp_bl_d`, `imp_c_w`, `imp_e_d`, `imp_f_w`, `imp_f_a`, `imp_f_c`, `imp_f_d`, `e_empty_iff_d`, `kind_tally`
- **`propext`** (111): `cotrans_auto_on_two`, `d2_edge`, `d2_irrefl`, `d2_not_symm`, `s2_irrefl`, `s2_symm`, `triR_edge`, `triR_irrefl`, `tri_not_cotrans`, `triSym_edge`, `triSym_irrefl`, `triSym_symm`, `triSym_not_cotrans`, `merger_two`, `unitBare_w`, `unitBare_not_a`, `unitBare_not_c`, `unitBare_not_d`, `unitBare_not_e`, `unitFull_c`, `unitFull_not_a`, `unitFull_not_d`, `unitFull_not_e`, `d2Bare_a`, `d2Merged_a`, `d2Protected_f`, `d2ProtectedMerged_f`, `d2Bare_not_bs`, `d2Protected_not_bs`, `d2Bare_bc`, `d2Merged_bc`, `d2Bare_bl`, `d2Merged_bl`, `d2Bare_not_c`, `d2Bare_not_f`, `d2Merged_not_e`, `d2ProtectedMerged_not_e`, `s2Bare_bs`, `s2Merged_bs`, `s2Bare_not_c`, `s2Bare_not_f`, `s2Merged_not_e`, `tri_a`, `tri_bl`, `tri_not_bc`, `triProtected_f`, `triProtected_not_bc`, `triSym_bs`, `triSym_not_bc`, `boolEmpty_not_w`, `boolEmpty_not_a`, `boolEmpty_not_c`, `boolEmpty_d`, `boolEmpty_e`, `boolEmptyMerged_d`, `boolEmptyMerged_not_e`, `bl_nonvacuous`, `nimp_w_a`, `nimp_w_bs`, `nimp_w_bc`, `nimp_w_bl`, `nimp_w_c`, `nimp_w_d`, `nimp_w_e`, `nimp_w_f`, `nimp_a_bs`, `nimp_a_bc`, `nimp_a_c`, `nimp_a_e`, `nimp_a_f`, `nimp_bs_bc`, `nimp_bs_c`, `nimp_bs_e`, `nimp_bs_f`, `nimp_bc_bs`, `nimp_bc_c`, `nimp_bc_e`, `nimp_bc_f`, `nimp_bl_bs`, `nimp_bl_bc`, `nimp_bl_c`, `nimp_bl_e`, `nimp_bl_f`, `nimp_c_a`, `nimp_c_bs`, `nimp_c_bc`, `nimp_c_bl`, `nimp_c_d`, `nimp_c_e`, `nimp_c_f`, `nimp_d_w`, `nimp_d_a`, `nimp_d_bs`, `nimp_d_bc`, `nimp_d_bl`, `nimp_d_c`, `nimp_d_e`, `nimp_d_f`, `nimp_e_w`, `nimp_e_a`, `nimp_e_bs`, `nimp_e_bc`, `nimp_e_bl`, `nimp_e_c`, `nimp_e_f`, `nimp_f_bs`, `nimp_f_bc`, `nimp_f_e`, `prot_not_from_witness`, `ret_not_from_witness`, `cell_sound`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node in the DAG

- `scripts/check_primitive_difference.py`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `tests/test_nine_readings_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the finite computations, where present, are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/genesis_and_sn.py` and its tiers). That harness does not compute any statement of this node: a search of `code/` for the module name `NineReadings` finds nothing. The checks that bear on this node are those of 3.1 and the receipt of §2.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a bound theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.7.

### 4.2 Negative controls and countermodels

- Negative fixtures named in the DAG statement: `d2_not_symm`, `tri_not_cotrans`, `triSym_not_cotrans`, the merger (`merger_erases`) for E, and `bl_nonvacuous`.
- `kind_tally` is a decided count over the table; a change of any cell status changes the tally or breaks `cell_sound`.
- Each `nimp_<p>_<q>` is a negative control for the implication from `p` to `q`.
- Statement mutations: `tests/test_nine_readings_mutations.py`; each mutant must fail to compile.

### 4.3 DAG edges

Parents (edges into this node):

- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). NineReadings requires the Lean core host S0_lean_core_host.
- `DER-01` (derives; DERIVED): Primitive Difference, Soundness Equivalence, and Two-Slot Counterpart Involution. NineReadings carries the primitive difference readings over irreflexivity and endpoint inequality that PrimitiveDifference introduces.
- `TFQ-0537` (derives; DERIVED): Pointed Relation Independence and Local Apartness. NineReadings extends the pointed relation countermodels on Fin 1 and Fin 2 to a nine-reading implication matrix.
- `DER-90` (derives; DERIVED): Apartness Schema Prices: Cotransitivity is WLEM, Stability is DNE, Locatedness Implies WLEM. NineReadings imports Located, Cotrans and located_of_decidable from ApartnessSchemaPrices to explain why the four Bl cells stay OPEN.

Children (edges out of this node):

- `OWE-44` (motivates_bridge; OWED): The four implications into the located reading Bl of the nine readings, in core logic. NineReadings leaves the four implications into Bl open and carries only that no decidable setting is a countermodel.
- `DER-331` (derives; DERIVED): The Pointing Floor: the Least Relation on a Supplied Pair, Two Independence Pairs, and Reading A from One Occurrence Token with Unshared Ends. imports NineReadings and uses Setting, the readings W, A and D, D_iff_ne and the fixture d2Bare: the rebuilt, unshared-ends and half-occurrence settings are Settings and the statements are about reading A
