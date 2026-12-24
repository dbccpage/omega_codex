---
id: "DER-140"
code: "L57-BINARY-VISIBILITY-ROWS-COLUMNS"
title: "Binary RungRegime: Well-Formed Contexts, Separability as Row and Column Visibility, and Two-Point Exhibits"
stage: "06_wdp"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
uuid: "391eaefc-b6f5-5191-95ce-91d4f40e05c6"
spine_rung: "2"
dag_layer: "6_WDP_CANONICAL_REPLAY_AND_BRIDGE"
parents:
  - "DER-106"
  - "DER-06"
  - "DER-73"
  - "OWE-01"
  - "OWE-04"
children: []
ledger_rows:
  - "N12"
  - "N30"
  - "N32"
lean_module: "WitnessedDifference.BinaryVisibility"
lean_file: "fm/lean/Math/WitnessedDifference/BinaryVisibility.lean"
receipt: "dag/derivations/06_wdp/evidence/lean_receipts/wdp_binary_visibility_verification.json"
lean_theorems:
  - "binary_getD"
  - "slots_two_iff"
  - "wfCtx_binary"
  - "wfCtx_row"
  - "wfCtx_column"
  - "visible_of_ctx"
  - "visible_of_separable"
  - "separable_of_visible"
  - "separable_iff_visible"
  - "collapsed_iff_not_visible"
  - "iff_gap"
  - "rows_columns_of_self"
  - "visible_iff_rows_columns"
  - "A_separable"
  - "A_separable_rev"
  - "pairRegime_binary"
  - "bothLinks_separable"
  - "everyPair_collapsed"
  - "noPair_collapsed"
  - "witness_alone_invisible"
  - "unary_form_not_visible"
  - "ternary_form_not_visible"
  - "visible_needs_admitted"
  - "visible_needs_admitted_rev"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_binary_visibility_mutations.rs"
  - "code/rust/tests/spine/distinction.rs"
rust_oracle: "code/rust/math/information_theory/distinction.rs"
test_tiers:
  unit: "code/rust/tests/spine/distinction.rs"
  integration: "code/rust/tests/spine/distinction.rs"
  e2e: "code/rust/tests/spine/distinction.rs"
  mutation: "code/rust/checks/checks_g09/tests/test_binary_visibility_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-140: Binary RungRegime: Well-Formed Contexts, Separability as Row and Column Visibility, and Two-Point Exhibits

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-140` (`L57-BINARY-VISIBILITY-ROWS-COLUMNS`), bucket `DERIVED`, status `LEAN4_AND_PYTHON_VERIFIED`, DAG layer `6_WDP_CANONICAL_REPLAY_AND_BRIDGE`. In `../08_spine/codex_spine.md` it is a derived node of rung 2 (Distinction).

- **Layer of the claim**: formal distinction (the layer named in the DAG statement). No operational specification and no performed witnessing is stated.
- **Source**: Core-only reconstruction of `19L57G1@217130a:research/setting_translation/lean/Visible.lean`. The module imports `WitnessedDifference.RungIso` (DER-106). The exhibits are stated on regimes, not on the legacy encoded setting.

### 1.2 Statement as registered in the DAG

The statement field of the node in `dag/derivation_dag.json`, verbatim:

> In fm/lean/Math/WitnessedDifference/BinaryVisibility.lean (core-only reconstruction of 19L57G1@217130a:research/setting_translation/lean/Visible.lean; layer formal distinction): for a RungRegime all of whose forms have arity two, the well-formed contexts are the self-instance, row and column shapes (slots_two_iff, wfCtx_binary, wfCtx_row, wfCtx_column); two data are separable iff some form's self-instance, row at an admitted datum or column at an admitted datum differs (visible_of_separable, separable_of_visible, separable_iff_visible), collapsed iff not visible (collapsed_iff_not_visible), and on admitted data the self clause is redundant (iff_gap, rows_columns_of_self, visible_iff_rows_columns). A link derivable with the self-instance at the second endpoint not derivable separates the pair in both orders (A_separable, A_separable_rev, bothLinks_separable); the constant relation and the empty relation on two points leave the pair collapsed (everyPair_collapsed, noPair_collapsed, witness_alone_invisible). Negative fixtures: regimes with a unary or ternary form that are separable but not visible (unary_form_not_visible, ternary_form_not_visible) show the arity hypothesis needed; visible_needs_admitted and visible_needs_admitted_rev show the admitted-data hypothesis needed. Minima: none stated. Admissions without a catalog key, named in the module: chosen carrier RungRegime on Nat data, the Binary hypothesis, chosen two-point regimes. Differences from the source: exhibits stated on regimes, not on the legacy encoded setting. OPEN/OWED: Magnification-dependent engine minima, encoding of finite settings.

### 1.3 What is supplied

Admissions named on the node and the owed node that provides each (admissions catalog of the DAG):

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).
- `M2_indexed_context_family`, provided by `OWE-04` (Post-Seal Unfreezing Mechanisms: Multiplicity, Indexed Family, or Dynamics (M1-M3)).

Supplied in the statements themselves, without a catalog key:

- The chosen carrier `RungRegime` on `Nat` data.
- The `Binary` hypothesis: every form of the regime has arity two.
- Admittedness of the data (`u < r.data`, `v < r.data`, and `b < r.data` in the link exhibits), as hypotheses where written.
- The chosen two-point regimes `bothLinks`, `everyPair`, `noPair`, and the fixtures `unaryForm`, `ternaryForm`, `pairRegime [(0, [5, 5])]`.

### 1.4 Definitions

- `Binary r := ∀ a ∈ r.forms, a = 2`.
- For a binary form `f`: the *self-instance* at `u` is `(f, [u, u])`, the *row* of `u` at `w` is `(f, [u, w])`, the *column* of `u` at `w` is `(f, [w, u])`.
- `Visible r u v`: for some declared form `f`, the self-instances at `u` and `v` differ in derivability, or for some admitted `w` the rows at `w` differ, or the columns at `w` differ.
- `pairRegime is := ⟨2, [2], is, [], []⟩`: two data, one binary form, the listed instances.

### 1.5 Results

1. **Well-formed contexts of a binary regime.** A slot list of length two with a hole and admitted entries is `[none, none]`, `[none, some w]` or `[some w, none]` with `w` admitted (`slots_two_iff`); hence the well-formed contexts are the self-instance, row and column shapes (`wfCtx_binary`, `wfCtx_row`, `wfCtx_column`, `binary_getD`).
2. **Separability is visibility.** For a binary regime: `separable r u v ↔ Visible r u v` (`separable_iff_visible`, from `visible_of_separable`, `separable_of_visible`, `visible_of_ctx`), and `collapsed r u v ↔ ¬ Visible r u v` (`collapsed_iff_not_visible`).
3. **On admitted data the self clause is redundant.** If `u` and `v` are admitted, a difference of self-instances gives a difference in a row or a column (`rows_columns_of_self`, by the propositional step `iff_gap`), so `Visible r u v` is equivalent to a difference in some row or column (`visible_iff_rows_columns`).
4. **Two-point exhibits.** In a binary regime, if the link `(f, [a, b])` is derivable, the self-instance `(f, [b, b])` is not, `f` is declared and `b` is admitted, then `a`, `b` are separable in both orders (`A_separable`, `A_separable_rev`); `bothLinks` separates its two data (`bothLinks_separable`, `pairRegime_binary`). The constant relation and the empty relation on two points leave the pair collapsed (`everyPair_collapsed`, `noPair_collapsed`); in `everyPair` the link from 0 to 1 is derivable and the pair is still collapsed (`witness_alone_invisible`).

### 1.6 What is forced and what is admitted

**Forced, given the admissions.** Given `RungRegime`, the readout of DER-106 and the `Binary` hypothesis: the contexts are exactly the three shapes and separability is row and column visibility (with the self clause where data may be unadmitted). The exhibits are decided on their regimes.

**Admitted.** The carrier, the `Binary` hypothesis, admittedness of the data, and the chosen two-point regimes. These are the admissions without a catalog key that the module names; the catalog admission is the indexed context family (OWE-04).

### 1.7 What this node does not show

- **Minima: none stated.**
- **OPEN/OWED**, as the DAG statement lists: Magnification-dependent engine minima, and the encoding of finite settings.
- The criterion is for regimes all of whose forms are binary. For other arities it fails (see the controls), and no criterion is given.
- `witness_alone_invisible` is a statement about one regime; it does not say that a derivable link is never sufficient.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `WitnessedDifference.BinaryVisibility`, file `fm/lean/Math/WitnessedDifference/BinaryVisibility.lean`.
- **Imports**: `WitnessedDifference.RungIso`. No Mathlib.
- **Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_binary_visibility_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`.
- **Source hash in the receipt**: `270c6bf0e1649f5af32b4ac3b35174f2111d4aefb897d019fd60609ca929d032` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 24 theorems of the module; 24 are bound to this node in the DAG.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module, up to the `:=` that begins each proof.

```lean
theorem wfCtx_binary {r : RungRegime} (hb : Binary r) (c : RungCtx) :
    wfCtx r c ↔ c.form < r.forms.length ∧
      (c.slots = [none, none] ∨
        ∃ w, w < r.data ∧ (c.slots = [none, some w] ∨ c.slots = [some w, none]))

theorem separable_iff_visible {r : RungRegime} (hb : Binary r) (u v : Nat) :
    separable r u v ↔ Visible r u v

theorem collapsed_iff_not_visible {r : RungRegime} (hb : Binary r) (u v : Nat) :
    collapsed r u v ↔ ¬ Visible r u v

theorem visible_iff_rows_columns {r : RungRegime} {u v : Nat} (hu : u < r.data)
    (hv : v < r.data) :
    Visible r u v ↔
      ∃ f, f < r.forms.length ∧ ∃ w, w < r.data ∧
        (¬ (derivableRung r (f, [u, w]) ↔ derivableRung r (f, [v, w])) ∨
          ¬ (derivableRung r (f, [w, u]) ↔ derivableRung r (f, [w, v])))

theorem A_separable {r : RungRegime} (hb : Binary r) {f a b : Nat}
    (hf : f < r.forms.length) (hbd : b < r.data)
    (hlink : derivableRung r (f, [a, b])) (hself : ¬ derivableRung r (f, [b, b])) :
    separable r a b

theorem witness_alone_invisible :
    derivableRung everyPair (0, [0, 1]) ∧ collapsed everyPair 0 1

theorem unary_form_not_visible :
    separable unaryForm 0 1 ∧ ¬ Visible unaryForm 0 1 ∧ ¬ Binary unaryForm
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `Quot.sound`, `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem bound to this node depends on `Classical.choice` or `sorryAx`.

- **No axioms** (1): `iff_gap`
- **`Quot.sound`, `propext`** (21): `slots_two_iff`, `wfCtx_binary`, `wfCtx_row`, `wfCtx_column`, `visible_of_ctx`, `visible_of_separable`, `separable_of_visible`, `separable_iff_visible`, `collapsed_iff_not_visible`, `rows_columns_of_self`, `visible_iff_rows_columns`, `A_separable`, `A_separable_rev`, `bothLinks_separable`, `everyPair_collapsed`, `noPair_collapsed`, `witness_alone_invisible`, `unary_form_not_visible`, `ternary_form_not_visible`, `visible_needs_admitted`, `visible_needs_admitted_rev`
- **`propext`** (2): `binary_getD`, `pairRegime_binary`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node in the DAG

- `scripts/check_primitive_difference.py`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `tests/test_binary_visibility_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the finite computations, where present, are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/chapters/ch22_synthesis_calculus.py` and its tiers). That harness does not compute any statement of this node: a search of `code/` for the module name `BinaryVisibility` finds nothing. The checks that bear on this node are those of 3.1 and the receipt of §2.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a bound theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `Quot.sound`, `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.7.

### 4.2 Negative controls and countermodels

- The arity hypothesis is needed: regimes with a unary form, and with a ternary form, are separable and not visible (`unary_form_not_visible`, `ternary_form_not_visible`).
- The admitted-data hypothesis of item 3 is needed: with the unadmitted index 5, `Visible` holds through the self clause and no row or column differs (`visible_needs_admitted`, `visible_needs_admitted_rev`).
- Statement mutations: `tests/test_binary_visibility_mutations.py`; each mutant must fail to compile.

### 4.3 DAG edges

Parents (edges into this node):

- `DER-106` (derives; DERIVED): RungRegime Isomorphism with Rules and Sorted Requirements: Component Counts on Clean Regimes, Separability, Demand and Exhaustion Transport, and Matched-History First Counts. Imports RungIso: wf, wfCtx, separable, collapsed_iff_not_separable.
- `DER-06` (extends_to; DERIVED): Pruned 4-Tuple Regime4, Mention Irrelevance, Permutation Invariance, and Kernel Bridge. Sits beside MinimalSeparation separable4 (context enumeration on Regime4) without importing it; adds a row and column criterion on RungRegime.
- `DER-73` (extends_to; DERIVED): WDP Batch 11 Synthesis: Succession Counts, Duration Readings, Element Count Across Component-Count Isomorphism, Two-Ness, and Exhaustion. Sits beside WdpBatch11 counts on the same RungRegime carrier; adds the binary visibility criterion.
- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). Lean 4.33 core is the host logic.
- `OWE-04` (requires_admission; OWED): Post-Seal Unfreezing Mechanisms: Multiplicity, Indexed Family, or Dynamics (M1-M3). Contexts are the well-formed context family of RungIso over a regime.

Children (edges out of this node):

- None. The node is a leaf of the DAG at the time of writing.
