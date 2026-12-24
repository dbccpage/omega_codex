---
id: "DER-403"
code: "HORN-ABOVE-POINT-CONVERSE-EVERY-CARRIER"
title: "Horn Above-Point Converse on Every Carrier: Transfer above the Point Is Entailment of r x x -> x = y, without Decidable Equality"
stage: "06_wdp"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
uuid: "19981c58-30b7-5f77-b408-98627826cb5b"
spine_rung: "2"
dag_layer: "1_PRE_SEAL_MARK_AND_TORSOR"
parents:
  - "OWE-01"
  - "DER-112"
children: []
ledger_rows:
  - "N03"
lean_module: "WitnessedDifference.HornAbovePointConverse"
lean_file: "fm/lean/Math/WitnessedDifference/HornAbovePointConverse.lean"
receipt: "dag/derivations/06_wdp/evidence/lean_receipts/wdp_horn_above_point_converse_verification.json"
lean_theorems:
  - "bool_pair_search"
  - "clause_search"
  - "set_search"
  - "exists_violation"
  - "atom_transfer"
  - "upd_keeps"
  - "falseCount_upd_lt"
  - "below_upd"
  - "one_round"
  - "search_ends"
  - "seed_below"
  - "transfers_above_point_imp_entails_forces_singleton"
  - "transfers_above_point_iff_entails_forces_singleton"
  - "predicate_carrier_instance"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_horn_above_point_converse_mutations.rs"
  - "code/rust/tests/spine/supply.rs"
rust_oracle: "code/rust/math/information_theory/supply.rs"
test_tiers:
  unit: "code/rust/tests/spine/supply.rs"
  integration: "code/rust/tests/spine/supply.rs"
  e2e: "code/rust/tests/spine/supply.rs"
  mutation: "code/rust/checks/checks_g09/tests/test_horn_above_point_converse_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-403: Horn Above-Point Converse on Every Carrier: Transfer above the Point Is Entailment of r x x -> x = y, without Decidable Equality

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-403` (`HORN-ABOVE-POINT-CONVERSE-EVERY-CARRIER`), proposed bucket `DERIVED`, proposed status `LEAN4_AND_PYTHON_VERIFIED`, proposed DAG layer `1_PRE_SEAL_MARK_AND_TORSOR`. Proposed place in `../08_spine/codex_spine.md`: rung 2 (Distinction). Registered in `dag/derivation_dag.json` on 2026-11-12.

- **Result kind**: DERIVED.
- **Layer of the claim**: formal distinction. No operational specification and no performed witnessing is stated.
- **Source**: New statements, core only, over the grammar of `fm/lean/Math/Logic/HornSoundnessTransfer.lean` (DER-112). No legacy Lean is reconstructed; the legacy source of DER-112 names carriers without decidable identity as an unclosed residual.
- **Owed node addressed**: OWE-45, by its first discharge route: a core-only Lean theorem of the stated shape with no instance.

### 1.2 Statement proposed for the DAG

Statement as registered in `dag/derivation_dag.json`:

> In fm/lean/Math/WitnessedDifference/HornAbovePointConverse.lean (formal distinction only, about the two-variable Horn grammar of DER-112): for every clause set phi with TransfersAbovePoint phi, every carrier alpha : Type with no DecidableEq argument, and every relation r on alpha with Holds r phi, the clause r x x -> x = y holds on r (transfers_above_point_imp_entails_forces_singleton); hence TransfersAbovePoint phi is equivalent to: on every type every model satisfies that clause (transfers_above_point_iff_entails_forces_singleton). The case split on x = y is replaced by a decidable search in the grammar: a Boolean table on Bool kept below the pullback of r along false to x, true to y is not a model, so some clause is violated at some pair (exists_violation); the head is falsum (absurd), the identity atom off the diagonal (x = y), or a relation atom that adds one entry (one_round); four entries bound the search (falseCount_upd_lt, search_ends). DERIVED; nothing about grammars with more variables, other atoms or carriers in other universes.

### 1.3 What is supplied

Admission named for the node and the owed node that provides it:

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).

Supplied in the statements themselves, without a catalog key:

- The grammar of DER-112: two variables, five atoms, falsum, clause bodies as lists, carriers in `Type`.

### 1.4 Definitions

- `tbl g u v := g u v = true`, the relation of a Boolean table on `Bool`.
- `Viol g c u v := (∀ a ∈ c.body, a.eval (tbl g) u v) ∧ ¬ c.head.eval (tbl g) u v`, decidable.
- `emb x y : Bool → α := fun u => cond u y x`; `Below r x y g := ∀ u v, g u v = true → r (emb x y u) (emb x y v)`.
- `upd g u' v'` sets one more entry; `falseCount g` counts the `false` entries; `seed u v := !u && !v`.

### 1.5 Results

1. **Search in the grammar.** A table that is not a model has a violated clause at some pair of `Bool` (`bool_pair_search`, `clause_search`, `set_search`, `exists_violation`).
2. **Tables below a model.** Atoms true on a table below `r` are true on `r` along `emb` (`atom_transfer`); adding an entry asserted by `r` keeps the table below `r` (`below_upd`) and lowers the count of `false` entries (`falseCount_upd_lt`).
3. **The search ends.** One round either yields `x = y` or hands a table with fewer `false` entries to the next round (`one_round`); by induction on the bound it yields `x = y` (`search_ends`), starting from `seed` (`seed_below`).
4. **The converse.** `transfers_above_point_imp_entails_forces_singleton` with no instance argument, and `transfers_above_point_iff_entails_forces_singleton`. `predicate_carrier_instance` states it at the carrier `Nat → Prop`, for which the host supplies no decidable equality.

### 1.6 What is forced and what is admitted

**Forced, given the admissions.** Given the grammar of DER-112: transfer above the point and entailment of `r x x -> x = y` are the same property of a clause set, on every carrier in `Type`.

**Admitted.** The grammar and the universe of carriers. No decidable equality on the carrier.

### 1.7 What this node does not show

- Nothing about clause grammars with more variables, with other atoms, or with carriers in other universes.
- The search bound (four entries) is a feature of the two-point test carrier; it is not stated as a minimum in any comparison class.
- No statement about `Transfers` (all types) beyond what DER-112 carries.
- No minimum or lower bound is claimed.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `WitnessedDifference.HornAbovePointConverse`, file `fm/lean/Math/WitnessedDifference/HornAbovePointConverse.lean`.
- **Imports**: `HornSoundnessTransfer`. No Mathlib.
- **Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_horn_above_point_converse_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`. Generated and then checked with `--verify-receipt` on 2026-11-12.
- **Source hash in the receipt**: `d00042bdb982f89ce76a894aecce027b638b397dbd4a4828cde24404260f0e45` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 14 theorems of the module; all 14 are listed in the front matter.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module by script, up to the `:=` (or the first pattern-matching arm) that begins each proof.

```lean
theorem exists_violation (phi : ClauseSet) (g : Bool → Bool → Bool)
    (h : ¬ Holds (tbl g) phi) : ∃ c ∈ phi, ∃ u v, Viol g c u v

theorem atom_transfer {α : Type} (r : α → α → Prop) (x y : α) (g : Bool → Bool → Bool)
    (hb : Below r x y g) (u v : Bool) (a : Atom) :
    a.eval (tbl g) u v → a.eval r (emb x y u) (emb x y v)

theorem falseCount_upd_lt (g : Bool → Bool → Bool) (u' v' : Bool) (h : ¬ g u' v' = true) :
    falseCount (upd g u' v') < falseCount g

theorem below_upd {α : Type} (r : α → α → Prop) (x y : α) (g : Bool → Bool → Bool)
    (hb : Below r x y g) (u' v' : Bool) (hr : r (emb x y u') (emb x y v')) :
    Below r x y (upd g u' v')

theorem one_round (phi : ClauseSet) (hT : TransfersAbovePoint phi) {α : Type}
    (r : α → α → Prop) (hphi : Holds r phi) (x y : α) (g : Bool → Bool → Bool)
    (hg : g false false = true) (hb : Below r x y g)
    (next : ∀ g' : Bool → Bool → Bool, falseCount g' < falseCount g →
      g' false false = true → Below r x y g' → x = y) : x = y

theorem search_ends (phi : ClauseSet) (hT : TransfersAbovePoint phi) {α : Type}
    (r : α → α → Prop) (hphi : Holds r phi) (x y : α) :
    ∀ (n : Nat) (g : Bool → Bool → Bool), falseCount g < n → g false false = true →
      Below r x y g → x = y

theorem seed_below {α : Type} (r : α → α → Prop) (x y : α) (hx : r x x) :
    Below r x y seed

theorem transfers_above_point_imp_entails_forces_singleton
    (phi : ClauseSet) (h : TransfersAbovePoint phi) (α : Type)
    (r : α → α → Prop) (hphi : Holds r phi) : ClauseHolds r forcesSingleton

theorem transfers_above_point_iff_entails_forces_singleton (phi : ClauseSet) :
    TransfersAbovePoint phi ↔
      ∀ (α : Type) (r : α → α → Prop), Holds r phi → ClauseHolds r forcesSingleton

theorem predicate_carrier_instance (phi : ClauseSet) (h : TransfersAbovePoint phi)
    (r : (Nat → Prop) → (Nat → Prop) → Prop) (hphi : Holds r phi) (p q : Nat → Prop)
    (hp : r p p) : p = q
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `Quot.sound`, `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem of the module depends on `Classical.choice` or `sorryAx`.

- **No axioms** (6): `bool_pair_search`, `clause_search`, `atom_transfer`, `upd_keeps`, `below_upd`, `seed_below`
- **`Quot.sound`, `propext`** (6): `falseCount_upd_lt`, `one_round`, `search_ends`, `transfers_above_point_imp_entails_forces_singleton`, `transfers_above_point_iff_entails_forces_singleton`, `predicate_carrier_instance`
- **`propext`** (2): `set_search`, `exists_violation`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node

- `scripts/check_primitive_difference.py --module WitnessedDifference.HornAbovePointConverse`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `tests/test_horn_above_point_converse_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`. Run on 2026-11-12: the original compiles and every mutant fails.
- Rust, finite instances only: `der_403` in `code/rust/math/information_theory/supply.rs`, tests `der_403_*`: the 192-clause grammar (bodies as sets); for every single clause and every unordered pair of distinct clauses (18,528 sets) the search stops with at most 4 entries in at most 4 rounds, the bound 4 is attained, and it stops at a head exactly when the set transfers on the two-point carrier; for the same sets, transfer on the two-point carrier holds exactly when every model on 1, 2 and 3 points satisfies `r x x -> x = y`; tables stay below every model on at most 2 points. Sets of three or more clauses are not enumerated. Run with `cargo test --test spine_supply`. On a finite carrier every relation is decidable, so these checks say nothing about the logical principles over arbitrary types; the Lean module is the derivation.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the Rust computations are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/genesis_and_sn.py` and its tiers). That harness does not compute any statement of this node. The checks that bear on this node are those of 3.1 and the receipt of §2. Until the node is registered in `dag/derivation_dag.json` the audit cannot match this paper's id.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a listed theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `Quot.sound`, `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.7.

### 4.2 Negative controls and countermodels

- `forces_singleton_countermodel` of DER-112: `r x x -> x = y` transfers above the point without entailing irreflexivity, so the conclusion here cannot be strengthened to `irreflClause`. Mutant M1 of the mutation test makes that change and must fail.
- The Rust test `der_403_mutation_falsum_criterion_fails_with_identity` shows that the falsum criterion of the pure fragment is false once the identity atom is allowed.
- Statement mutations: `tests/test_horn_above_point_converse_mutations.py`, 7 mutants (among them: the seed at the other corner, an update that adds nothing, `Below` reversed, the embedding swapped); each must fail to compile.

### 4.3 DAG edges (proposed)

Parents (edges into this node):

- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). Lean core host admission S0 for the core-only module.
- `DER-112` (derives; DERIVED): Horn-Clause Soundness Transfer: Falsum Criterion and Identity-Atom Countermodel. Uses the grammar and `Atom.eval`, `Head.eval`, `ClauseHolds`, `Holds`, `TransfersAbovePoint`, `forcesSingleton`, `forcesSingleton_holds_iff` and `transfers_above_point_of_entails_forces_singleton`; removes the `DecidableEq` instance from that node's converse.

Children (edges out of this node):

- None proposed.
