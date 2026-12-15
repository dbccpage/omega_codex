import Aleph.«0.1.5.5.0.LiftSchedules»

/-!
# Aleph.Discovery.DiagonalFlip — the fixed-point-free diagonal, general value type

AuthorityEffect: None.

Provenance. Migrated residue of `fm/lean/Math/WitnessedDifference/DiagonalFlip.lean`
(local stale estate `agg1282`, 2026-12-13; sha256
`2f99081bfdb1105120c9c9da517b8e7180c789711c7aa54036c83233296250d3`, 140 lines,
12 theorems, no imports), itself a core-only reconstruction of the legacy
`19L57G1` diagonal combinator named in that file's header. Fence: the local
estate is NOT pinned main `d97c6593`; owner search and compilation below are
against the local estate / an assembled closure of it, not the exact tree.

Owner check (statement level, local Aleph, 651 files; see
`notes/B_lean_residue.md`). Aleph already owns two special cases and they are
NOT restated as new results here:
* `Aleph.LiftSchedules.cantor_no_surjection` (`0.1.5.5.0.LiftSchedules`):
  `P → (P → Bool)` misses a row, witness form, `Bool` values only.
* `self_hosting_diagonal_obstruction` (`1.1.0.0.34.GaussianIntQuantumReadout`):
  `Nat → Nat → Bool` evaluator form only.
No Aleph declaration was found for a general value type `V` with a
fixed-point-free flip, for `Fin c` values with `2 ≤ c`, or for the sharpness
fixtures (`Unit`, `Fin 1`, identity flip). That residue is what this module
carries; it should join `Aleph.LiftSchedules`' Cantor owner as its general
form, filed here under `Discovery` until that merge is reviewed. The single
bridge corollary `cantor_bool_witness` derives the owner's exact statement
shape from the general lemma (relationship: instance; verification: the
derivation below, plus the type-ascription control
`owner_statement_typechecks`).

holds_on Terms: `S0_lean_core_host` (Lean 4 core, implicit `Init` only, plus
the one Aleph import above for the bridge); the flip `flip : V → V` and its
fixed-point-freeness `∀ a, flip a ≠ a` are hypotheses, supplied for `Bool` by
`not` and for `Fin c`, `2 ≤ c`, by `flipFin`. No Mathlib, no `sorry`/`admit`/
`axiom`/`native_decide`/`Float`; exact `Nat`/`Fin` arithmetic only.

Domain/codomain/regularity: `diagFlip flip F : I → V` for `F : I → I → V`,
`I : Sort u`, `V : Sort v`; no decidability, finiteness, or inhabitance
hypothesis on `I` or `V` for the general lemmas.

Boundary checks: `unit_family_onto`, `fin_one_family_onto`, and
`identity_flip_row_eq_diagonal` show the fixed-point-free hypothesis cannot
be dropped; `empty_index_not_onto` is the degenerate-index control;
`finite_table_control` is a positive-detection finite case with computed
diagonal values.

What this does not establish: no cardinality theory, no computability or
halting statement, no physics, no claim about ANA-668-ALEPH / ANA-666-ONE
(paper contents unfetched; thematic relevance to obstruction/difference
only), and no rewriting of the two existing Aleph owners to import this
module. The source's `self_hosting_shape` and
`diagonal_non_exhaustion_instance` restatements are deliberately omitted:
their statements duplicate the Gaussian/LiftSchedules owners above.
-/

namespace Aleph.Discovery.DiagonalFlip

universe u v

/-- Square evaluation followed by a pointwise endomap:
`diagFlip flip F i = flip (F i i)`. -/
def diagFlip {I : Sort u} {V : Sort v} (flip : V → V) (F : I → I → V) : I → V :=
  fun i => flip (F i i)

/-- Independent expected-behaviour control: the diagonal at `i` is the flip
of the diagonal entry, by definition. -/
theorem diagFlip_apply {I : Sort u} {V : Sort v} (flip : V → V) (F : I → I → V)
    (i : I) : diagFlip flip F i = flip (F i i) :=
  rfl

/-- If `flip` has no fixed point, the flipped diagonal differs from every
row of `F`. -/
theorem diagFlip_ne_row {I : Sort u} {V : Sort v} (flip : V → V)
    (hflip : ∀ a, flip a ≠ a) (F : I → I → V) (i : I) :
    F i ≠ diagFlip flip F := by
  intro h
  exact hflip (F i i) (congrFun h i).symm

/-- Witness form (new in this migration; the source carried it only for
`Nat`-indexed `Fin c` sequences): some function `I → V` is no row of `F`,
namely the flipped diagonal. This is the form of the Aleph owner's
`cantor_no_surjection`. -/
theorem exists_row_missed {I : Sort u} {V : Sort v} (flip : V → V)
    (hflip : ∀ a, flip a ≠ a) (F : I → I → V) :
    ∃ g : I → V, ∀ i, F i ≠ g :=
  ⟨diagFlip flip F, fun i => diagFlip_ne_row flip hflip F i⟩

/-- Non-surjectivity form: no family `F : I → (I → V)` is onto `I → V` when
`V` carries a fixed-point-free self-map. -/
theorem no_onto_family {I : Sort u} {V : Sort v} (flip : V → V)
    (hflip : ∀ a, flip a ≠ a) (F : I → I → V) :
    ¬ ∀ g : I → V, ∃ i, F i = g := by
  intro h
  obtain ⟨i, hi⟩ := h (diagFlip flip F)
  exact diagFlip_ne_row flip hflip F i hi

/-- Degenerate control: with an empty index type there is no row at all, so
non-surjectivity holds for a second, independent reason (no flip needed).
This fences `no_onto_family` against reading the obstruction into the
empty case. -/
theorem empty_index_not_onto {V : Sort v} (F : Empty → Empty → V) :
    ¬ ∀ g : Empty → V, ∃ i, F i = g :=
  fun h => (h (fun i => i.elim)).elim fun i => i.elim

/-- `Bool` has the fixed-point-free flip `not`. -/
theorem not_fixed_point_free : ∀ b : Bool, (!b) ≠ b := by decide

/-- Bridge corollary: the exact statement shape of the existing Aleph owner
`Aleph.LiftSchedules.cantor_no_surjection`, derived from the general lemma
at `V = Bool`, `flip = not`. Relationship: instance. This is not a new
Bool result; the owner remains `LiftSchedules`. -/
theorem cantor_bool_witness {P : Type u} (f : P → (P → Bool)) :
    ∃ g : P → Bool, ∀ p : P, f p ≠ g :=
  exists_row_missed (fun b => !b) not_fixed_point_free f

/-- Control that the bridge statement above really is the owner's statement:
the owner's theorem typechecks against the same ascription. If the owner
statement drifts, this fails to compile. -/
theorem owner_statement_typechecks :
    ∀ {P : Type u} (f : P → (P → Bool)), ∃ g : P → Bool, ∀ p : P, f p ≠ g :=
  fun f => Aleph.LiftSchedules.cantor_no_surjection f

/-- Explicit flip on `Fin c` for `2 ≤ c`: send `0` to `1` and everything
else to `0`. -/
def flipFin (c : Nat) (hc : 2 ≤ c) (x : Fin c) : Fin c :=
  if x.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- Positive-detection control for `flipFin`: its computed values on
`Fin 3`. A wrong branch (e.g. identity) fails this `decide`. -/
theorem flipFin_values :
    flipFin 3 (by decide) 0 = 1 ∧ flipFin 3 (by decide) 1 = 0 ∧
      flipFin 3 (by decide) 2 = 0 := by
  decide

/-- `flipFin c` has no fixed point when `2 ≤ c`. -/
theorem flipFin_ne (c : Nat) (hc : 2 ≤ c) (x : Fin c) :
    flipFin c hc x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  unfold flipFin at hv
  split at hv <;> simp_all

/-- No `Nat`-indexed family of `Fin c` sequences is onto `Nat → Fin c`,
for `2 ≤ c`. -/
theorem fin_family_not_onto (c : Nat) (hc : 2 ≤ c) (S : Nat → Nat → Fin c) :
    ¬ ∀ g : Nat → Fin c, ∃ n, S n = g :=
  no_onto_family (flipFin c hc) (flipFin_ne c hc) S

/-- Witness form for `Fin c` sequences (the source's `seq_uncountable`,
renamed: no cardinality claim is made here). -/
theorem fin_seq_missed_row (c : Nat) (hc : 2 ≤ c) (S : Nat → Nat → Fin c) :
    ∃ d : Nat → Fin c, ∀ n, S n ≠ d :=
  exists_row_missed (flipFin c hc) (flipFin_ne c hc) S

/-- Positive-detection finite control, obstruction present: for the explicit
table `F : Fin 2 → Fin 2 → Fin 3` below, the flipped diagonal computes to
`(1, 1)` (rows `(0, 2)` and `(1, 0)`) and differs from both rows, at the diagonal coordinate in each
case. Expected values stated independently of `diagFlip`'s definition. -/
theorem finite_table_control :
    diagFlip (flipFin 3 (by decide))
        (fun i j : Fin 2 => (⟨(i.val + 2 * j.val) % 3, by omega⟩ : Fin 3)) 0 = 1 ∧
      diagFlip (flipFin 3 (by decide))
        (fun i j : Fin 2 => (⟨(i.val + 2 * j.val) % 3, by omega⟩ : Fin 3)) 1 = 1 ∧
      (fun i j : Fin 2 => (⟨(i.val + 2 * j.val) % 3, by omega⟩ : Fin 3)) 0 ≠
        diagFlip (flipFin 3 (by decide))
          (fun i j : Fin 2 => (⟨(i.val + 2 * j.val) % 3, by omega⟩ : Fin 3)) ∧
      (fun i j : Fin 2 => (⟨(i.val + 2 * j.val) % 3, by omega⟩ : Fin 3)) 1 ≠
        diagFlip (flipFin 3 (by decide))
          (fun i j : Fin 2 => (⟨(i.val + 2 * j.val) % 3, by omega⟩ : Fin 3)) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    revert h0
    decide
  · intro h
    have h1 := congrFun h 1
    revert h1
    decide

/-- Sharpness fixture: with the one-point value type (whose only self-map
has a fixed point) the constant family is onto `Nat → Unit`, so the
fixed-point-free hypothesis cannot be dropped. -/
theorem unit_family_onto :
    ∀ g : Nat → Unit, ∃ n, (fun (_ _ : Nat) => ()) n = g :=
  fun _ => ⟨0, funext fun _ => rfl⟩

/-- Sharpness fixture: `Fin 1` (the case `c = 1`, excluded by `2 ≤ c`):
the constant family is onto `Nat → Fin 1`. -/
theorem fin_one_family_onto :
    ∀ g : Nat → Fin 1, ∃ n, (fun (_ _ : Nat) => (0 : Fin 1)) n = g := by
  intro g
  refine ⟨0, funext fun m => ?_⟩
  apply Fin.ext
  have := (g m).isLt
  simp only
  omega

/-- Sharpness fixture: with the identity flip on `Bool` (every point fixed)
the diagonal of the constant-`true` family equals a row, so
`diagFlip_ne_row` fails without its hypothesis. -/
theorem identity_flip_row_eq_diagonal :
    ∃ i : Nat, (fun (_ _ : Nat) => true) i =
      diagFlip (fun b : Bool => b) (fun (_ _ : Nat) => true) :=
  ⟨0, rfl⟩

end Aleph.Discovery.DiagonalFlip

-- Axiom audit: every declaration above, reconciled against the census in
-- notes/B_lean_residue.md (2 defs + 16 theorems).
#print axioms Aleph.Discovery.DiagonalFlip.diagFlip
#print axioms Aleph.Discovery.DiagonalFlip.diagFlip_apply
#print axioms Aleph.Discovery.DiagonalFlip.diagFlip_ne_row
#print axioms Aleph.Discovery.DiagonalFlip.exists_row_missed
#print axioms Aleph.Discovery.DiagonalFlip.no_onto_family
#print axioms Aleph.Discovery.DiagonalFlip.empty_index_not_onto
#print axioms Aleph.Discovery.DiagonalFlip.not_fixed_point_free
#print axioms Aleph.Discovery.DiagonalFlip.cantor_bool_witness
#print axioms Aleph.Discovery.DiagonalFlip.owner_statement_typechecks
#print axioms Aleph.Discovery.DiagonalFlip.flipFin
#print axioms Aleph.Discovery.DiagonalFlip.flipFin_values
#print axioms Aleph.Discovery.DiagonalFlip.flipFin_ne
#print axioms Aleph.Discovery.DiagonalFlip.fin_family_not_onto
#print axioms Aleph.Discovery.DiagonalFlip.fin_seq_missed_row
#print axioms Aleph.Discovery.DiagonalFlip.finite_table_control
#print axioms Aleph.Discovery.DiagonalFlip.unit_family_onto
#print axioms Aleph.Discovery.DiagonalFlip.fin_one_family_onto
#print axioms Aleph.Discovery.DiagonalFlip.identity_flip_row_eq_diagonal
