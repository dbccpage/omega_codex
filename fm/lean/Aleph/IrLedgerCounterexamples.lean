import Init
import Aleph.IrLedgerCore

set_option autoImplicit false

/-!
# 3.4.IrLedgerCounterexamples.lean — Regression Counterexamples (C01..C17, Part 4)

Explicit core-only Lean 4.33.0 counterexample regression suite integrated from
atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/ir/review.md and fm/lean/Aleph/.
Covers: C01, C03, C04, C05, C07, C08, C09 (4-vertex star tree, β = 0), C10
(K₄ 3-coloring closed-walk survival vs no global section), C11, C15, C16, C17,
and Part 4's minimal 3-history Clock vs Spin underdetermination witness.
Zero Mathlib, zero sorry, zero dmit, zero custom axioms.
-/

/-
  Aleph/Counterexamples.lean
  Explicit regression checks for ledger counterexamples:
  C01, C03, C04, C05, C07, C08, C09, C10, C11, C15, C16, C17,
  plus Part 4's minimal 3-history Clock vs Spin underdetermination witness.
  Core Lean 4 only (`import Init` via sibling modules).
  Zero `sorry`, zero `admit`, zero custom axioms.
-/


namespace One.IrLedgerCounterexamples

open One.IrLedger.Foundation
open One.IrLedger.Exhaustion
open One.IrLedger.Comparison
open One.IrLedger.IR

/-- C01: Identical local record multisets do not determine cross-record composition. -/
theorem c01_local_records_not_composition :
    ∃ t₁ t₂ : Pres Bool Bool,
      localView t₁ = localView t₂ ∧
      (¬ ∃ r s : Rec Bool Bool, hasTrace t₁ r s) ∧
      (∃ r s : Rec Bool Bool, hasTrace t₂ r s) :=
  local_records_do_not_determine_incidence

/-- C03: Coherent loop `L+` and comparison loop `L-` agree after forgetting orientation
    yet are not isomorphic under any role-preserving port bijection. -/
theorem c03_orientation_obstruction :
    (∀ i j : Bool, (∃ a b, Lplus (i, a) (j, b)) ↔ (∃ a b, Lminus (i, a) (j, b))) ∧
    ¬ ∃ e : Bijection Port2,
        (∀ x, (e.toFun x).2 = x.2) ∧
        (∀ x y, Lminus x y ↔ Lplus (e.toFun x) (e.toFun y)) :=
  ⟨forget_orientation_equal, orientation_forget_obstruction⟩

/-- C04: Blocking alone admits the 2-element Boolean monoid `(Bool, ||)` with nontrivial
    idempotent `true || true = true`; it does not force unbounded arithmetic. -/
theorem c04_boolean_blocking_quotient :
    (Bool.or false false = false) ∧
    (Bool.or false true = true) ∧
    (Bool.or true false = true) ∧
    (Bool.or true true = true) ∧
    (∀ b : Bool, Bool.or b false = b ∧ Bool.or false b = b) ∧
    (∀ a b c : Bool, Bool.or (Bool.or a b) c = Bool.or a (Bool.or b c)) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro b; cases b <;> decide
  · intro a b c; cases a <;> cases b <;> cases c <;> decide

/-- C05: A single role-reversing gluing between two distinct records is irreducible under
    coherent (opposite-role) contraction, refuting the claim that 2 gluings are universally
    necessary for blocking predicate `B`. -/
def coherentEligible (e : Port2 × Port2) : Prop :=
  e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2

theorem c05_single_role_reversing_gluing_irreducible :
    let e : Port2 × Port2 := ((false, true), (true, true))
    e.1.1 ≠ e.2.1 ∧ ¬ coherentEligible e := by
  dsimp [coherentEligible]
  exact ⟨by decide, fun h => h.2 rfl⟩

/-- C07: Exhaustion spectrum `{1, 2}` has distinct minimum and maximum depths (`1 ≠ 2`). -/
theorem c07_non_unique_exhaustion_depth :
    let S : Spectrum := fun n => n = 1 ∨ n = 2
    IsMin S 1 ∧ IsMax S 2 ∧ (1 : Nat) ≠ 2 := by
  refine ⟨⟨Or.inl rfl, ?_⟩, ⟨Or.inr rfl, ?_⟩, by decide⟩
  · intro u hu; rcases hu with rfl | rfl <;> omega
  · intro u hu; rcases hu with rfl | rfl <;> omega

/-- C08: The ordered pair `(0, 1)` cannot occur in the extremal exhaustion monoid `I_*`. -/
theorem c08_zero_one_not_in_Istar : ¬ Istar ⟨0, 1⟩ := by
  rintro (h | ⟨h1, _⟩)
  · injection h with _ hb; omega
  · dsimp at h1; omega

/-- C09: Four-vertex star tree (`center` with states `Fin 3`, 3 leaves with states `Unit`)
    where `D₁ = {0,1}`, `D₂ = {1,2}`, `D₃ = {0,2}`.
    Pairwise intersections are nonempty, so every leaf-based closed walk survives,
    yet `D₁ ∩ D₂ ∩ D₃ = ∅`, so no global section exists (with cycle rank `β = 0`). -/
inductive Star4 | center | l1 | l2 | l3 deriving DecidableEq

def starEdge : Star4 → Star4 → Prop
  | .center, .l1 | .l1, .center => True
  | .center, .l2 | .l2, .center => True
  | .center, .l3 | .l3, .center => True
  | _, _ => False

def starDomain : Star4 → Fin 3 → Prop
  | .l1, c => c.val = 0 ∨ c.val = 1
  | .l2, c => c.val = 1 ∨ c.val = 2
  | .l3, c => c.val = 0 ∨ c.val = 2
  | .center, _ => True

def starNet : SymNetwork where
  V := Star4
  X := fun v => match v with | .center => Fin 3 | _ => Unit
  edge := starEdge
  edge_symm := by intro u v e; cases u <;> cases v <;> exact e
  R := fun {u v} _ x y => match u, v with
    | .center, .l1 => starDomain .l1 x
    | .l1, .center => starDomain .l1 y
    | .center, .l2 => starDomain .l2 x
    | .l2, .center => starDomain .l2 y
    | .center, .l3 => starDomain .l3 x
    | .l3, .center => starDomain .l3 y
    | _, _ => False
  R_symm := by
    intro u v e x y h
    cases u <;> cases v <;> first | exact h | cases e

private theorem star_pairwise_inter (j k : Star4) (hj : j ≠ .center) (hk : k ≠ .center) :
    ∃ c : Fin 3, starDomain j c ∧ starDomain k c := by
  cases j <;> cases k
  · exact absurd rfl hj
  · exact absurd rfl hj
  · exact absurd rfl hj
  · exact absurd rfl hj
  · exact absurd rfl hk
  · exact ⟨⟨0, by omega⟩, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨⟨1, by omega⟩, Or.inr rfl, Or.inl rfl⟩
  · exact ⟨⟨0, by omega⟩, Or.inl rfl, Or.inl rfl⟩
  · exact absurd rfl hk
  · exact ⟨⟨1, by omega⟩, Or.inl rfl, Or.inr rfl⟩
  · exact ⟨⟨1, by omega⟩, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨⟨2, by omega⟩, Or.inr rfl, Or.inr rfl⟩
  · exact absurd rfl hk
  · exact ⟨⟨0, by omega⟩, Or.inl rfl, Or.inl rfl⟩
  · exact ⟨⟨2, by omega⟩, Or.inr rfl, Or.inr rfl⟩
  · exact ⟨⟨0, by omega⟩, Or.inl rfl, Or.inl rfl⟩

/-- Non-dependent reachability invariant on `starNet` walks ending at a leaf. -/
private def StarProp : ∀ {u v : Star4}, WalkPath starNet.edge u v → Prop
  | .center, .l1, γ => ∀ j : Star4, j ≠ .center → ∃ c : Fin 3, starDomain j c ∧ PathReach starNet γ c ()
  | .center, .l2, γ => ∀ j : Star4, j ≠ .center → ∃ c : Fin 3, starDomain j c ∧ PathReach starNet γ c ()
  | .center, .l3, γ => ∀ j : Star4, j ≠ .center → ∃ c : Fin 3, starDomain j c ∧ PathReach starNet γ c ()
  | .l1, .l1, γ => PathReach starNet γ () ()
  | .l1, .l2, γ => PathReach starNet γ () ()
  | .l1, .l3, γ => PathReach starNet γ () ()
  | .l2, .l1, γ => PathReach starNet γ () ()
  | .l2, .l2, γ => PathReach starNet γ () ()
  | .l2, .l3, γ => PathReach starNet γ () ()
  | .l3, .l1, γ => PathReach starNet γ () ()
  | .l3, .l2, γ => PathReach starNet γ () ()
  | .l3, .l3, γ => PathReach starNet γ () ()
  | _, _, _ => True

private theorem star_walk_prop {u v : Star4} (γ : WalkPath starNet.edge u v) : StarProp γ := by
  induction γ with
  | nil a =>
      cases a <;> first | exact trivial | exact rfl
  | @cons a w b e rest ih =>
      match a, w, b with
      | .center, .l1, .l1 | .center, .l1, .l2 | .center, .l1, .l3 =>
          intro j hj
          obtain ⟨c, hcj, hcw⟩ := star_pairwise_inter j .l1 hj (by intro h; cases h)
          exact ⟨c, hcj, ⟨(), hcw, ih⟩⟩
      | .center, .l2, .l1 | .center, .l2, .l2 | .center, .l2, .l3 =>
          intro j hj
          obtain ⟨c, hcj, hcw⟩ := star_pairwise_inter j .l2 hj (by intro h; cases h)
          exact ⟨c, hcj, ⟨(), hcw, ih⟩⟩
      | .center, .l3, .l1 | .center, .l3, .l2 | .center, .l3, .l3 =>
          intro j hj
          obtain ⟨c, hcj, hcw⟩ := star_pairwise_inter j .l3 hj (by intro h; cases h)
          exact ⟨c, hcj, ⟨(), hcw, ih⟩⟩
      | .l1, .center, .l1 | .l1, .center, .l2 | .l1, .center, .l3 =>
          obtain ⟨c, hc, hrest⟩ := ih .l1 (by intro h; cases h)
          exact ⟨c, hc, hrest⟩
      | .l2, .center, .l1 | .l2, .center, .l2 | .l2, .center, .l3 =>
          obtain ⟨c, hc, hrest⟩ := ih .l2 (by intro h; cases h)
          exact ⟨c, hc, hrest⟩
      | .l3, .center, .l1 | .l3, .center, .l2 | .l3, .center, .l3 =>
          obtain ⟨c, hc, hrest⟩ := ih .l3 (by intro h; cases h)
          exact ⟨c, hc, hrest⟩
      | .center, .center, _ | .l1, .l1, _ | .l1, .l2, _ | .l1, .l3, _
      | .l2, .l1, _ | .l2, .l2, _ | .l2, .l3, _
      | .l3, .l1, _ | .l3, .l2, _ | .l3, .l3, _ => exact False.elim e
      | .center, _, .center | .l1, _, .center | .l2, _, .center | .l3, _, .center => exact trivial

/-- C09: Complete 4-vertex star tree (`β = 0`) obstruction:
    every leaf-based closed walk survives for its unique local state `()`,
    yet no global section exists. -/
theorem c09_four_vertex_tree_no_global_section :
    ClosedWalkSurvival starNet .l1 () ∧
    ClosedWalkSurvival starNet .l2 () ∧
    ClosedWalkSurvival starNet .l3 () ∧
    ¬ Nonempty (GlobalSection starNet) := by
  refine ⟨fun γ => star_walk_prop γ, fun γ => star_walk_prop γ, fun γ => star_walk_prop γ, ?_⟩
  rintro ⟨σ⟩
  have h1 : starDomain .l1 (σ.val .center) := σ.sat (u := .center) (v := .l1) trivial
  have h2 : starDomain .l2 (σ.val .center) := σ.sat (u := .center) (v := .l2) trivial
  have h3 : starDomain .l3 (σ.val .center) := σ.sat (u := .center) (v := .l3) trivial
  dsimp [starDomain] at h1 h2 h3
  omega

/-- C10: `K₄` with 3 colors (`Fin 3`) and inequality (`≠`) edge relations:
    every state survives every closed walk (`l ≥ 0`), yet no global 3-coloring exists. -/
def k4Net : SymNetwork where
  V := Fin 4
  X := fun _ => Fin 3
  edge := fun u v => u ≠ v
  edge_symm := fun h => h.symm
  R := fun _ x y => x ≠ y
  R_symm := fun _ _ _ h => h.symm

/-- Every `x : Fin 3` has at least two distinct neighbors, so any non-trivial walk `u → w → ... → v`
    of length `≥ 2` in `K₄` reaches any color `z : Fin 3` (and in particular `z = x` on closed walks). -/
private theorem fin3_other (a : Fin 3) : ∃ b : Fin 3, a ≠ b :=
  match a with
  | ⟨0, _⟩ => ⟨⟨1, by omega⟩, fun h => by injection h with hv; omega⟩
  | ⟨1, _⟩ => ⟨⟨0, by omega⟩, fun h => by injection h with hv; omega⟩
  | ⟨2, _⟩ => ⟨⟨0, by omega⟩, fun h => by injection h with hv; omega⟩

private theorem fin3_avoid_two (a b : Fin 3) : ∃ c : Fin 3, a ≠ c ∧ c ≠ b := by
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => exact ⟨⟨1, by omega⟩, fun h => by injection h with hv; omega, fun h => by injection h with hv; omega⟩
  | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨⟨2, by omega⟩, fun h => by injection h with hv; omega, fun h => by injection h with hv; omega⟩
  | ⟨0, _⟩, ⟨2, _⟩ => exact ⟨⟨1, by omega⟩, fun h => by injection h with hv; omega, fun h => by injection h with hv; omega⟩
  | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨⟨2, by omega⟩, fun h => by injection h with hv; omega, fun h => by injection h with hv; omega⟩
  | ⟨1, _⟩, ⟨1, _⟩ => exact ⟨⟨0, by omega⟩, fun h => by injection h with hv; omega, fun h => by injection h with hv; omega⟩
  | ⟨1, _⟩, ⟨2, _⟩ => exact ⟨⟨0, by omega⟩, fun h => by injection h with hv; omega, fun h => by injection h with hv; omega⟩
  | ⟨2, _⟩, ⟨0, _⟩ => exact ⟨⟨1, by omega⟩, fun h => by injection h with hv; omega, fun h => by injection h with hv; omega⟩
  | ⟨2, _⟩, ⟨1, _⟩ => exact ⟨⟨0, by omega⟩, fun h => by injection h with hv; omega, fun h => by injection h with hv; omega⟩
  | ⟨2, _⟩, ⟨2, _⟩ => exact ⟨⟨0, by omega⟩, fun h => by injection h with hv; omega, fun h => by injection h with hv; omega⟩

private theorem k4_walk_len_ge2_reaches_all {u v : Fin 4} :
    ∀ (p : WalkPath k4Net.edge u v) (x z : Fin 3),
      (match p with | .nil _ => x = z | .cons _ (.nil _) => x ≠ z | .cons _ (.cons _ _) => True) →
      PathReach k4Net p x z
  | .nil _, _, _, h => h
  | .cons _ (.nil _), _, z, h => ⟨z, h, rfl⟩
  | .cons _ (.cons _ (.nil _)), x, z, _ => by
      obtain ⟨y, hxy, hyz⟩ := fin3_avoid_two x z
      exact ⟨y, hxy, z, hyz, rfl⟩
  | .cons _ (.cons e₂ (.cons e₃ rest)), x, z, _ => by
      obtain ⟨y, hxy⟩ := fin3_other x
      exact ⟨y, hxy, k4_walk_len_ge2_reaches_all (.cons e₂ (.cons e₃ rest)) y z trivial⟩

theorem c10_k4_three_color_closed_walk_no_global :
    (∀ (u : Fin 4) (x : Fin 3), ClosedWalkSurvival k4Net u x) ∧
    ¬ Nonempty (GlobalSection k4Net) := by
  constructor
  · intro u x γ
    cases γ with
    | nil _ => rfl
    | cons e₁ rest =>
        cases rest with
        | nil _ => exact absurd rfl e₁
        | cons e₂ rest₂ =>
            exact k4_walk_len_ge2_reaches_all (.cons e₁ (.cons e₂ rest₂)) x x trivial
  · rintro ⟨σ⟩
    have h01 : σ.val ⟨0, by omega⟩ ≠ σ.val ⟨1, by omega⟩ :=
      σ.sat (show k4Net.edge ⟨0, by omega⟩ ⟨1, by omega⟩ from by intro h; injection h with hv; omega)
    have h02 : σ.val ⟨0, by omega⟩ ≠ σ.val ⟨2, by omega⟩ :=
      σ.sat (show k4Net.edge ⟨0, by omega⟩ ⟨2, by omega⟩ from by intro h; injection h with hv; omega)
    have h03 : σ.val ⟨0, by omega⟩ ≠ σ.val ⟨3, by omega⟩ :=
      σ.sat (show k4Net.edge ⟨0, by omega⟩ ⟨3, by omega⟩ from by intro h; injection h with hv; omega)
    have h12 : σ.val ⟨1, by omega⟩ ≠ σ.val ⟨2, by omega⟩ :=
      σ.sat (show k4Net.edge ⟨1, by omega⟩ ⟨2, by omega⟩ from by intro h; injection h with hv; omega)
    have h13 : σ.val ⟨1, by omega⟩ ≠ σ.val ⟨3, by omega⟩ :=
      σ.sat (show k4Net.edge ⟨1, by omega⟩ ⟨3, by omega⟩ from by intro h; injection h with hv; omega)
    have h23 : σ.val ⟨2, by omega⟩ ≠ σ.val ⟨3, by omega⟩ :=
      σ.sat (show k4Net.edge ⟨2, by omega⟩ ⟨3, by omega⟩ from by intro h; injection h with hv; omega)
    have v0 := (σ.val ⟨0, by omega⟩).isLt
    have v1 := (σ.val ⟨1, by omega⟩).isLt
    have v2 := (σ.val ⟨2, by omega⟩).isLt
    have v3 := (σ.val ⟨3, by omega⟩).isLt
    have n01 : (σ.val ⟨0, by omega⟩).val ≠ (σ.val ⟨1, by omega⟩).val := fun h => h01 (Fin.ext h)
    have n02 : (σ.val ⟨0, by omega⟩).val ≠ (σ.val ⟨2, by omega⟩).val := fun h => h02 (Fin.ext h)
    have n03 : (σ.val ⟨0, by omega⟩).val ≠ (σ.val ⟨3, by omega⟩).val := fun h => h03 (Fin.ext h)
    have n12 : (σ.val ⟨1, by omega⟩).val ≠ (σ.val ⟨2, by omega⟩).val := fun h => h12 (Fin.ext h)
    have n13 : (σ.val ⟨1, by omega⟩).val ≠ (σ.val ⟨3, by omega⟩).val := fun h => h13 (Fin.ext h)
    have n23 : (σ.val ⟨2, by omega⟩).val ≠ (σ.val ⟨3, by omega⟩).val := fun h => h23 (Fin.ext h)
    omega

/-- C11: Ambiguous (non-unique) transport on 2 vertices can still be globally realizable. -/
def complete2Net : SymNetwork where
  V := Bool
  X := fun _ => Bool
  edge := fun u v => u ≠ v
  edge_symm := fun h => h.symm
  R := fun _ _ _ => True
  R_symm := fun _ _ _ h => h

theorem c11_ambiguous_transport_globally_realizable :
    (complete2Net.R (u := false) (v := true) (fun h => Bool.noConfusion h) false false ∧
     complete2Net.R (u := false) (v := true) (fun h => Bool.noConfusion h) false true) ∧
    Nonempty (GlobalSection complete2Net) :=
  ⟨⟨trivial, trivial⟩, ⟨⟨fun _ => false, fun _ => trivial⟩⟩⟩

/-- C15: Incomplete observable region fails to distinguish `∅` from `{false}` even under
    unrestricted composition modules. -/
theorem c15_incomplete_observable_region :
    let K : Pred (Pred Bool) := fun C => C = SingletonP true
    UK K ≠ UnivP ∧
    (EmptyP : Pred Bool) ≠ SingletonP false ∧
    equivL (L K UnivP) EmptyP (SingletonP false) := by
  let K : Pred (Pred Bool) := fun C => C = SingletonP true
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hfalse : UK K false := by rw [h]; trivial
    obtain ⟨C, rfl, hC⟩ := hfalse
    cases hC
  · intro h
    have : (SingletonP false : Pred Bool) false := rfl
    rw [← h] at this
    exact this
  · rw [equivL_unrestricted]
    apply pred_ext
    intro x
    constructor
    · intro h; exact False.elim h.1
    · rintro ⟨hx, C, rfl, hC⟩
      subst hx
      cases hC

/-- C16: Non-unique minimal representatives of the same semantic equivalence class.
    For `K = {{0, 1}}` on `Fin 3`, `{0}` and `{1}` are distinct singletons with identical
    hitting profile (and neither is strictly smaller). -/
theorem c16_non_unique_minimal_generators :
    let K : Pred (Pred (Fin 3)) := fun C => C = fun x => x.val = 0 ∨ x.val = 1
    let A : Pred (Fin 3) := SingletonP ⟨0, by omega⟩
    let B : Pred (Fin 3) := SingletonP ⟨1, by omega⟩
    A ≠ B ∧ profile K A = profile K B := by
  let K : Pred (Pred (Fin 3)) := fun C => C = fun x => x.val = 0 ∨ x.val = 1
  let A : Pred (Fin 3) := SingletonP ⟨0, by omega⟩
  let B : Pred (Fin 3) := SingletonP ⟨1, by omega⟩
  constructor
  · intro h
    have : SingletonP (⟨0, by omega⟩ : Fin 3) ⟨0, by omega⟩ := rfl
    rw [h] at this
    injection this with hv
    omega
  · apply pred_ext
    intro E
    constructor
    · rintro ⟨rfl, _⟩
      exact ⟨rfl, ⟨⟨1, by omega⟩, rfl, Or.inr rfl⟩⟩
    · rintro ⟨rfl, _⟩
      exact ⟨rfl, ⟨⟨0, by omega⟩, rfl, Or.inl rfl⟩⟩

/-- C17: Equal receipts and evidence with distinct refinement classes block reconstructive Lift. -/
theorem c17_same_receipt_noniso_refinements :
    ∃ (ρ : Bool → Unit) (κ : Bool → Unit) (cls : Bool → Bool),
      ρ false = ρ true ∧
      κ false = κ true ∧
      cls false ≠ cls true ∧
      ¬ ∃ F : Unit → Unit → Bool, ∀ x : Bool, F (ρ x) (κ x) = cls x := by
  refine ⟨fun _ => (), fun _ => (), id, rfl, rfl, by decide, ?_⟩
  rintro ⟨F, hF⟩
  have h0 : F () () = false := hF false
  have h1 : F () () = true := hF true
  rw [h0] at h1
  cases h1

/-- Part 4 Witness: Three abstract history labels `(G_c, G_s, G_r)` demonstrating mutual
    underdetermination between elapsed proper time `T` and spin record `Q`
    (with `T(G_c) = T(G_s) = 2`, `T(G_r) = 3`, `Q(G_c) = false`, `Q(G_s) = Q(G_r) = true`). -/
inductive Hist3 | Gc | Gs | Gr deriving DecidableEq

def T_hist : Hist3 → Nat
  | .Gc => 2
  | .Gs => 2
  | .Gr => 3

def Q_hist : Hist3 → Bool
  | .Gc => false
  | .Gs => true
  | .Gr => true

theorem p4_three_history_clock_spin_underdetermination :
    (¬ ∀ x y : Hist3, T_hist x = T_hist y → Q_hist x = Q_hist y) ∧
    (¬ ∀ x y : Hist3, Q_hist x = Q_hist y → T_hist x = T_hist y) ∧
    -- Minimality: no 2-element domain `Bool` can exhibit both failures simultaneously.
    (¬ ∃ (T : Bool → Nat) (Q : Bool → Bool),
        (∃ x y, T x = T y ∧ Q x ≠ Q y) ∧
        (∃ x y, Q x = Q y ∧ T x ≠ T y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := h .Gc .Gs rfl
    cases this
  · intro h
    have := h .Gs .Gr rfl
    dsimp [T_hist] at this
    omega
  · rintro ⟨T, Q, ⟨x₁, y₁, hT₁, hQ₁⟩, ⟨x₂, y₂, hQ₂, hT₂⟩⟩
    cases x₁ <;> cases y₁ <;> cases x₂ <;> cases y₂ <;> simp_all

end One.IrLedgerCounterexamples
