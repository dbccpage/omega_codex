import Mathlib
import Gln.AnabelianGeometry.Foundations.GroupTheory.GradedLieRing.BracketJacobi

noncomputable section

open Classical
open scoped commutatorElement

namespace PadicSections
namespace G

section
variable (E : Type) [Group E]

def lcsDirectSum : Type := Π₀ k : ℕ, lcsQuotientAdd E k

instance lcsDirectSumAddCommGroup :
    AddCommGroup (lcsDirectSum E) := inferInstanceAs (AddCommGroup (Π₀ k : ℕ, lcsQuotientAdd E k))

def lcsLeftBracket (p : ℕ) (x : lcsQuotientAdd E p) :
    (Π₀ k : ℕ, lcsQuotientAdd E k) →+ (Π₀ k : ℕ, lcsQuotientAdd E k) :=
  DFinsupp.liftAddHom (fun q => (DFinsupp.singleAddHom (fun k => lcsQuotientAdd E k) (p + q + 1)).comp
    (lcsBracketHom E p q x))

theorem lcsLeftBracket_single (p : ℕ) (x : lcsQuotientAdd E p) (q : ℕ)
    (y : lcsQuotientAdd E q) : lcsLeftBracket E p x (DFinsupp.single q y) =
      DFinsupp.single (p + q + 1) (lcsBracketHom E p q x y) := by
  simp [lcsLeftBracket]

def lcsGradedBracket :
    (Π₀ k : ℕ, lcsQuotientAdd E k) →+ (Π₀ k : ℕ, lcsQuotientAdd E k) →+ (Π₀ k : ℕ, lcsQuotientAdd E k) :=
  DFinsupp.liftAddHom (fun p =>
    { toFun := lcsLeftBracket E p
      map_zero' := by
        refine DFinsupp.addHom_ext (fun q y => ?_)
        rw [lcsLeftBracket_single]; simp
      map_add' := fun x x' => by
        refine DFinsupp.addHom_ext (fun q y => ?_)
        rw [AddMonoidHom.add_apply, lcsLeftBracket_single, lcsLeftBracket_single,
          lcsLeftBracket_single, map_add, AddMonoidHom.add_apply, DFinsupp.single_add] })

theorem lcsGradedBracket_single (p q : ℕ) (x : lcsQuotientAdd E p)
    (y : lcsQuotientAdd E q) : lcsGradedBracket E (DFinsupp.single p x) (DFinsupp.single q y) =
      DFinsupp.single (p + q + 1) (lcsBracketHom E p q x y) := by
  simp only [lcsGradedBracket, DFinsupp.liftAddHom_apply_single, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk]
  exact lcsLeftBracket_single E p x q y

theorem lcsGradedBracket_cls (p q : ℕ) (g h : E)
    (hg : g ∈ lcsTerm E p) (hh : h ∈ lcsTerm E q) :
    lcsGradedBracket E (DFinsupp.single p (lcsClass E p g))
      (DFinsupp.single q (lcsClass E q h)) =
      DFinsupp.single (p + q + 1) (lcsClass E (p + q + 1) ⁅g, h⁆) := by
  rw [lcsGradedBracket_single, lcsBracketHom_class E p q g h hg hh]

theorem lcsGradedBracket_add_flip_eq_zero :
    lcsGradedBracket E + (lcsGradedBracket E).flip = 0 := by
  refine DFinsupp.addHom_ext (fun p x => DFinsupp.addHom_ext (fun q y => ?_))
  obtain ⟨g, hg, rfl⟩ := lcsClass_surj E p x
  obtain ⟨h, hh, rfl⟩ := lcsClass_surj E q y
  rw [AddMonoidHom.add_apply, AddMonoidHom.add_apply, AddMonoidHom.flip_apply,
    lcsGradedBracket_cls E p q g h hg hh, lcsGradedBracket_cls E q p h g hh hg,
    show q + p + 1 = p + q + 1 by omega, ← commutatorElement_inv g h,
    lcsClass_inv E _ (commutator_mem_lcsTerm_add_succ E hg hh), ← DFinsupp.single_add,
    add_neg_cancel, DFinsupp.single_zero]
  rfl

end
section
variable (E : Type) [Group E]

local notation "BB" => lcsGradedBracket

theorem lcsGradedBracket_self (x : Π₀ k : ℕ, lcsQuotientAdd E k) :
    BB E x x = 0 := by
  have anti : ∀ u v, BB E u v + BB E v u = 0 := fun u v => by
    have := DFunLike.congr_fun (DFunLike.congr_fun (lcsGradedBracket_add_flip_eq_zero E) u) v
    simpa using this
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha p a f _ _ ih =>
    obtain ⟨g, hg, rfl⟩ := lcsClass_surj E p a
    have hs : BB E (DFinsupp.single p (lcsClass E p g))
        (DFinsupp.single p (lcsClass E p g)) = 0 := by
      rw [lcsGradedBracket_cls E p p g g hg hg, commutatorElement_self,
        lcsClass_one, DFinsupp.single_zero]
    simp only [map_add, AddMonoidHom.add_apply, hs, ih, zero_add, add_zero]
    exact anti _ _

theorem lcsGradedBracket_jacobi_single_single_single 
    (p q r : ℕ) (g h i : E) (hg : g ∈ lcsTerm E p) (hh : h ∈ lcsTerm E q) (hi : i ∈ lcsTerm E r) :
    BB E (DFinsupp.single p (lcsClass E p g))
      (BB E (DFinsupp.single q (lcsClass E q h))
        (DFinsupp.single r (lcsClass E r i))) =
    BB E (BB E (DFinsupp.single p (lcsClass E p g))
        (DFinsupp.single q (lcsClass E q h)))
        (DFinsupp.single r (lcsClass E r i)) +
    BB E (DFinsupp.single q (lcsClass E q h))
      (BB E (DFinsupp.single p (lcsClass E p g))
        (DFinsupp.single r (lcsClass E r i))) := by
  rw [lcsGradedBracket_cls E q r h i hh hi,
    lcsGradedBracket_cls E p (q + r + 1) g _ hg (commutator_mem_lcsTerm_add_succ E hh hi),
    lcsGradedBracket_cls E p q g h hg hh,
    lcsGradedBracket_cls E (p + q + 1) r _ i (commutator_mem_lcsTerm_add_succ E hg hh) hi,
    lcsGradedBracket_cls E p r g i hg hi,
    lcsGradedBracket_cls E q (p + r + 1) h _ hh (commutator_mem_lcsTerm_add_succ E hg hi),
    show p + (q + r + 1) + 1 = p + q + r + 2 by omega,
    show p + q + 1 + r + 1 = p + q + r + 2 by omega,
    show q + (p + r + 1) + 1 = p + q + r + 2 by omega,
    lcsClass_commutator_jacobi E p q r g h i hg hh hi, DFinsupp.single_add]

theorem lcsGradedBracket_jacobi_single_single 
    (p q : ℕ) (g h : E) (hg : g ∈ lcsTerm E p) (hh : h ∈ lcsTerm E q) (z : Π₀ k : ℕ, lcsQuotientAdd E k) :
    BB E (DFinsupp.single p (lcsClass E p g))
      (BB E (DFinsupp.single q (lcsClass E q h)) z) =
    BB E (BB E (DFinsupp.single p (lcsClass E p g))
        (DFinsupp.single q (lcsClass E q h))) z +
    BB E (DFinsupp.single q (lcsClass E q h))
      (BB E (DFinsupp.single p (lcsClass E p g)) z) := by
  induction z using DFinsupp.induction with
  | h0 => simp
  | ha r c f _ _ ih =>
    obtain ⟨i, hi, rfl⟩ := lcsClass_surj E r c
    simp only [map_add]
    rw [ih, lcsGradedBracket_jacobi_single_single_single E p q r g h i hg hh hi]
    abel

theorem lcsGradedBracket_jacobi_single 
    (p : ℕ) (g : E) (hg : g ∈ lcsTerm E p) (y z : Π₀ k : ℕ, lcsQuotientAdd E k) :
    BB E (DFinsupp.single p (lcsClass E p g)) (BB E y z) =
    BB E (BB E (DFinsupp.single p (lcsClass E p g)) y) z +
    BB E y (BB E (DFinsupp.single p (lcsClass E p g)) z) := by
  induction y using DFinsupp.induction with
  | h0 => simp
  | ha q b f _ _ ih =>
    obtain ⟨h, hh, rfl⟩ := lcsClass_surj E q b
    simp only [map_add, AddMonoidHom.add_apply]
    rw [ih, lcsGradedBracket_jacobi_single_single E p q g h hg hh z]
    abel

theorem lcsGradedBracket_jacobi 
    (x y z : Π₀ k : ℕ, lcsQuotientAdd E k) :
    BB E x (BB E y z) = BB E (BB E x y) z + BB E y (BB E x z) := by
  induction x using DFinsupp.induction with
  | h0 => simp
  | ha p a f _ _ ih =>
    obtain ⟨g, hg, rfl⟩ := lcsClass_surj E p a
    simp only [map_add, AddMonoidHom.add_apply]
    rw [ih, lcsGradedBracket_jacobi_single E p g hg y z]
    abel

end
section
variable (E : Type) [Group E]

def lcsGradedLieRing : Type :=
  Π₀ k : ℕ, lcsQuotientAdd E k

instance lcsGradedLieRingAddCommGroup :
    AddCommGroup (lcsGradedLieRing E) := inferInstanceAs (AddCommGroup (Π₀ k : ℕ, lcsQuotientAdd E k))

instance lcsGradedLieRing_lie :
    LieRing (lcsGradedLieRing E) :=
  { lcsGradedLieRingAddCommGroup E with
    bracket := fun u v => lcsGradedBracket E u v
    add_lie := fun x y z => by
      have h := congrArg (fun f => f z) ((lcsGradedBracket E).map_add x y)
      exact h
    lie_add := fun x y z => by
      exact (lcsGradedBracket E x).map_add y z
    lie_self := fun x => lcsGradedBracket_self E x
    leibniz_lie := fun x y z => lcsGradedBracket_jacobi E x y z }

end

end G
end PadicSections
