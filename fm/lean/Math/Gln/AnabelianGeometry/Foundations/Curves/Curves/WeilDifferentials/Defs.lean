import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

universe u

namespace PadicSections
namespace K

open B

variable (k F : Type u) [Field k] [Field F] [Algebra k F]

def FunctionFieldBasicFacts : Prop :=
  (∀ V : HPlace k F, ∃ t : F, IsUnif V t) ∧ (∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D) ∧
    Module.finrank k (LSp (0 : HDiv k F)) = 1 ∧ Infinite (HPlace k F) ∧
    ∀ V : HPlace k F, V.deg = 1

variable {k F}

def RrA (D : HDiv k F) : Submodule k (HPlace k F → F) where
  carrier := {a | ∀ (V : HPlace k F) (t : F), IsUnif V t →
    V.1.valuation (a V) ≤ V.1.valuation t ^ (-(D V))}
  zero_mem' := fun V t _ => by simp
  add_mem' := fun {a b} ha hb V t ht => by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at *
    exact (V.1.valuation.map_add _ _).trans (max_le (ha V t ht) (hb V t ht))
  smul_mem' := fun c a ha V t ht => by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, Algebra.smul_def, map_mul] at *
    have hc : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
    exact (mul_le_of_le_one_left' hc).trans (ha V t ht)

variable (k) in
def PrincipalRepartition (f : F) : HPlace k F → F := fun _ => f

variable (k F) in
def RepartitionSpace : Submodule F (HPlace k F → F) :=
  Submodule.span F (⋃ D : HDiv k F, (RrA D : Set (HPlace k F → F)))

def WeilDifferentialsOfDivisor (D : HDiv k F) : Submodule k (Module.Dual k (RepartitionSpace k F)) where
  carrier := {ω | ∀ a : RepartitionSpace k F,
    ((a : HPlace k F → F) ∈ RrA D ∨ ∃ f : F, (a : HPlace k F → F) = PrincipalRepartition k f) → ω a = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy a ha => by simp [hx a ha, hy a ha]
  smul_mem' := fun c x hx a ha => by simp [hx a ha]

def RepartitionDualSmul (f : F) (ω : Module.Dual k (RepartitionSpace k F)) : Module.Dual k (RepartitionSpace k F) :=
  ω.comp ((LinearMap.lsmul F (RepartitionSpace k F) f).restrictScalars k)

open Classical in
def RrE (D : HDiv k F) (V : HPlace k F) (t : F) : HPlace k F → F :=
  Function.update 0 V (t ^ (-(D V) - 1))

theorem repartitionDualSmul_apply (f : F) (ω : Module.Dual k (RepartitionSpace k F)) (a : RepartitionSpace k F) :
    RepartitionDualSmul f ω a = ω (f • a) := rfl

end K
end PadicSections
