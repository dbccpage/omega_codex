import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace DivisorClassMap₂

universe u

variable {K F K' F' : Type u} [Field K] [Field F] [Algebra K F] [Field K'] [Field F'] [Algebra K' F']

theorem divisorClass_add (D E : B.HDiv K F) : DivisorClass₂ (D + E) = DivisorClass₂ D + DivisorClass₂ E := rfl

theorem divisorClass_single (V : B.HPlace K F) (m : ℤ) :
    DivisorClass₂ (Finsupp.single V m) = m • DivisorClass₂ (Finsupp.single V 1) := by
  rw [← Finsupp.smul_single_one]
  exact QuotientAddGroup.mk_zsmul _ _ _

theorem map_divisorClass_eq_mapDomain (τ : B.HPlace K F → B.HPlace K' F') (bc : B.Pic K F →+ B.Pic K' F')
    (h : ∀ V, bc (DivisorClass₂ (Finsupp.single V 1)) = DivisorClass₂ (Finsupp.single (τ V) 1)) (D : B.HDiv K F) :
    bc (DivisorClass₂ D) = DivisorClass₂ (D.mapDomain τ) := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [Finsupp.mapDomain_zero]; exact map_zero bc
  | add D E hD hE => rw [Finsupp.mapDomain_add, divisorClass_add, divisorClass_add, map_add, hD, hE]
  | single V m => rw [Finsupp.mapDomain_single, divisorClass_single V m, divisorClass_single (τ V) m, map_zsmul, h]

theorem pic_hom_eq_self_of_single (r : B.Pic K F →+ B.Pic K F)
    (h : ∀ V, r (DivisorClass₂ (Finsupp.single V 1)) = DivisorClass₂ (Finsupp.single V 1)) (x : B.Pic K F) :
    r x = x := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  have := map_divisorClass_eq_mapDomain id r h D
  rw [Finsupp.mapDomain_id] at this
  exact this

end DivisorClassMap₂
end K
end PadicSections

end
