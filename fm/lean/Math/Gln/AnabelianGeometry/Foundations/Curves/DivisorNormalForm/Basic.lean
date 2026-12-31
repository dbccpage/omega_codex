import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.LargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.NonspecialDivisor
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Basic
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem riemannRochSpace_ne_bot_iff {X : HDiv k F} : LSp X ≠ ⊥ ↔ ∃ a : F, a ≠ 0 ∧ InL X a := by
  rw [Submodule.ne_bot_iff]
  simp only [K.mem_riemannRochSpace_iff_inL₇]
  constructor
  · rintro ⟨a, ha, h0⟩; exact ⟨a, h0, ha⟩
  · rintro ⟨a, h0, ha⟩; exact ⟨a, ha, h0⟩

theorem isDivOf_inv₅ {f : F} {D : HDiv k F} (hf : IsDivOf k F f D) :
    IsDivOf k F f⁻¹ (-D) := by
  intro V t ht
  rw [map_inv₀, hf V t ht, Finsupp.neg_apply, zpow_neg]

theorem LW_add_iff_of_mem_prin (BB v P : HDiv k F) (hP : P ∈ Prin k F) :
    HasNonzeroRiemannRochSpace BB (v + P) ↔ HasNonzeroRiemannRochSpace BB v := by
  obtain ⟨f, hf0, hf⟩ := hP
  unfold HasNonzeroRiemannRochSpace
  rw [riemannRochSpace_ne_bot_iff, riemannRochSpace_ne_bot_iff]
  constructor
  · rintro ⟨a, ha0, ha⟩
    refine ⟨f * a, mul_ne_zero hf0 ha0, ?_⟩
    have h1 := (K.inL_sub_mul_iff_of_isDivOf f P (BB + (v + P)) a hf).2 ha
    have e : BB + (v + P) - P = BB + v := by abel
    rwa [e] at h1
  · rintro ⟨a, ha0, ha⟩
    refine ⟨f⁻¹ * a, mul_ne_zero (inv_ne_zero hf0) ha0, ?_⟩
    have h1 := (K.inL_sub_mul_iff_of_isDivOf f⁻¹ (-P) (BB + v) a (isDivOf_inv₅ hf)).2 ha
    have e : BB + v - -P = BB + (v + P) := by abel
    rwa [e] at h1

theorem valuation_le_uniformizer_zpow_iff {f : F} {A : HDiv k F} (hf : IsDivOf k F f A) (n : ℤ) (V : HPlace k F)
    (t : F) (ht : IsUnif V t) :
    V.1.valuation f ≤ V.1.valuation t ^ n ↔ n ≤ A V := by
  rw [hf V t ht]
  exact zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1

end

end G
end PadicSections
