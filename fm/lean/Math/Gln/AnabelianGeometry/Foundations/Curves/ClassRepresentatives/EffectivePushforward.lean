import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.NegativeDegree

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

open RiemannRochSpaceMembership₂ DivisorDegreeRank

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem mem_of_eff {D Dh : B.HDiv Ω F} {h : F}
    (hD : B.IsDivOf Ω F h Dh) (hle : 0 ≤ Dh + D) : h ∈ B.LSp D := by
  refine mem_riemannRochSpace_iff_inL₅.2 fun V t ht => ?_
  rw [hD V t ht, valuation_zpow_le_zpow_iff_of_isUnif₃ ht]
  have := hle V
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply] at this
  omega

theorem divisor_eq_zero_of_isDivOf_algebraMap [IsAlgClosed Ω] (hF : B.IsFunField Ω F) {c : Ω} (hc : c ≠ 0) {D : B.HDiv Ω F}
    (hD : B.IsDivOf Ω F (algebraMap Ω F c) D) : D = 0 := by
  ext V
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω F hF).2.1 V
  have h := hD V t ht
  have h1 : V.1.valuation (algebraMap Ω F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap Ω F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have hne : V.1.valuation (algebraMap Ω F c) ≠ 0 := by simp [hc]
  have h3 : V.1.valuation (algebraMap Ω F c) = 1 :=
    le_antisymm h1 (by rwa [inv_le_one₀ (zero_lt_iff.2 hne)] at h2)
  rw [h3] at h
  have a := valuation_zpow_le_zpow_iff_of_isUnif₃ ht (m := D V) (n := 0)
  have b := valuation_zpow_le_zpow_iff_of_isUnif₃ ht (m := 0) (n := D V)
  rw [← h, zpow_zero] at a b
  have a' := a.1 le_rfl
  have b' := b.1 le_rfl
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  omega

theorem isDivOf_mul_add₁₅ {f g : F} {D D' : B.HDiv Ω F} (hD : B.IsDivOf Ω F f D)
    (hD' : B.IsDivOf Ω F g D') : B.IsDivOf Ω F (f * g) (D + D') := by
  intro V t ht
  rw [map_mul, hD V t ht, hD' V t ht, Finsupp.add_apply, zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem divisor_push_nonneg (s : B.ConstantPreservingAut₃ Ω F) {D : B.HDiv Ω F} (hD : 0 ≤ D) :
    0 ≤ B.HDiv.push s D := by
  intro W
  rw [← B.HPlace.push_inv s W, B.HDiv.push_apply]
  exact hD _

end PadicSections.G.ThetaVarieties
