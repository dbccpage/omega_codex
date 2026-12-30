import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.UniformizerPowers
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties.DivisorDegreeRank

open PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂

variable {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F]

theorem divisor_deg_eq_sum_coeff (hF : B.IsFunField Ω F) (D : B.HDiv Ω F) : D.deg = D.sum fun _ n => n := by
  have h1 : ∀ V : B.HPlace Ω F, V.deg = 1 := (PadicSections.V.CBaseT_base Ω F hF).2.2.2.2.2.1
  unfold B.HDiv.deg
  simp [h1]

omit [IsAlgClosed Ω] in
theorem divisor_deg_add₁₁ (D E : B.HDiv Ω F) : (D + E).deg = D.deg + E.deg :=
  map_add (B.degHom Ω F) D E

omit [IsAlgClosed Ω] in
theorem divisor_deg_sub₁₀ (D E : B.HDiv Ω F) : (D - E).deg = D.deg - E.deg :=
  map_sub (B.degHom Ω F) D E

theorem divisor_deg_single_eq_coeff (hF : B.IsFunField Ω F) (V : B.HPlace Ω F) (n : ℤ) :
    B.HDiv.deg (Finsupp.single V n) = n := by
  rw [divisor_deg_eq_sum_coeff hF, Finsupp.sum_single_index rfl]

theorem divisor_deg_nonneg_of_nonneg₅ (hF : B.IsFunField Ω F) {D : B.HDiv Ω F} (hD : 0 ≤ D) : 0 ≤ D.deg := by
  rw [divisor_deg_eq_sum_coeff hF]
  exact Finsupp.sum_nonneg fun V _ => hD V

theorem add_nonneg_of_mem_riemannRochSpace_of_isDivOf (hF : B.IsFunField Ω F) {D Df : B.HDiv Ω F} {f : F} (hf : f ∈ B.LSp D)
    (hD : B.IsDivOf Ω F f Df) : 0 ≤ Df + D := by
  intro V
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω F hF).2.1 V
  have h := (mem_riemannRochSpace_iff_inL₅.1 hf) V t ht
  rw [hD V t ht, valuation_zpow_le_zpow_iff_of_isUnif₃ ht] at h
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply]
  omega

theorem riemannRochSpace_eq_bot_of_deg_neg₂ (hF : B.IsFunField Ω F) {D : B.HDiv Ω F} (hD : D.deg < 0) : B.LSp D = ⊥ := by
  by_contra hne
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨Df, hDf⟩ := (PadicSections.V.CBaseT_base Ω F hF).2.2.1 f hf0
  have h1 := divisor_deg_nonneg_of_nonneg₅ hF (add_nonneg_of_mem_riemannRochSpace_of_isDivOf hF hf hDf)
  have h2 : Df.deg = 0 := PadicSections.K.deg_principal_eq_zero Ω F hF Df ⟨f, hf0, hDf⟩
  rw [divisor_deg_add₁₁] at h1
  omega

theorem finrank_riemannRochSpace_eq_zero_of_deg_neg₂ (hF : B.IsFunField Ω F) {D : B.HDiv Ω F} (hD : D.deg < 0) :
    Module.finrank Ω (B.LSp D) = 0 := by
  rw [riemannRochSpace_eq_bot_of_deg_neg₂ hF hD]; exact finrank_bot Ω F

end PadicSections.G.ThetaVarieties.DivisorDegreeRank
