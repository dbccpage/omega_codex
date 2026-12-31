import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Curves.SupportRationality.UniformizerPowers
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections.G.SpanGeneration

set_option linter.unusedSectionVars false

variable {Ω F : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra Ω F] (hF : B.IsFunField Ω F)

include hF in
theorem place_deg_eq_one₃ (P : B.HPlace Ω F) : P.deg = 1 := (PadicSections.V.CBaseT_base Ω F hF).2.2.2.2.2.1 P

include hF in
theorem deg_zsmul_single_one (P : B.HPlace Ω F) (N : ℤ) : B.HDiv.deg (N • Finsupp.single P (1 : ℤ)) = N := by
  rw [Finsupp.smul_single, smul_eq_mul, mul_one, PadicSections.G.RiemannRochInterpolation.deg_single, place_deg_eq_one₃ hF P]
  simp

include hF in
theorem ord {V : B.HPlace Ω F} {t : F} (ht : B.IsUnif V t) {f : F} (hf : f ≠ 0) :
    ∃ n : ℤ, V.1.valuation f = V.1.valuation t ^ n := by
  obtain ⟨D, hD⟩ := (PadicSections.V.CBaseT_base Ω F hF).2.2.1 f hf
  exact ⟨D V, hD V t ht⟩

include hF in
theorem exact_ord {V : B.HPlace Ω F} {t : F} (ht : B.IsUnif V t) {f : F} (hf : f ≠ 0) {m : ℤ}
    (h1 : V.1.valuation f ≤ V.1.valuation t ^ m) (h2 : ¬ V.1.valuation f ≤ V.1.valuation t ^ (m + 1)) :
    V.1.valuation f = V.1.valuation t ^ m := by
  obtain ⟨n, hn⟩ := ord hF ht hf
  rw [hn] at h1 h2 ⊢
  rw [PadicSections.G.ThetaVarieties.RiemannRochSpaceMembership₂.valuation_zpow_le_zpow_iff_of_isUnif₃ ht] at h1 h2
  have : n = m := by omega
  rw [this]

theorem valuation_const_eq_one (V : B.HPlace Ω F) {a : Ω} (ha : a ≠ 0) : V.1.valuation (algebraMap Ω F a) = 1 := by
  have h1 : V.1.valuation (algebraMap Ω F a) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a)
  have h2 : V.1.valuation (algebraMap Ω F a⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h3 : V.1.valuation (algebraMap Ω F a) * V.1.valuation (algebraMap Ω F a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = _ := h3.symm
    _ ≤ V.1.valuation (algebraMap Ω F a) * 1 := by gcongr
    _ = _ := mul_one _

include hF in
theorem drop {g : ℕ} (hg : B.IsGenus Ω F g) (D : B.HDiv Ω F) (P : B.HPlace Ω F)
    (hD : 2 * (g : ℤ) - 1 < B.HDiv.deg D) :
    ∃ h ∈ B.LSp D, h ∉ B.LSp (D - Finsupp.single P 1) := by
  have e1 := PadicSections.G.RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hg (X := D) (by linarith)
  have e2 := PadicSections.G.RiemannRochInterpolation.riemannRoch_of_two_mul_genus_sub_two_lt_deg hF hg (X := D - Finsupp.single P 1)
    (by rw [PadicSections.G.RiemannRochInterpolation.deg_sub, PadicSections.G.RiemannRochInterpolation.deg_single, place_deg_eq_one₃ hF P]; push_cast; linarith)
  rw [PadicSections.G.RiemannRochInterpolation.deg_sub, PadicSections.G.RiemannRochInterpolation.deg_single, place_deg_eq_one₃ hF P] at e2
  by_contra hc
  push Not at hc
  have hle : B.LSp D ≤ B.LSp (D - Finsupp.single P 1) := fun h hh => hc h hh
  have := (hg.1 (D - Finsupp.single P 1)).1
  have := (Submodule.inclusion hle).finrank_le_finrank_of_injective (Submodule.inclusion_injective hle)
  push_cast at e2
  omega

theorem notin {P : B.HPlace Ω F} {t : F} (ht : B.IsUnif P t) {D : B.HDiv Ω F} {h : F}
    (h1 : h ∈ B.LSp D) (h2 : h ∉ B.LSp (D - Finsupp.single P 1)) :
    ¬ P.1.valuation h ≤ P.1.valuation t ^ (-(D P) + 1) := by
  intro hc
  apply h2
  rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃] at h1 ⊢
  intro U s hs
  by_cases hU : U = P
  · subst hU
    rw [PadicSections.G.valuation_eq_of_isUnif₉ hs ht]
    have e : -((D - Finsupp.single U (1 : ℤ) : B.HDiv Ω F) U) = -(D U) + 1 := by
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]; ring
    rw [e]; exact hc
  · have e : (D - Finsupp.single P (1 : ℤ) : B.HDiv Ω F) U = D U := by
      rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_of_ne hU, sub_zero]
    rw [e]; exact h1 U s hs

theorem span_gen (U : Submodule Ω F) (S : Set F) (hU : U = Submodule.span Ω ((U : Set F) ∩ S))
    (W : Submodule Ω F) {h : F} (h1 : h ∈ U) (h2 : h ∉ W) : ∃ f ∈ S, f ∈ U ∧ f ∉ W := by
  by_contra hc
  push Not at hc
  exact h2 ((hU.le.trans (Submodule.span_le.mpr fun f hf => hc f hf.2 hf.1)) h1)

end PadicSections.G.SpanGeneration
