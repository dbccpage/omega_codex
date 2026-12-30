import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.GaloisAction
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.RegularDifferentials.DivisorReduction
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Curves.DivisorClassField.PrincipalInvariance
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.UniqueEffectiveDivisor

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem val_const {F : Type} [Field F] [Algebra Ω F] (V : B.HPlace Ω F) {a : Ω} (ha : a ≠ 0) :
    V.1.valuation (algebraMap Ω F a) = 1 := by
  have h1 := (V.1.valuation_le_one_iff _).2 (V.2.1 a)
  have h2 := (V.1.valuation_le_one_iff _).2 (V.2.1 a⁻¹)
  rw [map_inv₀, map_inv₀] at h2
  have h0 : V.1.valuation (algebraMap Ω F a) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 ha
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)

theorem div_const_zero {F : Type} [Field F] [Algebra Ω F] [IsAlgClosed Ω] (hF : B.IsFunField Ω F)
    {a : Ω} (ha : a ≠ 0) {X : B.HDiv Ω F} (h : B.IsDivOf Ω F (algebraMap Ω F a) X) : X = 0 := by
  ext V
  obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω F hF).2.1 V
  have e := h V t ht
  rw [val_const V ha] at e
  have := (zpow_eq_one_iff_right₀ zero_le (ne_of_lt ht.1)).1 e.symm
  simpa using this

theorem galoisAction_divisor_eq_of_support_fixed (C : Cv K Ω) {σ : Ω ≃ₐ[K] Ω} {c : C.Dv} (hc : ∀ V ∈ c.support, C.gp σ V = V) :
    C.gs σ c = c := by
  ext W
  obtain ⟨V, rfl⟩ : ∃ V, B.HPlace.push (C.lift σ) V = W := ⟨_, B.HPlace.push_inv _ W⟩
  have e : C.gs σ c (B.HPlace.push (C.lift σ) V) = c V := B.HDiv.push_apply _ c V
  rw [e]
  by_cases hV : V ∈ c.support
  · have := hc V hV
    unfold Cv.gp at this
    rw [this]
  · have h0 : c V = 0 := Finsupp.notMem_support_iff.1 hV
    rw [h0]
    by_contra hW
    have hW' : B.HPlace.push (C.lift σ) V ∈ c.support := Finsupp.mem_support_iff.2 (Ne.symm hW)
    have := hc _ hW'
    unfold Cv.gp at this
    have := B.HPlace.push_injective _ this
    rw [this] at hW'
    exact hV hW'

theorem unique_eff (C : Cv K Ω) [IsAlgClosed Ω] (hF : B.IsFunField Ω C.F) {D E E' : C.Dv}
    (hl : C.ℓ D = 1) (hE : 0 ≤ E) (hE' : 0 ≤ E') (h1 : E - D ∈ B.Prin Ω C.F)
    (h2 : E' - D ∈ B.Prin Ω C.F) : E = E' := by
  have hEE : E' - E ∈ B.Prin Ω C.F := by
    have := sub_mem h2 h1
    rwa [show E' - D - (E - D) = E' - E by abel] at this
  obtain ⟨h, hh0, hdiv⟩ := hEE
  have hlE : C.ℓ E = 1 := by
    have := PadicSections.G.ThetaVarieties.FieldOfClassZero.ell_add C h1 D
    rwa [add_sub_cancel, hl] at this
  have hmem : h ∈ B.LSp E := by
    rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃]
    intro V t ht
    rw [hdiv V t ht]
    have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
    apply (zpow_right_strictAnti₀ h0 ht.1).antitone
    simp only [Finsupp.sub_apply]
    have := hE' V
    simp only [Finsupp.coe_zero, Pi.zero_apply] at this
    linarith
  have hFD : FiniteDimensional Ω (B.LSp E) :=
    Module.finite_of_finrank_pos (by unfold Cv.ℓ at hlE; rw [hlE]; norm_num)
  obtain ⟨a, ha⟩ := PadicSections.G.Mv.ValueDivisorTransport.exists_eq_algebraMap_of_mem_lSp hE hlE hFD hmem
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
    exact hh0 ha
  rw [ha] at hdiv
  have := div_const_zero hF ha0 hdiv
  exact (sub_eq_zero.1 this).symm

end PadicSections.G.UniqueEffectiveDivisor
