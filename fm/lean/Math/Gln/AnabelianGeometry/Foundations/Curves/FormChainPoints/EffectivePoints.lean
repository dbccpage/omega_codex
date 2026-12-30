import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.TorsionFamily
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.UniqueEffectiveDivisor
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.Curves.ThetaQuasiPeriodicity.PrincipalDegree
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Defs

noncomputable section

open Classical

namespace PadicSections.G.EffectivePointExistence

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.TorsionEffectivePoints PadicSections.G.UniqueEffectiveDivisor

theorem effPt_of (hJ5 : J5) (hJ12 : JacobianTwelfthClause) (hPc : GaloisActionFirstClause) (hAc : PlaceDivisorThirdStatement) : EffPt := by
  intro p k Ω _ _ _ hp hU C hC c D hc hD0 hl hnD
  obtain ⟨n, hn, hnD⟩ := hnD
  have : IsAlgClosed Ω := hU.2.2.1
  have hF : B.IsFunField Ω C.F := hC.1
  set k₀ := k0 k k Ω with hk₀
  have hcl : IsAlgClosedFiniteTrdeg k₀ := (PadicSections.G.ThetaVarieties.c0_of p k k Ω hp hU).1
  have hnat : n • (D - c) ∈ B.Prin Ω C.F := by rwa [← natCast_zsmul]
  have hJ := hJ5 p k k Ω hp hU C hC k₀ (D - c) (D - c) hD0 hD0
  have hfl0 : C.fl (n • (D - c)) ≤ k₀ := by
    have e := (hJ.2.1 (n • (D - c)) hnat).2
    rw [e]; exact bot_le
  have hflD : C.fl (D - c) ≤ k₀ := hJ12 p k k Ω hp hU C hC k₀ n (D - c) hcl hn hD0 hfl0
  have hAc' := hAc p k k Ω hp hU C hC
  have hσD : ∀ σ : Ω ≃ₐ[k] Ω, (∀ a ∈ k₀, σ a = a) → C.gs σ D - D ∈ B.Prin Ω C.F := by
    intro σ hσ
    have h1 := (hJ.2.2.2.1 σ).2 (fun a ha => hσ a (hflD ha))
    have hcf : C.gs σ c = c := galoisAction_divisor_eq_of_support_fixed C fun V hV => (hAc'.2.2 σ).2.2 k₀ V (hc V hV) hσ
    have e : C.gs σ (D - c) = C.gs σ D - C.gs σ c := by
      show B.HDiv.push (C.lift σ) (D - c) = B.HDiv.push (C.lift σ) D - B.HDiv.push (C.lift σ) c
      rw [map_sub]
    rw [e, hcf, show C.gs σ D - c - (D - c) = C.gs σ D - D by abel] at h1
    exact h1
  have hne : B.LSp D ≠ ⊥ := by
    intro h
    have : C.ℓ D = 0 := by unfold Cv.ℓ; rw [h]; exact finrank_bot Ω C.F
    omega
  obtain ⟨f, hfD, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨Df, hDf⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.2.1 f hf0
  have hDfP : Df ∈ B.Prin Ω C.F := ⟨f, hf0, hDf⟩
  set E := D + Df with hEdef
  have hE0 : 0 ≤ E := by
    intro V
    obtain ⟨t, ht⟩ := (PadicSections.V.CBaseT_base Ω C.F hF).2.1 V
    have h1 := (PadicSections.G.mem_riemannRochSpace_iff_inL₃.1 hfD) V t ht
    rw [hDf V t ht] at h1
    have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
    have := ((zpow_right_strictAnti₀ h0 ht.1).le_iff_ge).1 h1
    simp only [hEdef, Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply]
    linarith
  have hED : E - D ∈ B.Prin Ω C.F := by rwa [hEdef, add_sub_cancel_left]
  have hfix : ∀ σ : Ω ≃ₐ[k] Ω, (∀ a ∈ k₀, σ a = a) → C.gs σ E = E := by
    intro σ hσ
    have hnn : 0 ≤ C.gs σ E := by
      intro W
      obtain ⟨V, rfl⟩ : ∃ V, B.HPlace.push (C.lift σ) V = W := ⟨_, B.HPlace.push_inv _ W⟩
      have e : C.gs σ E (B.HPlace.push (C.lift σ) V) = E V := B.HDiv.push_apply _ E V
      rw [e]; exact hE0 V
    have hpr : C.gs σ E - D ∈ B.Prin Ω C.F := by
      have h1 : C.gs σ (E - D) ∈ B.Prin Ω C.F := B.push_mem_Prin _ hED
      have e : C.gs σ (E - D) = C.gs σ E - C.gs σ D := by
        show B.HDiv.push (C.lift σ) (E - D) = B.HDiv.push (C.lift σ) E - B.HDiv.push (C.lift σ) D
        rw [map_sub]
      have := add_mem (e ▸ h1) (hσD σ hσ)
      rwa [show C.gs σ E - C.gs σ D + (C.gs σ D - D) = C.gs σ E - D by abel] at this
    exact (unique_eff C hF hl hE0 hnn hED hpr).symm
  refine ⟨E, hE0, hED, fun V hV => ?_, ?_, ?_⟩
  · have hP := hPc p k k Ω hp hU C hC k₀ V hcl
    apply hP.1.1
    apply hP.2
    apply E.support.finite_toSet.subset
    rintro W ⟨σ, hσ, rfl⟩
    have e : C.gs σ E (C.gp σ V) = E V := B.HDiv.push_apply _ E V
    rw [hfix σ hσ] at e
    show C.gp σ V ∈ E.support
    rw [Finsupp.mem_support_iff, e]
    exact Finsupp.mem_support_iff.1 hV
  · rw [hEdef, PadicSections.G.ThetaVarieties.FieldOfClassZero.ell_add C hDfP D, hl]
  · have h0 := PadicSections.G.ThetaVarieties.LeadingCoefficientPrincipal.deg_eq_zero_of_isDivOf₇ hU.2.2.1 hC hf0 hDf
    have e : B.HDiv.deg (D + Df) = B.HDiv.deg D + B.HDiv.deg Df := (B.degHom Ω C.F).map_add D Df
    rw [hEdef, e, h0, add_zero]

end PadicSections.G.EffectivePointExistence
