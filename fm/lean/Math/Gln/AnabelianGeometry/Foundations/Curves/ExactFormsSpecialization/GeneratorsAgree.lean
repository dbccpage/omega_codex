import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TruncatedTaylorMap.TruncatedPolynomialUnit

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem specializations_agree_on_genericValueRing {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω)
    (L : IntermediateField K Ω) (p : ℕ) (Q P : Fin C.g → C.CurvePlace₂) (sp sp' : Sp Ω)
    (h : SpecializesValues C L p Q P sp) (h' : SpecializesValues C L p Q P sp') :
    ∀ a ∈ GenericValueRing C L p Q P, ∃ b, sp.SpecializesTo₂ a b ∧ sp'.SpecializesTo₂ a b := by
  apply specializations_agree_on_closure
  rintro _ ⟨i, f, hf, hfp, rfl⟩
  exact ⟨_, h.2 i f hf hfp, h'.2 i f hf hfp⟩

theorem truncatedTaylorExpansion_of_tensorTaylorMap (hPE : ExistsValueSpecialization) (hC1 : TensorTaylorMap) : TruncatedTaylorExpansion := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Q hQ τ hτ P hP M
  obtain ⟨sp₀, hsp₀⟩ := hPE p K k Ω hp hU C hC Q hQ τ hτ P hP
  obtain ⟨ψ, hψx, hcon⟩ := hC1 p K k Ω hp hU C hC Q hQ τ hτ P hP sp₀ hsp₀ M
  refine ⟨ψ, hψx, fun s hs ⟨sp, hsp, c, hc0, hsc⟩ => ?_⟩
  obtain ⟨q, hq, hqc⟩ := hcon ⟨s, hs⟩
  obtain ⟨b, hb, hb'⟩ := specializations_agree_on_genericValueRing C _ p Q P sp₀ sp hsp₀ hsp s hs
  have h1 : MvPolynomial.constantCoeff q = b := specialization_value_unique₂ sp₀ hqc hb
  have h2 : c = b := specialization_value_unique₂ sp hsc hb'
  rw [hq]
  exact isUnit_truncated_of_constCoeff_ne_zero q (by rw [h1, ← h2]; exact hc0)

end PadicSections.G
