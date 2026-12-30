import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.DivisorRational
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.ThetaRatioFamilyExtended
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.GeometricExistence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem thetaDivisorRationalReplacement_holds : ThetaDivisorRationalReplacement := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC h T hT π hπ a _ _ _
  obtain ⟨b₁, hb₁k, D, e, c, hK, hprop, hzero⟩ := exists_thetaRatio_family_strong p K k Ω hp hU C hC h T hT π hπ a
  have hrat : ∀ b : T.M, T.IsFixedOverSubfield (k0 K k Ω) b → ∃ κ : Ω, κ ≠ 0 ∧
      κ • e b ∈ C.FunctionSubfieldOver (k0 K k Ω ⊔ T.fl a) := by
    intro b hb
    by_cases hex : ∃ (V : C.CurvePlace₂) (y : T.M), π V = ZarhinThetaJacobians.cl T y ∧
        T.ϑ (y + b) * T.ϑ (y + (a + b₁)) ≠ 0
    · exact exists_smul_thetaRatio_mem_rationalFunctions p K k Ω hp hU C hC h T hT π hπ a b b₁ hb hb₁k (e b) hex (hprop b hex)
    · exact ⟨1, one_ne_zero, by rw [hzero b hex, smul_zero]; exact (C.FunctionSubfieldOver _).zero_mem⟩
  obtain ⟨Bs, hBk, hBw, hBc⟩ := exists_finite_translate_cover p K k Ω hp hU C hC h T hT π hπ a
  exact ⟨D, thetaDivisor_rational_of_sections p K k Ω hp hU C hC h T hT π hπ a D e c hK Bs hBk hBw hBc (fun β hβ => hrat β (hBk β hβ)),
    e, ⟨c, hK⟩, hrat⟩

theorem thetaPullback_exists : Kta := thetaDivisor_exists_of_family_of_replacement thetaDivisorFamilyExists_holds thetaDivisorRationalReplacement_holds

end PadicSections.G.Mv
