import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Model
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.AlgebraicBaseChange.Sections

noncomputable section

open Classical

namespace PadicSections.G.ReductionsUnderBaseChange

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.BaseChangeConstants PadicSections.G.BaseChangeSections₂ PadicSections.G.JacobianBaseChangeParts PadicSections.G.PointsUnderBaseChange

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem baseChange_fixedOver_iff (C : Cv K Ω) (L : IntermediateField k Ω) (X : C.Dv) :
    (Cv.curveAlgebraicBaseChange k C).IsGaloisFixedDivisor L X ↔ C.IsGaloisFixedDivisor (L.restrictScalars K) X := by
  constructor
  · intro h σ hσ
    have h0 : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => hσ c (base_field_le_restrictScalars L hc)
    have := h (lft σ h0) (fun c hc => hσ c hc)
    have e : restrictScalarsAutHom K k Ω (lft σ h0) = σ := restrictScalarsAutHom_lift σ h0
    unfold Cv.gs at this ⊢
    rw [← e]
    exact this
  · intro h σ hσ
    exact h (restrictScalarsAutHom K k Ω σ) (fun c hc => hσ c hc)

theorem isRationalFrame_up (C : Cv K Ω) (Φ : C.Frm) (Φ' : (Cv.curveAlgebraicBaseChange k C).Frm) (ht : Φ'.t = Φ.t) (hD : Φ'.D₀ = Φ.D₀)
    (h : C.IsRationalFrame (k0 K k Ω) Φ) : (Cv.curveAlgebraicBaseChange k C).IsRationalFrame (k0 k k Ω) Φ' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun V hV => ?_, fun L V hV hL => ?_⟩
  · rw [hD] at hV
    exact (pt_k0 C V).2 (h1 V hV)
  · rw [ht, rationalFunctionField_baseChange]
    refine h2 (L.restrictScalars K) V ((pt_up C L V).1 hV) ?_
    rw [← restrictScalars_base_field (K := K)]
    exact fun x hx => hL hx

theorem theta_zero_baseChange (C : Cv K Ω) (Φ : C.Frm) (Φ' : (Cv.curveAlgebraicBaseChange k C).Frm) (d : C.Dv → Ω) (ht : Φ'.t = Φ.t)
    (hlt : Φ'.lt = Φ.lt) (hD : Φ'.D₀ = Φ.D₀) (h : Cv.IsThetaDeterminant Φ d) : Cv.IsThetaDeterminant Φ' d := by
  obtain ⟨t', ht', lt', lto', D', hdeg', hl'⟩ := Φ'
  simp only at ht hlt hD
  subst ht hlt hD
  exact h

theorem evC_constantExtension {p : ℕ} (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (h : C.EvC d η) : (Cv.curveAlgebraicBaseChange k C).EvC d η := by
  obtain ⟨ε, h1, h2⟩ := h
  refine ⟨ε, fun L X hL hX => ?_, h2⟩
  exact h1 (L.restrictScalars K) X ((cl_iff hU L).1 hL) ((baseChange_fixedOver_iff C L X.1).1 hX)

theorem rj_constantExtension (C : Cv K Ω) (s : Sp Ω) (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (h : C.IsCurveReductionAlong (k0 K k Ω) s u rd rp) : (Cv.curveAlgebraicBaseChange k C).IsCurveReductionAlong (k0 k k Ω) s u rd rp := by
  unfold Cv.IsCurveReductionAlong at h ⊢
  rw [rationalFunctionField_baseChange_constants]
  exact h

end PadicSections.G.ReductionsUnderBaseChange
