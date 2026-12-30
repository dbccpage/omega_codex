import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.PowerSubfields
import Gln.AnabelianGeometry.Foundations.Curves.FormChainPoints.PrimeToPDescent
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.FixedConstants
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.DivisorFieldConstantDescent

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.FrobeniusPowerFamilies

theorem divisorFieldOfDefinition_le_of_rational_support (hJ5 : J5) (hAc : PlaceDivisorThirdStatement) {p : ℕ} (hp : p.Prime) {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (hU : IsUniversalDomain p k k Ω) (C : Cv k Ω) (hC : C.IsCurveModel) (X : C.Dv) (hX : X ∈ B.DegreeZeroDivisors Ω C.F)
    (hpt : ∀ V ∈ X.support, C.IsRationalPointOver (k0 k k Ω) V) : C.fl X ≤ k0 k k Ω := by
  haveI : IsAlgClosed k := hU.2.1.isAlgClosed
  haveI : IsAlgClosed Ω := hU.2.2.1
  intro a ha
  have hfix : ∀ σ : Ω ≃ₐ[k] Ω, σ a = a := by
    intro σ
    have hσ : C.gs σ X = X := by
      show Finsupp.mapDomain (B.HPlace.push (C.lift σ)) X = X
      conv_rhs => rw [← Finsupp.mapDomain_id (v := X)]
      refine Finsupp.mapDomain_congr fun V hV => ?_
      have h1 := (hAc p k k Ω hp hU C hC).2.2 σ
      refine h1.2.2 (k0 k k Ω) V (hpt V hV) (fun c hc => ?_)
      obtain ⟨c', rfl⟩ := AlgHom.mem_fieldRange.1 hc
      exact σ.commutes c'
    have h4 := ((hJ5 p k k Ω hp hU C hC ⊥ X 0 hX (B.DegreeZeroDivisors Ω C.F).zero_mem).2.2.2.1 σ).1
      (by rw [hσ, sub_self]; exact (B.Prin Ω C.F).zero_mem)
    exact h4 a ha
  obtain ⟨c, hc⟩ := PadicSections.G.TranscendentalAutomorphismFix.aut_fix hU.2.2.2 a hfix
  exact AlgHom.mem_fieldRange.2 ⟨c, hc⟩

theorem k0_res {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (p : ℕ) (L : Subfield k) (j : ℕ) :
    (k0 k k Ω).restrictScalars (Lpw p j L) = k0 (Lpw p j L) k Ω := by
  ext a
  rw [IntermediateField.mem_restrictScalars]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := AlgHom.mem_fieldRange.1 h
    exact AlgHom.mem_fieldRange.2 ⟨c, hc⟩
  · intro h
    obtain ⟨c, hc⟩ := AlgHom.mem_fieldRange.1 h
    exact AlgHom.mem_fieldRange.2 ⟨c, hc⟩

theorem fl_dn_le_k0_of_fl_le {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (C : Cv k Ω) (L : Subfield k)
    (j : ℕ) (F₁ : Subfield C.F) (v : C.CurvePlace₂) (hv : FormDescentAtPlace p C L j F₁ v) (X : C.Dv) (hX : X ∈ B.DegreeZeroDivisors Ω C.F)
    (h : C.fl X ≤ k0 k k Ω) : (Cv.dn (Lpw p j L) C F₁ v).fl X ≤ k0 (Lpw p j L) k Ω := by
  rw [← k0_res]
  exact ((hv.2.1 (k0 k k Ω)).2.2.1 X hX).2 h

end PadicSections.G.DivisorFieldConstantDescent
