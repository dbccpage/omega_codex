import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.PowerAutomorphism
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.ModelStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.PlaceDivisorPush

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.ZarhinThetaJacobians

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem place_push_model_eq {F : Type} [Field F] [Algebra k F] (M : CurveModelData k Ω F) (hM : M.ok) (s' : B.ConstantPreservingAut₃ k F)
    (γ : M.C.F ≃ₐ[Ω] M.C.F) (hγ : ∀ x : F, γ (M.j x) = M.j (s'.σ x)) (v : B.HPlace k F) :
    B.HPlace.push (ka γ) (M.e v) = M.e (B.HPlace.push s' v) := by
  have h4 := hM.2.2.2.2.2.1
  refine (h4 _ _).2 ?_
  have hinv : ∀ x : F, γ.symm (M.j x) = M.j (s'.σ.symm x) := fun x => by
    rw [AlgEquiv.symm_apply_eq, hγ, RingEquiv.apply_symm_apply]
  show ((M.e v).1.comap (ka γ).σ.symm.toRingHom).comap M.j = v.1.comap s'.σ.symm.toRingHom
  have hv := (h4 v (M.e v)).1 rfl
  rw [← hv]
  ext x
  simp only [ValuationSubring.mem_comap]
  show γ.symm (M.j x) ∈ (M.e v).1 ↔ M.j (s'.σ.symm x) ∈ (M.e v).1
  rw [hinv]

theorem div_push {F : Type} [Field F] [Algebra k F] (M : CurveModelData k Ω F) (hM : M.ok) (s' : B.ConstantPreservingAut₃ k F)
    (γ : M.C.F ≃ₐ[Ω] M.C.F) (hγ : ∀ x : F, γ (M.j x) = M.j (s'.σ x)) (D : B.HDiv k F) :
    B.HDiv.push (ka γ) (M.md D) = M.md (B.HDiv.push s' D) := by
  show Finsupp.mapDomain (B.HPlace.push (ka γ)) (Finsupp.mapDomain M.e D) =
    Finsupp.mapDomain M.e (Finsupp.mapDomain (B.HPlace.push s') D)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1
  funext v
  exact place_push_model_eq M hM s' γ hγ v

theorem gM_inv2 {C : Cv k Ω} {T : ThetaVarietyData k Ω} (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (γ : C.F ≃ₐ[Ω] C.F) (X : T.M) :
    DegreeZeroDivisorPushHom i (ka γ) (DegreeZeroDivisorPushHom i (ka γ⁻¹) X) = X := by
  have e : ka γ⁻¹ = (ka γ).inv := rfl
  rw [e]; exact degreeZeroDivisorPushHom_inv i (ka γ) X

theorem degreeZeroDivisorPushHom_inv_apply {C : Cv k Ω} {T : ThetaVarietyData k Ω} (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (γ : C.F ≃ₐ[Ω] C.F) (X : T.M) :
    DegreeZeroDivisorPushHom i (ka γ⁻¹) (DegreeZeroDivisorPushHom i (ka γ) X) = X := by
  have e : ka γ⁻¹ = (ka γ).inv := rfl
  rw [e]; exact PadicSections.G.InverseAutomorphismPush.gM_inv' i (ka γ) X

end PadicSections.G.PlaceDivisorPush
