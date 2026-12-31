import Gln.AbelianVarieties.ThetaFunctions.GeometricPoints.ExponentialMap

namespace TorusPolarisation.T

open CategoryTheory AlgebraicGeometry Matrix Five
variable {f f' : ℂ → ℂ → ℂ}
namespace GaloisConjugateEvaluation

theorem ev_map {Y : Scheme.{0}} (σ : ℂ →+* ℂ) (x : Spec (.of ℂ) ⟶ Y) (U : Y.Opens)
    (h' : ⊤ ≤ (ThetaGeometricPoints.specMap σ ≫ x) ⁻¹ᵁ U) :
    ⊤ ≤ x ⁻¹ᵁ U ∧ ∀ s, ThetaGeometricPoints.ev (ThetaGeometricPoints.specMap σ ≫ x) U s = σ (ThetaGeometricPoints.ev x U s) := by
  have h : ⊤ ≤ x ⁻¹ᵁ U := fun y _ => by
    have := h' (Set.mem_univ y)
    have e : ThetaGeometricPoints.specMap σ y = y := Subsingleton.elim (α := PrimeSpectrum ℂ) _ _
    change x (ThetaGeometricPoints.specMap σ y) ∈ U at this
    rwa [e] at this
  refine ⟨h, fun s => ?_⟩
  rw [ThetaGeometricPoints.ev, ThetaGeometricPoints.ev, dif_pos h', dif_pos h,
    ← Scheme.Hom.appLE_comp_appLE (ThetaGeometricPoints.specMap σ) x _ ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (x.appLE _ ⊤ h s))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom σ))

end GaloisConjugateEvaluation

end TorusPolarisation.T
