import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.LocalEulerCharacteristic.FiniteLevelDualLattice
set_option autoImplicit false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge Matrix

namespace ArtinGaloisProofs.IntegralLimitGrowth
open ArtinGalois.TateEulerIntegralRep
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem galoisInvariantsSpan_eq_map {V1 V2 : Type} [AddCommGroup V1] [Module ℚ_[p] V1] [AddCommGroup V2] [Module ℚ_[p] V2]
    (H : Subgroup (Γ p)) (e : V2 ≃ₗ[ℚ_[p]] V1) (ρ1 : Γ p → Module.End ℚ_[p] V1) (ρ2 : Γ p → Module.End ℚ_[p] V2)
    (he : ∀ g v, ρ1 g (e v) = e (ρ2 g v)) :
    ArtinGalois.TateEulerLimit.galoisInvariantsSpan H ρ1 = (ArtinGalois.TateEulerLimit.galoisInvariantsSpan H ρ2).map (e : V2 →ₗ[ℚ_[p]] V1) := by
  unfold ArtinGalois.TateEulerLimit.galoisInvariantsSpan
  rw [Submodule.map_span]
  congr 1
  ext u
  constructor
  · intro hu
    refine ⟨e.symm u, fun g hg => ?_, by simp⟩
    apply e.injective
    rw [← he, e.apply_symm_apply, hu g hg]
  · rintro ⟨v, hv, rfl⟩ g hg
    simp only [LinearEquiv.coe_coe]
    rw [he, hv g hg]

variable {H : Subgroup (Γ p)} {m : ℕ} {R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]}

theorem cyclotomicCharPadic_eq_algebraMap (g : Γ p) : ArtinGalois.TateEulerLimit.cyclotomicCharPadic₂ p g = algebraMap ℤ_[p] ℚ_[p] ((ArtinGalois.TateEulerCharacteristic.cyclotomicCharPadicInt₄ p g : ℤ_[p]ˣ) : ℤ_[p]) := rfl

theorem dual_intertwine (g : Γ p) (v : Fin m → ℚ_[p]) :
    ArtinGalois.TateEulerLimit.twistedDualRepOverField (ArtinGalois.TateEulerLimit.cyclotomicCharPadic₂ p) (ArtinGalois.TateEulerLimit.integralMatrixRep p R) g (Module.piEquiv (Fin m) ℚ_[p] ℚ_[p] v) =
      Module.piEquiv (Fin m) ℚ_[p] ℚ_[p] (ArtinGalois.TateEulerLimit.integralMatrixRep p (tateDualMatrix p R) g v) := by
  refine LinearMap.ext fun w => ?_
  set A := (R g⁻¹).map (algebraMap ℤ_[p] ℚ_[p])
  have hd : (tateDualMatrix p R g).map (algebraMap ℤ_[p] ℚ_[p]) = ArtinGalois.TateEulerLimit.cyclotomicCharPadic₂ p g • A.transpose := by
    ext i j; simp [A, tateDualMatrix, cyclotomicCharPadic_eq_algebraMap, Matrix.map_apply, Matrix.transpose_apply, Matrix.smul_apply]
  simp only [ArtinGalois.TateEulerLimit.twistedDualRepOverField, ArtinGalois.TateEulerLimit.integralMatrixRep, LinearMap.smul_apply, LinearMap.dualMap_apply,
    Module.piEquiv_apply_apply, Matrix.toLin'_apply, smul_eq_mul]
  rw [hd]
  change ArtinGalois.TateEulerLimit.cyclotomicCharPadic₂ p g * ((A *ᵥ w) ⬝ᵥ v) = w ⬝ᵥ ((ArtinGalois.TateEulerLimit.cyclotomicCharPadic₂ p g • A.transpose) *ᵥ v)
  rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, smul_eq_mul]

theorem dualInv_holds : DualInv p := by
  intro H m R hI
  refine ⟨intRep_dual hI, ?_⟩
  rw [galoisInvariantsSpan_eq_map H (Module.piEquiv (Fin m) ℚ_[p] ℚ_[p]) _ (ArtinGalois.TateEulerLimit.integralMatrixRep p (tateDualMatrix p R)) dual_intertwine]
  exact LinearEquiv.finrank_map_eq _ _

end
end ArtinGaloisProofs.IntegralLimitGrowth
