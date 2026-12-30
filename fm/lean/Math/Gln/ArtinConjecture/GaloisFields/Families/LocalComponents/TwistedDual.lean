import Gln.ArtinConjecture.GaloisFields.Families.LocalComponents.GenericComponent
import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.LocalFactorShift
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.UnramifiedCharacter
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TowerMemberLocalComponents
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs ArtinGaloisProofs.FamilyCount ArtinGalois.AutomorphicHeckeAnalysis.MemK2 ArtinGalois.EllipticWhittakerLocal

theorem norm_one_iff' {x : LocalCorrespondence.LF} {z : x.K} : ‖z‖ = 1 ↔ Valued.v z = 1 :=
  ⟨fun h => le_antisymm (Valued.toNormedField.norm_le_one_iff.mp h.le) (Valued.toNormedField.one_le_norm_iff.mp h.ge),
    fun h => le_antisymm (Valued.toNormedField.norm_le_one_iff.mpr h.le) (Valued.toNormedField.one_le_norm_iff.mpr h.ge)⟩

theorem kTwDual : KTwDual := by
  intro llc x n σ σ' τ τ' χ hχ htw hd hd'
  obtain ⟨a, ε, r, hL⟩ := llc.2.2.1
  have hu : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ⁻¹ := fun z hz => by
    have : ‖(z : x.K)‖ = 1 := norm_one_iff'.2 hz
    simp [hχ z this]
  have h1 : τ.IsDetCharacterTwist χ⁻¹ (twist τ χ⁻¹ hu) := twist_isTw τ χ⁻¹ hu
  have h2 : σ'.IsDual (twist τ χ⁻¹ hu) := by
    obtain ⟨e, he⟩ := htw
    obtain ⟨B, hB0, hBinv⟩ := hd
    refine ⟨B.comp (e.symm : σ'.V →ₗ[ℂ] σ.V), ?_, fun g a' (b : τ.V) => ?_⟩
    · intro h0
      apply hB0
      ext a b
      have h := LinearMap.congr_fun (LinearMap.congr_fun h0 (e a)) b
      have h' : B (e.symm (e a)) b = 0 := h
      rw [LinearEquiv.symm_apply_apply] at h'
      exact h'
    · show B (e.symm (σ'.π g a')) ((((χ⁻¹) (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) • τ.π g b) = B (e.symm a') b
      have hs : e.symm (σ'.π g a') = ((χ (Matrix.GeneralLinearGroup.det g) : ℂˣ) : ℂ) • σ.π g (e.symm a') := by
        apply e.injective
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_smul]
        have := he g (e.symm a')
        rwa [LinearEquiv.apply_symm_apply] at this
      rw [hs]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hBinv]
      rw [← mul_assoc, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero _), one_mul]
  exact isTw_tw_iso h1 (ArtinGaloisProofs.DualTwistLFactor.iso_of_dual ⟨a, ε, r, hL⟩ h2 hd')

end ArtinGaloisProofs.TowerMemberLocalComponents
