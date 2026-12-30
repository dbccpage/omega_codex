import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.ProductCount
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.HeckeCharacterUnique
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount

section loc
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem isTw_cc {σ τ : LocalCorrespondence.Irr x n} {χ ω ω' : x.Kˣ →* ℂˣ} (h : σ.IsDetCharacterTwist χ τ) (hc : σ.IsCentralCharacter ω) (hc' : τ.IsCentralCharacter ω')
    (z : x.Kˣ) : ω' z = ω z * χ z ^ n := by
  obtain ⟨a, ha⟩ := irr_ne σ
  obtain ⟨e, he⟩ := h
  have h1 := he (RamanujanSelberg.blockScalarDiagonal n z) a
  rw [hc' z (e a), hc z a, LinearEquiv.map_smul, smul_smul, det_scalar_matrix] at h1
  have hea : e a ≠ 0 := fun h0 => ha (e.injective (h0.trans (map_zero e).symm))
  apply Units.ext
  have := smul_left_injective ℂ hea h1
  simp only [map_pow, Units.val_pow_eq_pow_val] at this
  rw [Units.val_mul, Units.val_pow_eq_pow_val, this, mul_comm]

theorem isTw_iso {σ τ τ' : LocalCorrespondence.Irr x n} {χ : x.Kˣ →* ℂˣ} (h : σ.IsDetCharacterTwist χ τ) (h' : σ.IsDetCharacterTwist χ τ') :
    LocalCorrespondence.Irr.Iso τ τ' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e.symm.trans e', fun g b => ?_⟩
  simp only [LinearEquiv.trans_apply, MonoidHom.one_apply, Units.val_one, one_smul]
  have h1 := he g (e.symm b)
  rw [LinearEquiv.apply_symm_apply] at h1
  rw [h1, LinearEquiv.map_smul, LinearEquiv.symm_apply_apply, he', LinearEquiv.map_smul]

theorem isTw_symm {σ τ : LocalCorrespondence.Irr x n} {χ : x.Kˣ →* ℂˣ} (h : σ.IsDetCharacterTwist χ τ) : τ.IsDetCharacterTwist χ⁻¹ σ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun g b => ?_⟩
  apply e.injective
  have := he g (e.symm b)
  rw [LinearEquiv.apply_symm_apply] at this
  rw [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, this, smul_smul]
  simp

theorem isTw_trans {σ τ ρ : LocalCorrespondence.Irr x n} {χ χ' : x.Kˣ →* ℂˣ} (h : σ.IsDetCharacterTwist χ τ) (h' : τ.IsDetCharacterTwist χ' ρ) :
    σ.IsDetCharacterTwist (χ * χ') ρ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e.trans e', fun g a => ?_⟩
  simp only [LinearEquiv.trans_apply]
  rw [he' g (e a), he g a, LinearEquiv.map_smul, smul_smul]
  simp [mul_comm]

theorem isTw_of_iso_tw {σ σ' τ : LocalCorrespondence.Irr x n} {χ : x.Kˣ →* ℂˣ} (hi : LocalCorrespondence.Irr.Iso σ σ') (h : σ'.IsDetCharacterTwist χ τ) :
    σ.IsDetCharacterTwist χ τ := by
  have := isTw_trans hi h
  rwa [show (1 : x.Kˣ →* ℂˣ) * χ = χ from one_mul χ] at this

theorem isTw_tw_iso {σ τ τ' : LocalCorrespondence.Irr x n} {χ : x.Kˣ →* ℂˣ} (h : σ.IsDetCharacterTwist χ τ) (hi : LocalCorrespondence.Irr.Iso τ τ') :
    σ.IsDetCharacterTwist χ τ' := by
  have := isTw_trans h hi
  rwa [show χ * (1 : x.Kˣ →* ℂˣ) = χ from mul_one χ] at this

end loc

section unr
variable {F : Type} [Field F] [NumberField F]

theorem unr_eq {v : RamanujanSelberg.Pl F} {ϖ : (v.adicCompletion F)ˣ} (hϖ : RamanujanSelberg.Unif v ϖ) {χ χ' : (LocalCorrespondence.lf v).Kˣ →* ℂˣ}
    (h : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ) (h' : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ') (he : χ ϖ = χ' ϖ) : χ = χ' := by
  ext z
  obtain ⟨m, u, rfl⟩ := unit_decomp hϖ z
  have hu : Valued.v (((Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u : (v.adicCompletion F)ˣ)) :
      v.adicCompletion F) = 1 := by
    have := (integers_isUnit_iff (x := LocalCorrespondence.lf v)).1 u.isUnit
    exact this
  rw [map_mul, map_mul, map_zpow, map_zpow, h _ hu, h' _ hu, he]

end unr

end ArtinGaloisProofs.FamilyCount
