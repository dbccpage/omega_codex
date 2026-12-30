import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.UnitaryTwistInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPlacesMass

section tw
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem unipotent_blockTriangular_and_diag_eq_one {i : ℕ} (u : RamanujanSelberg.Blk n i → x.K) :
    (RamanujanSelberg.uni u : x.G n).val.BlockTriangular id ∧ ∀ a, (RamanujanSelberg.uni u : x.G n).val a a = 1 := by
  constructor
  · intro a b hab
    have hba : b < a := hab
    have hne : a ≠ b := ne_of_gt hba
    simp only [RamanujanSelberg.uni, RamanujanSelberg.blk, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, if_neg hne]
    rw [dif_neg]
    · simp
    · rintro ⟨h1, h2⟩
      have : b.val < a.val := hba
      omega
  · intro a
    simp only [RamanujanSelberg.uni, RamanujanSelberg.blk, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, if_true]
    rw [dif_neg]
    · simp
    · rintro ⟨h1, h2⟩; omega

theorem sc_twist (σ : LocalCorrespondence.Irr x n) (χ : x.Kˣ →* ℂˣ) (hχ : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ) (hs : σ.SC) :
    (ArtinGaloisProofs.FamilyCount.twist σ χ hχ).SC := by
  intro i hi hin
  have key : ∀ (u : RamanujanSelberg.Blk n i → x.K), (ArtinGaloisProofs.FamilyCount.twist σ χ hχ).π (RamanujanSelberg.uni u) = σ.π (RamanujanSelberg.uni u) := by
    intro u
    have hd := det_uni (RamanujanSelberg.uni u : x.G n) (unipotent_blockTriangular_and_diag_eq_one u).1 (unipotent_blockTriangular_and_diag_eq_one u).2
    show ArtinGaloisProofs.FamilyCount.twRep σ χ (RamanujanSelberg.uni u) = σ.π (RamanujanSelberg.uni u)
    refine LinearMap.ext fun a => ?_
    rw [ArtinGaloisProofs.FamilyCount.twRep_apply, hd, map_one, Units.val_one, one_smul]
  simp only [key]
  exact hs i hi hin

theorem dual_twist {σ₁ σ₂ : LocalCorrespondence.Irr x n} (χ : x.Kˣ →* ℂˣ) (hχ : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ) (hχ' : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ⁻¹)
    (hd : σ₁.IsDual σ₂) :
    (ArtinGaloisProofs.FamilyCount.twist σ₁ χ hχ).IsDual (ArtinGaloisProofs.FamilyCount.twist σ₂ χ⁻¹ hχ') := by
  obtain ⟨B, hB0, hBi⟩ := hd
  refine ⟨B, hB0, fun g (a : σ₁.V) (b : σ₂.V) => ?_⟩
  show B ((((χ (GeneralLinearGroup.det g)) : ℂˣ) : ℂ) • σ₁.π g a) (((((χ⁻¹) (GeneralLinearGroup.det g)) : ℂˣ) : ℂ) • σ₂.π g b) = B a b
  rw [map_smul, map_smul, LinearMap.smul_apply, hBi,
    smul_smul, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, inv_mul_cancel₀ (Units.ne_zero _), one_smul]

theorem unr_inv {χ : x.Kˣ →* ℂˣ} (h : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ) : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ⁻¹ := fun z hz => by
  rw [MonoidHom.inv_apply, h z hz, inv_one]

theorem valued_det_eq_one_of_mem_integralGL (k : x.G n) (hk : k ∈ RamanujanSelberg.KO x.v n) :
    Valued.v ((GeneralLinearGroup.det k : x.Kˣ) : x.K) = 1 := by
  obtain ⟨g, rfl⟩ := hk
  have e : ((GeneralLinearGroup.det (GeneralLinearGroup.map (x.v.adicCompletionIntegers x.F).subtype g) : x.Kˣ) : x.K) =
      ((GeneralLinearGroup.det g : (x.v.adicCompletionIntegers x.F)ˣ) : x.v.adicCompletionIntegers x.F) := by
    simp only [GeneralLinearGroup.val_det_apply]
    exact (RingHom.map_det (x.v.adicCompletionIntegers x.F).subtype (g : Matrix (Fin n) (Fin n) _)).symm
  rw [e]
  exact ArtinGaloisProofs.FamilyCount.integers_isUnit_iff.1 (Units.isUnit _)

theorem fixed_twist (σ : LocalCorrespondence.Irr x n) (χ : x.Kˣ →* ℂˣ) (hχ : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ) (e : ℕ) :
    WeilDeligneDictionary.fixed (ArtinGaloisProofs.FamilyCount.twist σ χ hχ) e = WeilDeligneDictionary.fixed σ e := by
  unfold WeilDeligneDictionary.fixed
  refine iInf_congr fun kk => iInf_congr fun hk => ?_
  have e : (ArtinGaloisProofs.FamilyCount.twist σ χ hχ).π kk = σ.π kk := by
    show ArtinGaloisProofs.FamilyCount.twRep σ χ kk = σ.π kk
    refine LinearMap.ext fun a => ?_
    rw [ArtinGaloisProofs.FamilyCount.twRep_apply, hχ _ (valued_det_eq_one_of_mem_integralGL kk hk.1), Units.val_one, one_smul]
  rw [e]
  rfl

theorem unrChar_norm (c : ℂˣ) (hc : ‖(c : ℂ)‖ = 1) (z : x.Kˣ) : ‖(ArtinGaloisProofs.FamilyCount.unrChar (x := x) c z : ℂ)‖ = 1 := by
  unfold ArtinGaloisProofs.FamilyCount.unrChar
  simp only [MonoidHom.comp_apply, zpowersHom_apply, Units.val_zpow_eq_zpow_val, norm_zpow, hc, _root_.one_zpow]

theorem exists_root (w : ℂˣ) (hw : ‖(w : ℂ)‖ = 1) (N : ℕ) (hN : 0 < N) :
    ∃ c : ℂˣ, c ^ N = w ∧ ‖(c : ℂ)‖ = 1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (w : ℂ) hN
  have hz0 : z ≠ 0 := fun h => by rw [h, zero_pow hN.ne'] at hz; exact Units.ne_zero w hz.symm
  refine ⟨Units.mk0 z hz0, Units.ext (by simp [hz]), ?_⟩
  have h1 : ‖z‖ ^ N = 1 := by rw [← norm_pow, hz, hw]
  simp only [Units.val_mk0]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) hN.ne').1 h1

end tw
end ArtinGaloisProofs.SplitPlacesMass
