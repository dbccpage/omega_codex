import Gln.ArtinConjecture.GaloisFields.LFunctions.Doubling.SchwartzTestFunction
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
set_option autoImplicit false
open MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ZetaGammaFactorProduct
open LocalCorrespondence
variable {x : LF} {n : ℕ}

theorem dual_ex (V : WD x n) : ∃ U, V.IsDual U := by
  refine ⟨WeilDeligneDictionary.WeilDeligneDualParameter.dualWeilDeligne V, 1, ?_, fun w => ?_⟩
  · rw [WeilDeligneDictionary.WeilDeligneDualParameter.dualWD_monodromy_eq_neg_transpose]; simp
  · rw [WeilDeligneDictionary.WeilDeligneDualParameter.dualWD_rho_eq_transpose_inv, Units.val_one, Matrix.mul_one, ← Matrix.transpose_mul, ← map_mul, inv_mul_cancel,
      map_one, Matrix.transpose_one]

theorem det_scalar_eq_pow (z : x.Kˣ) : GeneralLinearGroup.det (RamanujanSelberg.blockScalarDiagonal n z : x.G n) = z ^ n := by
  refine Units.ext ?_
  simp [RamanujanSelberg.blockScalarDiagonal, GeneralLinearGroup.val_det_apply, Matrix.det_diagonal]

theorem cc_tw {σ ρ : Irr x n} {χ' ω : x.Kˣ →* ℂˣ} (h : σ.IsDetCharacterTwist χ' ρ) (hω : σ.IsCentralCharacter ω) : ρ.IsCentralCharacter (χ' ^ n * ω) := by
  obtain ⟨e, he⟩ := h
  intro z a
  obtain ⟨a, rfl⟩ := e.surjective a
  rw [he, hω, map_smul, smul_smul, det_scalar_eq_pow, map_pow]
  simp

theorem z2_val (h2 : @ArtinGalois.TDbl.LocalZetaValueAtLevel x n) (σ τ : Irr x n) (B : σ.V →ₗ[ℂ] τ.V →ₗ[ℂ] ℂ) (μ : Measure (x.G n))
    (z : x.Kˣ) (χ ω : x.Kˣ →* ℂˣ) (U : Subgroup (x.G n)) (a : σ.V) (b : τ.V) (hμ : μ.IsHaarMeasure)
    (hU : IsOpen (U : Set (x.G n))) (hc : IsCompact (U : Set (x.G n))) (h1 : μ U = 1) (hω : σ.IsCentralCharacter ω)
    (hfix : ∀ k ∈ U, σ.π k a = a) :
    ArtinGalois.TDbl.Z2 μ χ (ArtinGalois.TDbl.levelCosetTestFunction χ z U) (ArtinGalois.TDbl.levelCosetTestFunction χ z U) (fun g => B (σ.π g a) b) =
      ((χ z : ℂ) ^ n * (ω z : ℂ)) ^ 2 * B a b := by
  unfold ArtinGalois.TDbl.LocalZetaValueAtLevel at h2
  have key : ∀ g' : x.G n, (∫ g, ArtinGalois.TDbl.levelCosetTestFunction χ z U g'.val * (χ (GeneralLinearGroup.det g') : ℂ) *
      ArtinGalois.TDbl.levelCosetTestFunction χ z U g.val * (χ (GeneralLinearGroup.det g) : ℂ) * B (σ.π (g' * g) a) b ∂μ) =
      ((χ z : ℂ) ^ n * (ω z : ℂ)) *
        (ArtinGalois.TDbl.levelCosetTestFunction χ z U g'.val * (χ (GeneralLinearGroup.det g') : ℂ) * B (σ.π g' a) b) := by
    intro g'
    have h := h2 σ τ (B.comp (σ.π g')) μ z χ ω U a b hμ hU hc h1 hω hfix
    unfold ArtinGalois.TDbl.LocalZetaOnCoefficient at h
    simp only [LinearMap.comp_apply] at h
    rw [show ((χ z : ℂ) ^ n * (ω z : ℂ)) *
        (ArtinGalois.TDbl.levelCosetTestFunction χ z U g'.val * (χ (GeneralLinearGroup.det g') : ℂ) * B (σ.π g' a) b) =
        ArtinGalois.TDbl.levelCosetTestFunction χ z U g'.val * (χ (GeneralLinearGroup.det g') : ℂ) *
          ((χ z : ℂ) ^ n * (ω z : ℂ) * B (σ.π g' a) b) by ring, ← h, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [map_mul, Module.End.mul_apply]
    ring
  unfold ArtinGalois.TDbl.Z2
  simp only [key]
  have h := h2 σ τ B μ z χ ω U a b hμ hU hc h1 hω hfix
  unfold ArtinGalois.TDbl.LocalZetaOnCoefficient at h
  rw [integral_const_mul, h]
  ring

end ArtinGaloisProofs.ZetaGammaFactorProduct

theorem ArtinGalois.TDbl.doublingValueAtLevelOfFactorization_holds : ArtinGalois.TDbl.DoublingValueAtLevelOfFactorization := by
  unfold ArtinGalois.TDbl.DoublingValueAtLevelOfFactorization
  intro x n h3 h2 hG
  unfold ArtinGalois.TDbl.LocalDoublingFactorizationCont at h3
  unfold ArtinGalois.TDbl.GamProd at hG
  unfold ArtinGalois.TDbl.DoublingValueAtLevel
  intro L D σ τ ρ ρ₁ ρ' V' Φ B μ c z χ χ' ω ξ ν U a b hn hμ hU hc h1 hu hg hI hB hω hχ hab hξ hχ' htw hD hV' hΦ hfix
  obtain ⟨V, hV⟩ := ArtinGaloisProofs.ZetaGammaFactorProduct.dual_ex (L.r x n ρ)
  have hS := ArtinGaloisProofs.ZetaGammaFactorProduct.schwartz_levelTestFunction χ hχ z U hU hc
  have e := h3 L D σ τ ρ V Φ B μ c χ χ' ω ξ _ _ a b hn hμ hu hg hI hB hω hχ hab hξ hχ' htw hV hΦ hS hS
  rw [e, ArtinGaloisProofs.ZetaGammaFactorProduct.z2_val h2 σ τ B μ z χ ω U a b hμ hU hc h1 hω hfix, ← hξ z]
  have hg' := hG L D ρ ρ₁ ρ' V V' Φ ν _ hn hD (ArtinGaloisProofs.ZetaGammaFactorProduct.cc_tw htw hω) hV hV' hΦ
  have hm : (((χ' ^ n * ω) (-1 : x.Kˣ) : ℂˣ) : ℂ) = (ξ (-1) : ℂ) := by
    rw [hξ, MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, hχ']
    simp
  rw [hm] at hg'
  have hne : ArtinGalois.TDbl.gam L D.ψ ρ' V' Φ 0 ≠ 0 := fun h => by
    rw [h, mul_zero] at hg'
    exact (ξ (-1)).ne_zero hg'.symm
  rw [show -(c * z * z) = -1 * c * z * z by simp, map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul,
    Units.val_mul, ← hg']
  field_simp
