import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SystemCentralCharacter.Unramified
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.CentralCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalReciprocity.SatakeInSpan
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SystemCentralCharacter
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.Cen2

theorem ev_smul {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle) (χ : x.Kˣ →* ℂˣ) (hχ : σ.IsCentralCharacter χ)
    (W : x.G n → ℂ) (hW : W ∈ σ.Wh ψ) (y : x.Kˣ) (A : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev W ((y : x.K) • A) = (χ y : ℂ) * LocalCorrespondence.ev W A := by
  obtain ⟨Λ, b, -, rfl⟩ := hW
  unfold LocalCorrespondence.ev
  by_cases hA : A.det ≠ 0
  · have hA' : ((y : x.K) • A).det ≠ 0 := by
      rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ y.ne_zero) hA
    rw [dif_pos hA', dif_pos hA]
    have e : Matrix.GeneralLinearGroup.mkOfDetNeZero ((y : x.K) • A) hA' =
        RamanujanSelberg.blockScalarDiagonal n y * Matrix.GeneralLinearGroup.mkOfDetNeZero A hA := by
      ext1
      simp only [Units.val_mul, scalar_val_eq_matrix_scalar, Matrix.GeneralLinearGroup.val_mkOfDetNeZero, Matrix.scalar_apply,
        ← Matrix.smul_eq_diagonal_mul]
    rw [e]
    beta_reduce
    rw [map_mul, Module.End.mul_apply, hχ, map_smul, smul_eq_mul]
  · have hA' : ¬ ((y : x.K) • A).det ≠ 0 := by
      rw [Matrix.det_smul]; push Not at hA ⊢; rw [hA, mul_zero]
    rw [dif_neg hA', dif_neg hA, mul_zero]

theorem eval_whittaker_const_mul {x : LocalCorrespondence.LF} {n : ℕ} (c : ℂ) (W : x.G n → ℂ) (A : Matrix (Fin n) (Fin n) x.K) :
    LocalCorrespondence.ev (fun g => c * W g) A = c * LocalCorrespondence.ev W A := by
  unfold LocalCorrespondence.ev; split_ifs <;> simp

theorem intN_const_mul₂ {x : LocalCorrespondence.LF} {m : ℕ} (D : LocalCorrespondence.Ms x) (c : ℂ) (F : x.G m → ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun h => c * F h) = c * LocalCorrespondence.iwasawaIntegral₂ D F := by
  unfold LocalCorrespondence.iwasawaIntegral₂
  rw [← tsum_mul_left]
  congr 1
  funext a
  simp only [eval_whittaker_const_mul, integral_const_mul]
  ring

theorem whittakerPairFunction_smul {F' k' : Type} [Field F'] [NumberField F'] [Field k'] [NumberField k'] [Algebra F' k']
    {G : ArtinGalois.EllipticWhittakerLocal.Glob F' k'} (Q : QS G) {m : ℕ} (W₁ W₂ : Q.x.G (m + 1) → ℂ) (σ : LocalCorrespondence.Irr Q.x (m + 1))
    (χ : Q.x.Kˣ →* ℂˣ) (hχ : σ.IsCentralCharacter χ) (hW : W₂ ∈ σ.Wh Q.D.ψ⁻¹) (y : Q.x.Kˣ) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) :
    Q.SplitTestFunctionOfWhittaker W₁ W₂ ((y : Q.x.K) • M) = (χ y : ℂ) * Q.SplitTestFunctionOfWhittaker W₁ W₂ M := by
  unfold QS.SplitTestFunctionOfWhittaker QS.per
  have e : (fun a : Q.x.G (m + 1) => LocalCorrespondence.ev W₂ (a.val * ((y : Q.x.K) • M))) =
      fun a => (χ y : ℂ) * LocalCorrespondence.ev W₂ (a.val * M) := by
    funext a
    rw [Matrix.mul_smul, ev_smul σ _ χ hχ W₂ hW]
  rw [e, ← intN_const_mul₂]
  congr 1
  funext h
  rw [eval_whittaker_const_mul]
  ring

theorem dual_cc {x : LocalCorrespondence.LF} {n : ℕ} (σ τ : LocalCorrespondence.Irr x n) (hd : σ.IsDual τ) (χ₁ χ₂ : x.Kˣ →* ℂˣ) (h₁ : σ.IsCentralCharacter χ₁)
    (h₂ : τ.IsCentralCharacter χ₂) (y : x.Kˣ) : (χ₁ y : ℂ) * χ₂ y = 1 := by
  obtain ⟨B, hB0, hB⟩ := hd
  obtain ⟨a, b, hab⟩ : ∃ a b, B a b ≠ 0 := by
    by_contra hc; push Not at hc
    exact hB0 (LinearMap.ext fun a => LinearMap.ext fun b => hc a b)
  have e := hB (RamanujanSelberg.blockScalarDiagonal n y) a b
  rw [h₁ y a, h₂ y b] at e
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at e
  have e2 : ((χ₁ y : ℂ) * χ₂ y) * B a b = 1 * B a b := by
    calc ((χ₁ y : ℂ) * χ₂ y) * B a b = (χ₂ y : ℂ) * ((χ₁ y : ℂ) * B a b) := by ring
      _ = B a b := e
      _ = 1 * B a b := (one_mul _).symm
  exact mul_right_cancel₀ hab e2

theorem cusp_transl {F : Type} [Field F] [NumberField F] {n : ℕ} {φ : RamanujanSelberg.G F n → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ)
    (h : RamanujanSelberg.G F n) : RamanujanSelberg.IsCuspForm (fun g => φ (g * h)) where
  cont := hφ.cont.comp (continuous_mul_const h)
  inv γ g := by simp only [mul_assoc]; exact hφ.inv γ (g * h)
  cen z := by
    obtain ⟨c, hc⟩ := hφ.cen z
    exact ⟨c, fun g => by simp only [mul_assoc]; exact hc (g * h)⟩
  bdd := by obtain ⟨C, hC⟩ := hφ.bdd; exact ⟨C, fun g => hC _⟩
  cusp i hi hin μ _ D hD g := by simp only [mul_assoc]; exact hφ.cusp i hi hin μ D hD (g * h)
  ne := by
    intro h0
    apply hφ.ne
    funext g
    have := congrFun h0 (g * h⁻¹)
    simpa using this

theorem inSpan_mem {k : Fld} [NumberField k] {n : ℕ} {φ φ' : RamanujanSelberg.G k n → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ)
    (hsph : ArtinGalois.Aut.Sph φ) (hs : ArtinGalois.FieldTowers.InSpan φ φ') : φ' ∈ ArtinGalois.Aut.SatakeSpan φ := by
  obtain ⟨s, c, rfl⟩ := hs
  have e : (fun g => ∑ h ∈ s, c h * φ (g * h)) = ∑ h ∈ s, c h • (fun g => φ (g * h)) := by
    funext g; simp [Finset.sum_apply]
  rw [e]
  refine Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨hsph, cusp_transl hφ h, ?_⟩)
  exact ArtinGaloisProofs.SatakeLocalReciprocity.sat_span ⟨{h}, fun _ => 1, by funext g; simp⟩

end ArtinGaloisProofs.SystemCentralCharacter
