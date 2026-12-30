import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.Regularity
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] {r : ℕ}


set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma conv_eq (Z : Fix k r) (γ α φ : RamanujanSelberg.G k r → ℂ) (hγ : Continuous γ) (hγs : HasCompactSupport γ)
    (hα : Continuous α) (hαs : HasCompactSupport α) (hφ : Continuous φ) :
    Z.R γ (Z.R α φ) = Z.R (conv Z γ α) φ := by
  funext g
  haveI := Z.h
  haveI : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  haveI : SigmaFinite Z.μ := by set_option synthInstance.maxHeartbeats 400000 in infer_instance
  unfold Fix.R conv
  have step1 : ∀ y, ∫ h, α h * φ (g * y * h) ∂Z.μ = ∫ h, α (y⁻¹ * h) * φ (g * h) ∂Z.μ := by
    intro y
    rw [← integral_mul_left_eq_self (fun h => α (y⁻¹ * h) * φ (g * h)) y]
    simp only [inv_mul_cancel_left, mul_assoc]
  simp_rw [step1, ← integral_const_mul]
  have hF : Integrable (Function.uncurry fun y h => γ y * (α (y⁻¹ * h) * φ (g * h))) (Z.μ.prod Z.μ) := by
    have hc : Continuous (Function.uncurry fun y h => γ y * (α (y⁻¹ * h) * φ (g * h))) :=
      (hγ.comp continuous_fst).mul ((hα.comp (continuous_fst.inv.mul continuous_snd)).mul
        (hφ.comp (continuous_const.mul continuous_snd)))
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (hγs.prod (hγs.mul hαs)) ?_)
    rintro ⟨y, h⟩ hyh
    by_contra hne
    simp only [Function.uncurry_apply_pair] at hne
    have h1 : γ y ≠ 0 := left_ne_zero_of_mul hne
    have h2 : α (y⁻¹ * h) ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
    apply hyh
    refine ⟨subset_tsupport _ h1, ⟨y, subset_tsupport _ h1, y⁻¹ * h, subset_tsupport _ h2, ?_⟩⟩
    simp only [mul_inv_cancel_left]
  rw [integral_integral_swap hF]
  congr 1; funext h
  rw [← integral_mul_const]
  congr 1; funext y; ring


lemma R_cont (Z : Fix k r) (α φ : RamanujanSelberg.G k r → ℂ) (hα : Continuous α) (hαs : HasCompactSupport α) (hφ : Continuous φ) :
    Continuous (Z.R α φ) := by
  haveI := Z.h
  haveI : FirstCountableTopology (RamanujanSelberg.G k r) := by set_option synthInstance.maxHeartbeats 400000 in infer_instance
  have e : Z.R α φ = fun g => ∫ h in tsupport α, α h * φ (g * h) ∂Z.μ := by
    funext g
    unfold Fix.R
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro h hh
    rw [image_eq_zero_of_notMem_tsupport hh, zero_mul]
  rw [e]
  exact continuous_parametric_integral_of_continuous
    ((hα.comp continuous_snd).mul (hφ.comp (continuous_fst.mul continuous_snd))) hαs

lemma R_add (Z : Fix k r) (β₁ β₂ ψ : RamanujanSelberg.G k r → ℂ) (c : ℂ) (h1 : Continuous β₁) (h1s : HasCompactSupport β₁)
    (h2 : Continuous β₂) (h2s : HasCompactSupport β₂) (hψ : Continuous ψ) :
    Z.R β₁ ψ + c • Z.R β₂ ψ = Z.R (fun g => β₁ g + c * β₂ g) ψ := by
  funext g
  haveI := Z.h
  have i1 : Integrable (fun h => β₁ h * ψ (g * h)) Z.μ :=
    (h1.mul (hψ.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport h1s.mul_right
  have i2 : Integrable (fun h => β₂ h * ψ (g * h)) Z.μ :=
    (h2.mul (hψ.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport h2s.mul_right
  simp only [Fix.R, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul, ← integral_add i1 (i2.const_mul c)]
  congr 1; funext h; ring

end ArtinGaloisProofs.CapelliSmoothing
